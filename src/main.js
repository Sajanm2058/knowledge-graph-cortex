import ForceGraph3D from "3d-force-graph";
import * as THREE from "three";
import "./style.css";

const $ = (selector) => document.querySelector(selector);
const $$ = (selector) => [...document.querySelectorAll(selector)];

const graphContainer = $("#graph");
const datasetStatus = $("#dataset-status");
const countsEl = $("#counts");
const emptyState = $("#empty-state");
const searchInput = $("#search");
const searchResults = $("#search-results");

if (!graphContainer) {
  throw new Error("[Cortex] Missing required HTML element: #graph");
}

const requiredSelectors = [
  "#dataset-status",
  "#counts",
  "#empty-state",
  "#search",
  "#search-results",
  "#toggle-source",
  "#toggle-identity",
  "#toggle-event",
  "#toggle-unresolved",
  "#reset-view",
  "#clear-filters",
  "#zoom-in",
  "#zoom-out",
  "#fit-graph"
];

const missingSelectors = requiredSelectors.filter((selector) => !$(selector));
if (missingSelectors.length) {
  console.error("[Cortex] Missing HTML elements:", missingSelectors);
}

/* ================= TUNABLE CONSTANTS ================= */

const TUNE = {
  glowStrength: 0.55,     // node halo brightness (0 = none, 1 = strong)
  edgeOpacity: 0.2,       // base opacity of normal edges (0.15 - 0.25 looks good)
  edgeDim: 0.035,         // opacity of non-highlighted edges while hovering/selecting
  edgeLit: 0.9,           // opacity of highlighted edges
  nodeDim: 0.16,          // opacity of non-highlighted nodes while hovering/selecting
  labelFadeFar: 640,      // camera distance where node names start to fade in
  labelFadeNear: 380,     // camera distance where node names are fully visible
  clusterTitlePx: 13,     // constant on-screen size of cluster titles
  nodeLabelPx: 12,        // constant on-screen size of node names
  curveCross: 0.3,        // bulge of arcs between two outer clusters (bows away from hub)
  curveLocal: 0.12,       // bulge of arcs inside a cluster
  curveHub: 0.1,          // bulge of arcs between the events hub and a cluster
  nodeMin: 7,             // smallest node radius (world units)
  nodeMax: 17,            // largest node radius (degree-scaled)
  cameraTiltDeg: 12,      // default camera tilt from straight top-down
  fitPadding: 1.12,       // >1 = more empty space around the graph when fitted
  driftSpeed: 0.35,       // auto drift speed (radians/sec of the sway)
  driftAmp: 90            // auto drift sway distance (world units)
};

/* ================= STATE ================= */

let graphData = { nodes: [], edges: [] };
let selectedId = null;
let hoveredId = null;
let focusMode = false;
let graphReady = false;
let resizeObserver = null;
let userTouched = false;        // user rotated/zoomed manually → drift stops
let driftPauseUntil = 0;

const nodeById = new Map();     // node_id → node (full dataset)
const degreeMap = new Map();    // node_id → connection count
const adjacency = new Map();    // node_id → Set of neighbour ids
let maxDegree = 1;

const layer = {
  source: $("#toggle-source"),
  identity: $("#toggle-identity"),
  event: $("#toggle-event"),
  unresolved: $("#toggle-unresolved")
};

const clusterFilters = $$(".cluster-filter");

/* ---------- Type → cluster → color: single source of truth ---------- */

const TYPE_TO_CLUSTER = {
  User: "identity",
  Profile: "identity",
  Device: "identity",
  BillingCustomer: "identity",
  CRMContact: "identity",
  SupportUser: "identity",

  ContentTitle: "content",
  Episode: "content",
  WatchSession: "content",
  RatingRecord: "content",

  Plan: "finance",
  PaymentMethod: "finance",
  Subscription: "finance",
  Invoice: "finance",
  Payment: "finance",
  BillingSubscription: "finance",
  BillingInvoice: "finance",
  PaymentAttempt: "finance"
};

const CLUSTER_COLORS = {
  identity: "#68a5ff",
  content: "#bd9aff",
  finance: "#5fe0ae",
  crm: "#ffb45f",
  support: "#ff8e99",
  events: "#61d8ff"
};

const CLUSTER_NAMES = {
  identity: "Identity & people",
  content: "Content & engagement",
  finance: "Subscription & finance",
  crm: "CRM & sales",
  support: "Customer support",
  events: "Events"
};

const UNRESOLVED_COLOR = "#8793a9";
const FALLBACK_COLOR = "#a8b3c7";

function knownCluster(n) {
  if (n.node_kind === "event") return "events";

  const type = n.entity_type || "";

  if (TYPE_TO_CLUSTER[type]) return TYPE_TO_CLUSTER[type];
  if (type.startsWith("CRM")) return "crm";
  if (type.startsWith("Support")) return "support";

  return null;
}

function cluster(n) {
  return knownCluster(n) || "identity";
}

function nodeColor(n) {
  if (n.node_kind === "unresolved_reference") return UNRESOLVED_COLOR;

  const known = knownCluster(n);
  return known ? CLUSTER_COLORS[known] : FALLBACK_COLOR;
}

/* ---------- Circular layout ----------
   Events sit in a hub at the center. Every entity cluster is its own
   circle, and those circles are spaced evenly around one large outer ring.
   Positions are computed once from the full dataset and pinned (fx/fy/fz),
   so filtering and search never make the layout jump. */

const LAYOUT = {
  nodeSpacing: 110,
  hubSpacing: 100,
  zoneMargin: 80,
  zoneGap: 90,
  minZoneRadius: 120,
  order: ["identity", "content", "finance", "crm", "support"]
};

let layoutMeta = null; // { zones: { key: { x, y, radius, dirY } }, outerRadius }

function ringOffsets(count, spacing) {
  if (count === 0) return [];
  if (count === 1) return [{ x: 0, y: 0 }];

  const place = (n, radius, phase) =>
    Array.from({ length: n }, (_, i) => {
      const angle = phase + (i / n) * Math.PI * 2;
      return { x: Math.cos(angle) * radius, y: Math.sin(angle) * radius };
    });

  if (count <= 12) {
    const radius = Math.max(spacing * 0.9, (count * spacing) / (2 * Math.PI));
    return place(count, radius, Math.PI / 2);
  }

  let rings = 1;
  const capacity = (r) => {
    let total = 0;
    for (let k = 1; k <= r; k++) total += Math.floor(2 * Math.PI * k);
    return total;
  };
  while (capacity(rings) < count) rings++;

  const weights = Array.from({ length: rings }, (_, i) => i + 1);
  const totalWeight = weights.reduce((a, b) => a + b, 0);
  const counts = weights.map((w) => Math.floor((count * w) / totalWeight));

  let remainder = count - counts.reduce((a, b) => a + b, 0);
  for (let i = rings - 1; remainder > 0; i = (i - 1 + rings) % rings) {
    counts[i]++;
    remainder--;
  }

  return counts.flatMap((n, i) =>
    place(n, spacing * (i + 1), Math.PI / 2 + i * 0.35)
  );
}

function computeCircularLayout(nodes) {
  const groups = {};
  nodes.forEach((node) => {
    (groups[cluster(node)] ||= []).push(node);
  });

  const sortKey = (n) => `${n.entity_type || n.event_type || ""}|${n.node_id}`;
  Object.values(groups).forEach((list) =>
    list.sort((a, b) => sortKey(a).localeCompare(sortKey(b)))
  );

  const shapes = {};
  Object.entries(groups).forEach(([key, list]) => {
    const spacing = key === "events" ? LAYOUT.hubSpacing : LAYOUT.nodeSpacing;
    const offsets = ringOffsets(list.length, spacing);
    const extent = offsets.reduce((m, o) => Math.max(m, Math.hypot(o.x, o.y)), 0);

    shapes[key] = {
      list,
      offsets,
      radius: Math.max(extent + LAYOUT.zoneMargin, LAYOUT.minZoneRadius)
    };
  });

  const hub = shapes.events;
  const outerKeys = [
    ...LAYOUT.order.filter((key) => shapes[key]),
    ...Object.keys(shapes).filter(
      (key) => key !== "events" && !LAYOUT.order.includes(key)
    )
  ];

  const m = outerKeys.length;
  let outerRadius = 0;

  if (m > 1) {
    const sin = Math.sin(Math.PI / m);
    outerKeys.forEach((key, i) => {
      const next = outerKeys[(i + 1) % m];
      const need = shapes[key].radius + shapes[next].radius + LAYOUT.zoneGap;
      outerRadius = Math.max(outerRadius, need / (2 * sin));
    });
  }

  if (m > 0) {
    const biggest = Math.max(...outerKeys.map((k) => shapes[k].radius));
    const hubRadius = hub ? hub.radius : 0;
    outerRadius = Math.max(
      outerRadius,
      hubRadius + biggest + LAYOUT.zoneGap + 40
    );
  }

  const zones = {};

  const pin = (key, cx, cy) => {
    const shape = shapes[key];

    shape.list.forEach((node, i) => {
      const x = cx + shape.offsets[i].x;
      const y = cy + shape.offsets[i].y;

      node.x = node.fx = x;
      node.y = node.fy = y;
      node.z = node.fz = 0;
    });

    zones[key] = { x: cx, y: cy, radius: shape.radius, dirY: cy >= 0 ? 1 : -1 };
  };

  if (hub) pin("events", 0, 0);

  outerKeys.forEach((key, i) => {
    const angle = Math.PI / 2 - (i / m) * Math.PI * 2;
    pin(key, Math.cos(angle) * outerRadius, Math.sin(angle) * outerRadius);
  });

  return { zones, outerRadius };
}

/* ---------- Shared textures & geometries (created once, reused) ---------- */

function makeRadialTexture(stops) {
  const size = 256;
  const canvas = document.createElement("canvas");
  canvas.width = canvas.height = size;
  const ctx = canvas.getContext("2d");
  const g = ctx.createRadialGradient(size / 2, size / 2, 0, size / 2, size / 2, size / 2);
  stops.forEach(([at, alpha]) => g.addColorStop(at, `rgba(255,255,255,${alpha})`));
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, size, size);

  const texture = new THREE.CanvasTexture(canvas);
  texture.colorSpace = THREE.SRGBColorSpace;
  return texture;
}

function makeRingTexture() {
  const size = 256;
  const canvas = document.createElement("canvas");
  canvas.width = canvas.height = size;
  const ctx = canvas.getContext("2d");
  ctx.strokeStyle = "rgba(255,255,255,1)";
  ctx.lineWidth = 10;
  ctx.beginPath();
  ctx.arc(size / 2, size / 2, size / 2 - 12, 0, Math.PI * 2);
  ctx.stroke();

  const texture = new THREE.CanvasTexture(canvas);
  texture.colorSpace = THREE.SRGBColorSpace;
  return texture;
}

const TEX = {
  glow: makeRadialTexture([[0, 0.95], [0.35, 0.35], [1, 0]]),
  zoneFill: makeRadialTexture([[0, 0.2], [0.7, 0.08], [1, 0.05]]),
  zoneGlow: makeRadialTexture([[0.78, 0], [0.9, 0.5], [1, 0]]),
  pulse: makeRingTexture()
};

const GEO = {
  sphere: new THREE.SphereGeometry(1, 20, 14),
  diamond: new THREE.OctahedronGeometry(1.15),
  ring: new THREE.RingGeometry(0.62, 1, 28)
};

const noRaycast = () => {};

/* ---------- 3D text labels (canvas sprites) ---------- */

const LABEL_FONT = "Inter, ui-sans-serif, system-ui, -apple-system, sans-serif";
const LABEL_DPR = 3;

const labelState = { nodes: true, edges: false, clusters: true };
const drift = { on: true };

let clusterRoot = null;
const clusterOverlays = {};

function truncate(text, max) {
  const s = String(text ?? "");
  return s.length > max ? s.slice(0, max - 1) + "…" : s;
}

// lines: [{ text, px, color, weight, spacing, dot }]
function drawLabel(sprite, lines, worldPerPx = 1) {
  const canvas = sprite.userData.canvas;
  const ctx = canvas.getContext("2d");
  const D = LABEL_DPR;
  const pad = 6;
  const lineHeight = 1.3;
  const dotExtra = (line) => (line.dot ? 11 * D : 0);

  const widths = lines.map((line) => {
    ctx.font = `${line.weight || 500} ${line.px * D}px ${LABEL_FONT}`;
    if ("letterSpacing" in ctx) ctx.letterSpacing = line.spacing || "0px";
    return ctx.measureText(line.text).width + dotExtra(line);
  });

  const maxWidth = Math.max(...widths);
  const height =
    lines.reduce((sum, line) => sum + line.px * lineHeight, 0) * D + pad * 2 * D;

  canvas.width = Math.ceil(maxWidth + pad * 2 * D + 8 * D);
  canvas.height = Math.ceil(height);

  let y = pad * D;
  lines.forEach((line, i) => {
    ctx.font = `${line.weight || 500} ${line.px * D}px ${LABEL_FONT}`;
    if ("letterSpacing" in ctx) ctx.letterSpacing = line.spacing || "0px";
    ctx.textBaseline = "top";
    ctx.lineJoin = "round";
    ctx.lineWidth = 4 * D;
    ctx.strokeStyle = "rgba(7, 11, 20, 0.92)";

    const center = canvas.width / 2;

    if (line.dot) {
      const startX = center - widths[i] / 2;
      ctx.beginPath();
      ctx.arc(startX + 3.5 * D, y + line.px * D * 0.55, 3.5 * D, 0, Math.PI * 2);
      ctx.fillStyle = line.color;
      ctx.fill();

      ctx.textAlign = "left";
      ctx.strokeText(line.text, startX + dotExtra(line), y);
      ctx.fillStyle = line.color;
      ctx.fillText(line.text, startX + dotExtra(line), y);
    } else {
      ctx.textAlign = "center";
      ctx.strokeText(line.text, center, y);
      ctx.fillStyle = line.color;
      ctx.fillText(line.text, center, y);
    }

    y += line.px * lineHeight * D;
  });

  const texture = new THREE.CanvasTexture(canvas);
  texture.colorSpace = THREE.SRGBColorSpace;
  texture.generateMipmaps = false;
  texture.minFilter = THREE.LinearFilter;

  sprite.material.map?.dispose();
  sprite.material.map = texture;
  sprite.material.needsUpdate = true;

  sprite.userData.cssW = canvas.width / D;
  sprite.userData.cssH = canvas.height / D;

  sprite.scale.set(
    sprite.userData.cssW * worldPerPx,
    sprite.userData.cssH * worldPerPx,
    1
  );
}

function createLabel(lines, worldPerPx = 1, anchorY = 0.5) {
  const sprite = new THREE.Sprite(
    new THREE.SpriteMaterial({
      transparent: true,
      depthWrite: false,
      depthTest: false
    })
  );

  sprite.userData.canvas = document.createElement("canvas");
  sprite.center.set(0.5, anchorY);
  sprite.renderOrder = 10;
  sprite.raycast = noRaycast;

  drawLabel(sprite, lines, worldPerPx);
  return sprite;
}

function nodeLabelLines(node) {
  const raw = String(node.display_label || node.node_id);
  const px = TUNE.nodeLabelPx;
  const subPx = Math.round(px * 0.78 * 10) / 10;

  if (node.node_kind === "event" && raw.includes(" @ ")) {
    const [name, time] = raw.split(" @ ");
    return [
      { text: truncate(name, 24), px, color: "#e6edf8", weight: 600 },
      {
        text: `EVENT · ${time.slice(0, 16).replace("T", " ")}`,
        px: subPx,
        color: nodeColor(node),
        weight: 500
      }
    ];
  }

  const kind = (node.entity_type || node.event_type || node.node_kind || "")
    .replace(/_/g, " ");

  const lines = [{ text: truncate(raw, 24), px, color: "#e6edf8", weight: 600 }];

  if (kind) {
    lines.push({
      text: truncate(node.node_kind === "event" ? `EVENT · ${kind}` : kind, 28),
      px: subPx,
      color: nodeColor(node),
      weight: 500
    });
  }

  return lines;
}

/* ---------- Nodes: sized by degree, glow, shape by kind ---------- */

function nodeSize(node) {
  const deg = degreeMap.get(node.node_id) || 0;
  const t = Math.sqrt(deg / Math.max(1, maxDegree));
  const base = TUNE.nodeMin + (TUNE.nodeMax - TUNE.nodeMin) * t;

  if (node.node_kind === "event") return base * 0.8;
  if (node.node_kind === "unresolved_reference") return base * 0.9;
  return base;
}

function nodeObject(node) {
  const color = nodeColor(node);
  const r = nodeSize(node);
  const isEvent = node.node_kind === "event";
  const isUnresolved = node.node_kind === "unresolved_reference";

  const coreMaterial = new THREE.MeshBasicMaterial({
    color,
    transparent: true,
    side: THREE.DoubleSide
  });

  const core = new THREE.Mesh(
    isEvent ? GEO.diamond : isUnresolved ? GEO.ring : GEO.sphere,
    coreMaterial
  );
  core.scale.setScalar(r);

  const glowBase = (isUnresolved ? 0.25 : isEvent ? 0.6 : 0.85) * TUNE.glowStrength;

  const glow = new THREE.Sprite(
    new THREE.SpriteMaterial({
      map: TEX.glow,
      color,
      transparent: true,
      opacity: glowBase,
      blending: THREE.AdditiveBlending,
      depthWrite: false
    })
  );
  glow.scale.setScalar(r * (isEvent ? 4.2 : 6));
  glow.raycast = noRaycast;

  const label = createLabel(nodeLabelLines(node), 1, 1);
  label.visible = false;
  label.material.opacity = 0;

  const group = new THREE.Group();
  group.add(glow, core, label);

  node.__fx = {
    group, core, glow, label, color, r, glowBase,
    s: 1,        // current scale
    op: 1,       // current opacity
    gl: glowBase, // current glow opacity
    lb: 0,       // current label opacity
    white: false
  };

  return group;
}

/* ---------- Curved edges ---------- */

const CURVE_SEGMENTS = 28;

function hashSign(a, b) {
  const s = `${a}>${b}`;
  let h = 0;
  for (let i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) | 0;
  return h % 2 === 0 ? 1 : -1;
}

function edgeObject(link) {
  const src = nodeById.get(link.from_node);
  const tgt = nodeById.get(link.to_node);
  const a = src ? cluster(src) : "identity";
  const b = tgt ? cluster(tgt) : "identity";
  const cls = link.edge_class;

  const color =
    cls === "identity_candidate" ? "#ffbd66" :
    cls === "event_context" ? "#61d8ff" :
    CLUSTER_COLORS[a] || FALLBACK_COLOR;

  const base =
    cls === "identity_candidate" ? 0.9 :
    cls === "event_context" ? TUNE.edgeOpacity * 0.9 :
    TUNE.edgeOpacity;

  const dashed = cls === "identity_candidate";

  const geometry = new THREE.BufferGeometry();
  geometry.setAttribute(
    "position",
    new THREE.BufferAttribute(new Float32Array((CURVE_SEGMENTS + 1) * 3), 3)
  );

  const material = dashed
    ? new THREE.LineDashedMaterial({
        color, transparent: true, opacity: base, depthWrite: false,
        dashSize: 9, gapSize: 6
      })
    : new THREE.LineBasicMaterial({
        color, transparent: true, opacity: base, depthWrite: false
      });

  const line = new THREE.Line(geometry, material);
  line.frustumCulled = false;
  line.renderOrder = 1;
  line.raycast = noRaycast;

  const isHubLink = a === "events" || b === "events";

  link.__e = {
    line, material, base, dashed,
    a: base,
    lit: cls === "identity_candidate" ? 1 : TUNE.edgeLit,
    cross: a !== b && !isHubLink,
    hub: isHubLink && a !== b,
    sign: hashSign(link.from_node, link.to_node),
    mid: { x: 0, y: 0, z: 0 },
    label: null
  };

  return line;
}

function updateEdgeCurve(line, start, end, link) {
  const e = link.__e;
  if (!e) return;

  const dx = end.x - start.x;
  const dy = end.y - start.y;
  const len = Math.hypot(dx, dy) || 1;
  const mx = (start.x + end.x) / 2;
  const my = (start.y + end.y) / 2;

  let nx = -dy / len;
  let ny = dx / len;
  let bulge;

  if (e.cross) {
    // Between two outer clusters: bow away from the center hub.
    bulge = len * TUNE.curveCross;
    if (nx * mx + ny * my < 0) { nx = -nx; ny = -ny; }
  } else {
    bulge = len * (e.hub ? TUNE.curveHub : TUNE.curveLocal);
    nx *= e.sign;
    ny *= e.sign;
  }

  // Quadratic bezier: the curve apex sits halfway to the control point.
  const cx = mx + nx * bulge * 2;
  const cy = my + ny * bulge * 2;
  const cz = (start.z + end.z) / 2;

  const arr = line.geometry.attributes.position.array;
  for (let i = 0; i <= CURVE_SEGMENTS; i++) {
    const t = i / CURVE_SEGMENTS;
    const u = 1 - t;
    arr[i * 3] = u * u * start.x + 2 * u * t * cx + t * t * end.x;
    arr[i * 3 + 1] = u * u * start.y + 2 * u * t * cy + t * t * end.y;
    arr[i * 3 + 2] = u * u * start.z + 2 * u * t * cz + t * t * end.z;
  }

  line.geometry.attributes.position.needsUpdate = true;
  if (e.dashed) line.computeLineDistances();

  e.mid.x = 0.25 * start.x + 0.5 * cx + 0.25 * end.x;
  e.mid.y = 0.25 * start.y + 0.5 * cy + 0.25 * end.y;
  e.mid.z = cz;

  if (e.label) e.label.position.set(e.mid.x, e.mid.y, e.mid.z);
}

function ensureEdgeLabel(link) {
  const e = link.__e;
  if (!e || e.label) return;

  const base = String(link.edge_type || link.edge_class || "relationship")
    .replace(/_/g, " ")
    .toLowerCase();

  const confidence =
    link.edge_class === "identity_candidate" && typeof link.confidence === "number"
      ? ` · ${link.confidence}`
      : "";

  const color =
    link.edge_class === "identity_candidate" ? "#ffbd66" :
    link.edge_class === "event_context" ? "#61d8ff" : "#b7c5e0";

  e.label = createLabel(
    [{ text: truncate(base + confidence, 32), px: 10.5, color, weight: 500 }],
    1
  );
  e.label.position.set(e.mid.x, e.mid.y, e.mid.z);
  e.label.visible = false;
  e.line.add(e.label);
}

/* ---------- Cluster zones: gradient disc, crisp outline, glow, title ---------- */

function buildClusterOverlays() {
  if (!layoutMeta) return;

  if (clusterRoot) graph.scene().remove(clusterRoot);

  clusterRoot = new THREE.Group();
  Object.keys(clusterOverlays).forEach((key) => delete clusterOverlays[key]);

  // Dashed guide ring through the centre of every entity zone.
  if (layoutMeta.outerRadius > 0) {
    const points = Array.from({ length: 200 }, (_, i) => {
      const a = (i / 200) * Math.PI * 2;
      return new THREE.Vector3(
        Math.cos(a) * layoutMeta.outerRadius,
        Math.sin(a) * layoutMeta.outerRadius,
        -3
      );
    });

    const guide = new THREE.LineLoop(
      new THREE.BufferGeometry().setFromPoints(points),
      new THREE.LineDashedMaterial({
        color: 0x4a5d80,
        transparent: true,
        opacity: 0.2,
        depthWrite: false,
        dashSize: 10,
        gapSize: 12
      })
    );
    guide.computeLineDistances();
    clusterRoot.add(guide);
  }

  Object.entries(layoutMeta.zones).forEach(([key, zone]) => {
    const color = CLUSTER_COLORS[key] || FALLBACK_COLOR;

    const disc = new THREE.Mesh(
      new THREE.CircleGeometry(zone.radius, 96),
      new THREE.MeshBasicMaterial({
        map: TEX.zoneFill,
        color,
        transparent: true,
        opacity: 1,
        depthWrite: false
      })
    );

    const outline = new THREE.Mesh(
      new THREE.RingGeometry(zone.radius - 2, zone.radius, 160),
      new THREE.MeshBasicMaterial({
        color,
        transparent: true,
        opacity: 0.6,
        depthWrite: false,
        side: THREE.DoubleSide
      })
    );
    outline.position.z = 0.2;

    const halo = new THREE.Sprite(
      new THREE.SpriteMaterial({
        map: TEX.zoneGlow,
        color,
        transparent: true,
        opacity: 0.35,
        blending: THREE.AdditiveBlending,
        depthWrite: false
      })
    );
    halo.scale.setScalar(zone.radius * 2.5);
    halo.position.z = -0.5;
    halo.raycast = noRaycast;

    const label = createLabel(
      [
        {
          text: CLUSTER_NAMES[key].toUpperCase(),
          px: TUNE.clusterTitlePx,
          color,
          weight: 700,
          spacing: "2px",
          dot: true
        }
      ],
      1,
      zone.dirY > 0 ? 0 : 1
    );
    label.renderOrder = 12;

    const group = new THREE.Group();
    group.position.set(zone.x, zone.y, -1);
    group.add(halo, disc, outline, label);
    group.visible = false;
    clusterRoot.add(group);

    clusterOverlays[key] = { group, label, color, count: -1, zone };
  });

  clusterRoot.visible = labelState.clusters;
  graph.scene().add(clusterRoot);
}

function updateClusterOverlays() {
  if (!clusterRoot || !graph) return;

  const counts = {};
  graph.graphData().nodes.forEach((node) => {
    const key = cluster(node);
    counts[key] = (counts[key] || 0) + 1;
  });

  Object.entries(clusterOverlays).forEach(([key, overlay]) => {
    const count = counts[key] || 0;
    overlay.group.visible = count > 0;

    if (count > 0 && overlay.count !== count) {
      overlay.count = count;
      drawLabel(
        overlay.label,
        [
          {
            text: CLUSTER_NAMES[key].toUpperCase(),
            px: TUNE.clusterTitlePx,
            color: overlay.color,
            weight: 700,
            spacing: "2px",
            dot: true
          },
          {
            text: `${count} ${count === 1 ? "NODE" : "NODES"}`,
            px: 10,
            color: "#7f8da6",
            weight: 500,
            spacing: "1.5px"
          }
        ],
        1
      );
    }
  });
}

/* ---------- Scene extras: dot grid + selection pulse ---------- */

let pulseSprite = null;

function buildBackdrop() {
  const step = 140;
  const extent = 3000;
  const positions = [];

  for (let x = -extent; x <= extent; x += step) {
    for (let y = -extent; y <= extent; y += step) {
      positions.push(x, y, -80);
    }
  }

  const geometry = new THREE.BufferGeometry();
  geometry.setAttribute("position", new THREE.Float32BufferAttribute(positions, 3));

  const dots = new THREE.Points(
    geometry,
    new THREE.PointsMaterial({
      color: 0x4a5d80,
      size: 1.6,
      sizeAttenuation: false,
      transparent: true,
      opacity: 0.22,
      depthWrite: false
    })
  );
  dots.raycast = noRaycast;
  graph.scene().add(dots);

  pulseSprite = new THREE.Sprite(
    new THREE.SpriteMaterial({
      map: TEX.pulse,
      color: 0xffffff,
      transparent: true,
      opacity: 0,
      depthWrite: false,
      depthTest: false
    })
  );
  pulseSprite.renderOrder = 11;
  pulseSprite.visible = false;
  pulseSprite.raycast = noRaycast;
  graph.scene().add(pulseSprite);
}

/* ---------- Camera helpers ---------- */

function moveCamera(position, lookAt, ms) {
  driftPauseUntil = performance.now() + (ms || 0) + 400;
  graph.cameraPosition(position, lookAt, ms);
}

// Fits the whole zone ring (plus title headroom) with a slight tilt, centered.
function fitCamera(ms = 900) {
  if (!layoutMeta || !graphReady) return;

  const zones = Object.values(layoutMeta.zones);
  if (!zones.length) return;

  const headroom = 70;
  let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;

  zones.forEach((z) => {
    minX = Math.min(minX, z.x - z.radius);
    maxX = Math.max(maxX, z.x + z.radius);
    minY = Math.min(minY, z.y - z.radius - headroom);
    maxY = Math.max(maxY, z.y + z.radius + headroom);
  });

  const cx = (minX + maxX) / 2;
  const cy = (minY + maxY) / 2;
  const halfW = (maxX - minX) / 2;
  const halfH = (maxY - minY) / 2;

  const cam = graph.camera();
  const width = graphContainer.clientWidth || 1;
  const height = graphContainer.clientHeight || 1;
  const aspect = width / height;
  const tanHalf = Math.tan(THREE.MathUtils.degToRad(cam.fov) / 2);

  const dist =
    Math.max(halfH / tanHalf, halfW / (tanHalf * aspect)) * TUNE.fitPadding;

  const tilt = THREE.MathUtils.degToRad(TUNE.cameraTiltDeg);

  userTouched = false;
  moveCamera(
    { x: cx, y: cy - dist * Math.sin(tilt), z: dist * Math.cos(tilt) },
    { x: cx, y: cy, z: 0 },
    ms
  );
}

/* ---------- Per-frame animation: labels, highlight, fades, drift ---------- */

const tmpVec = new THREE.Vector3();
let lastFrame = performance.now();
let driftPrev = 0;
let focusCacheId = null;
let focusCacheSet = null;

function currentFocus() {
  const id = hoveredId ?? selectedId;

  if (id == null) {
    focusCacheId = null;
    focusCacheSet = null;
    return { id: null, set: null };
  }

  if (id !== focusCacheId) {
    focusCacheId = id;
    focusCacheSet = new Set([id]);
    adjacency.get(id)?.forEach((n) => focusCacheSet.add(n));
  }

  return { id, set: focusCacheSet };
}

function frame(now) {
  requestAnimationFrame(frame);
  if (!graph || !graphReady) return;

  const dt = Math.min(0.05, (now - lastFrame) / 1000);
  lastFrame = now;
  const k = 1 - Math.exp(-dt * 12);

  const cam = graph.camera();
  const controls = graph.controls();
  const height = graphContainer.clientHeight || 1;
  const tanHalf = Math.tan(THREE.MathUtils.degToRad(cam.fov) / 2);
  const wppAt = (x, y, z) =>
    (2 * tanHalf * cam.position.distanceTo(tmpVec.set(x, y, z))) / height;

  const camDistance = cam.position.distanceTo(controls.target);
  const lod = THREE.MathUtils.clamp(
    (TUNE.labelFadeFar - camDistance) / (TUNE.labelFadeFar - TUNE.labelFadeNear),
    0, 1
  );
  const near = lod > 0.02;

  const { id: focusId, set: focus } = currentFocus();
  const data = graph.graphData();

  /* nodes */
  let selectedNode = null;

  for (const node of data.nodes) {
    const o = node.__fx;
    if (!o) continue;

    const inFocus = !focus || focus.has(node.node_id);
    const isSel = node.node_id === selectedId;
    const isHov = node.node_id === hoveredId;

    if (isSel) selectedNode = node;

    const targetScale = isHov ? 1.25 : isSel ? 1.18 : 1;
    o.s += (targetScale - o.s) * k;
    o.group.scale.setScalar(o.s);

    o.op += ((inFocus ? 1 : TUNE.nodeDim) - o.op) * k;
    o.core.material.opacity = o.op;

    o.gl += ((inFocus ? o.glowBase : o.glowBase * 0.1) - o.gl) * k;
    o.glow.material.opacity = o.gl;

    if (o.white !== isSel) {
      o.white = isSel;
      o.core.material.color.set(isSel ? "#ffffff" : o.color);
    }

    const wpp = wppAt(node.x || 0, node.y || 0, node.z || 0);
    const targetLabel = focus ? (inFocus ? 1 : 0) : (labelState.nodes ? lod : 0);
    o.lb += (targetLabel - o.lb) * k;

    if (o.lb > 0.02) {
      o.label.visible = true;
      o.label.material.opacity = o.lb;
      o.label.scale.set(
        (o.label.userData.cssW * wpp) / o.s,
        (o.label.userData.cssH * wpp) / o.s,
        1
      );
      o.label.position.y = -(o.r + (8 * wpp) / o.s);
    } else {
      o.label.visible = false;
    }
  }

  /* selection pulse ring */
  if (pulseSprite) {
    if (selectedNode && selectedNode.__fx) {
      const wpp = wppAt(selectedNode.x, selectedNode.y, selectedNode.z || 0);
      const pulse = 0.5 + 0.5 * Math.sin(now * 0.004);
      const size = (selectedNode.__fx.r * 2.6 + 16 * wpp) * (1 + 0.22 * pulse);

      pulseSprite.visible = true;
      pulseSprite.position.set(selectedNode.x, selectedNode.y, selectedNode.z || 0);
      pulseSprite.scale.setScalar(size);
      pulseSprite.material.opacity = 0.9 - 0.65 * pulse;
    } else {
      pulseSprite.visible = false;
    }
  }

  /* edges */
  for (const link of data.links) {
    const e = link.__e;
    if (!e) continue;

    let target = e.base;
    if (focusId != null) {
      const touches = link.from_node === focusId || link.to_node === focusId;
      target = touches ? e.lit : TUNE.edgeDim;
    }

    e.a += (target - e.a) * k;
    e.material.opacity = e.a;

    const wantLabel =
      (selectedId != null &&
        (link.from_node === selectedId || link.to_node === selectedId)) ||
      (labelState.edges && near);

    if (wantLabel && !e.label) ensureEdgeLabel(link);

    if (e.label) {
      e.label.visible = wantLabel;

      if (wantLabel) {
        const wpp = wppAt(e.mid.x, e.mid.y, e.mid.z);
        e.label.scale.set(e.label.userData.cssW * wpp, e.label.userData.cssH * wpp, 1);
      }
    }
  }

  /* cluster titles: constant on-screen size, kept just outside each zone */
  for (const overlay of Object.values(clusterOverlays)) {
    if (!overlay.group.visible) continue;

    const { zone, label } = overlay;
    const wpp = wppAt(zone.x, zone.y, 0);

    label.scale.set(label.userData.cssW * wpp, label.userData.cssH * wpp, 1);
    label.position.set(0, zone.dirY * (zone.radius + 12 * wpp), 2);
  }

  /* gentle drift (stops on interaction or selection) */
  const t = now * 0.001 * TUNE.driftSpeed;

  if (
    drift.on &&
    !userTouched &&
    selectedId == null &&
    hoveredId == null &&
    now > driftPauseUntil &&
    graphData.nodes.length
  ) {
    cam.position.x += (Math.sin(t) - Math.sin(driftPrev)) * TUNE.driftAmp;
  }

  driftPrev = t;
}

/* ---------- Injected UI: labels panel, legend, tooltip ---------- */

let tipEl = null;

function createOverlayUI() {
  if (getComputedStyle(graphContainer).position === "static") {
    graphContainer.style.position = "relative";
  }

  const style = document.createElement("style");
  style.textContent = `
    .cx-panel{position:absolute;top:72px;right:18px;z-index:5;min-width:150px;
      border:1px solid rgba(255,255,255,.06);border-radius:12px;background:rgba(10,15,26,.78);
      backdrop-filter:blur(8px);font:11px ui-monospace,SFMono-Regular,Menlo,monospace;
      color:#9aa9c0;letter-spacing:.06em;overflow:hidden;transition:all .18s ease}
    .cx-panel button.cx-head{all:unset;box-sizing:border-box;width:100%;display:flex;
      justify-content:space-between;align-items:center;gap:12px;padding:8px 12px;cursor:pointer;
      font-size:10px;letter-spacing:.14em;color:#7f8da6}
    .cx-panel button.cx-head:hover{color:#c3cee0}
    .cx-body{display:none;flex-direction:column;gap:8px;padding:4px 12px 12px}
    .cx-panel.open .cx-body{display:flex}
    .cx-panel.open .cx-caret{transform:rotate(180deg)}
    .cx-caret{transition:transform .18s ease}
    .cx-body label{display:flex;align-items:center;gap:8px;cursor:pointer;user-select:none}
    .cx-body input{accent-color:#68a5ff;margin:0}
    .cx-body small{color:#5f6f88;font-size:10px;letter-spacing:.04em;max-width:190px;line-height:1.4}

    .cx-legend{position:absolute;left:18px;bottom:52px;z-index:4;display:flex;gap:16px;
      padding:8px 12px;border:1px solid rgba(255,255,255,.06);border-radius:10px;
      background:rgba(10,15,26,.6);backdrop-filter:blur(6px);pointer-events:none;
      font:10px ui-monospace,SFMono-Regular,Menlo,monospace;color:#7f8da6;letter-spacing:.06em}
    .cx-legend div{display:flex;flex-direction:column;gap:6px}
    .cx-legend span{display:flex;align-items:center;gap:8px;white-space:nowrap}
    .cx-dot{width:9px;height:9px;border-radius:50%;background:#9fb2d4;display:inline-block}
    .cx-diamond{width:8px;height:8px;background:#61d8ff;transform:rotate(45deg);display:inline-block}
    .cx-hollow{width:9px;height:9px;border-radius:50%;border:1.5px solid #8793a9;display:inline-block;box-sizing:border-box}
    .cx-line{width:18px;height:0;border-top:1.5px solid #8495b5;display:inline-block}
    .cx-line.amber{border-top:1.5px dashed #ffbd66}
    .cx-line.cyan{border-top:1px solid #61d8ff}

    .cx-tip{position:absolute;z-index:6;pointer-events:none;display:none;min-width:150px;
      padding:8px 12px;border:1px solid rgba(255,255,255,.1);border-radius:10px;
      background:rgba(10,15,26,.92);backdrop-filter:blur(8px);
      font:12px Inter,ui-sans-serif,system-ui,sans-serif;color:#e6edf8;
      box-shadow:0 8px 24px rgba(0,0,0,.45)}
    .cx-tip b{display:block;font-weight:600;margin-bottom:2px}
    .cx-tip i{display:block;font-style:normal;font-size:10px;letter-spacing:.08em;text-transform:uppercase}
    .cx-tip em{display:block;font-style:normal;font-size:11px;color:#8b9ab3;margin-top:4px}
  `;
  document.head.appendChild(style);

  /* labels panel (collapsed by default) */
  const panel = document.createElement("div");
  panel.className = "cx-panel";
  panel.innerHTML = `
    <button class="cx-head" type="button" aria-expanded="false">
      <span>LABELS</span><span class="cx-caret">▾</span>
    </button>
    <div class="cx-body">
      <label><input type="checkbox" data-label="clusters" checked> Cluster names &amp; zones</label>
      <label><input type="checkbox" data-label="nodes" checked> Entity &amp; event names</label>
      <label><input type="checkbox" data-label="edges"> All relationship names</label>
      <label><input type="checkbox" data-label="drift" checked> Gentle drift</label>
      <small>Zoom in to read names. Click a node to see its relationships.</small>
    </div>
  `;

  const head = panel.querySelector(".cx-head");
  head.addEventListener("click", () => {
    const open = panel.classList.toggle("open");
    head.setAttribute("aria-expanded", String(open));
  });

  panel.querySelectorAll("input").forEach((input) => {
    input.addEventListener("change", () => {
      const key = input.dataset.label;
      if (key === "drift") drift.on = input.checked;
      else labelState[key] = input.checked;
    });
  });

  graphContainer.appendChild(panel);

  /* legend */
  const legend = document.createElement("div");
  legend.className = "cx-legend";
  legend.innerHTML = `
    <div>
      <span><i class="cx-dot"></i>Entity</span>
      <span><i class="cx-diamond"></i>Event</span>
      <span><i class="cx-hollow"></i>Unresolved</span>
    </div>
    <div>
      <span><i class="cx-line"></i>Source relationship</span>
      <span><i class="cx-line amber"></i>Identity candidate</span>
      <span><i class="cx-line cyan"></i>Event context</span>
    </div>
  `;
  graphContainer.appendChild(legend);

  /* hover tooltip */
  tipEl = document.createElement("div");
  tipEl.className = "cx-tip";
  graphContainer.appendChild(tipEl);

  graphContainer.addEventListener("mousemove", (event) => {
    if (!tipEl || tipEl.style.display === "none") return;

    const rect = graphContainer.getBoundingClientRect();
    const x = event.clientX - rect.left + 16;
    const y = event.clientY - rect.top + 16;

    tipEl.style.left = `${Math.min(x, rect.width - tipEl.offsetWidth - 8)}px`;
    tipEl.style.top = `${Math.min(y, rect.height - tipEl.offsetHeight - 8)}px`;
  });
}

function showTip(node) {
  if (!tipEl) return;

  if (!node) {
    tipEl.style.display = "none";
    return;
  }

  const type = node.entity_type || node.event_type || node.node_kind || "";
  const deg = degreeMap.get(node.node_id) || 0;

  tipEl.innerHTML = `
    <b>${esc(node.display_label || node.node_id)}</b>
    <i style="color:${nodeColor(node)}">${esc(String(type).replace(/_/g, " "))}</i>
    <em>${deg} ${deg === 1 ? "connection" : "connections"}</em>
  `;
  tipEl.style.display = "block";
}

/* ---------- Helpers ---------- */

function esc(value) {
  return String(value ?? "—").replace(/[&<>"']/g, (character) => ({
    "&": "&amp;",
    "<": "&lt;",
    ">": "&gt;",
    '"': "&quot;",
    "'": "&#39;"
  }[character]));
}

function edgeVisible(edge) {
  if (
    edge.edge_class === "identity_candidate" &&
    layer.identity &&
    !layer.identity.checked
  ) {
    return false;
  }

  if (
    edge.edge_class === "event_context" &&
    layer.event &&
    !layer.event.checked
  ) {
    return false;
  }

  if (
    edge.edge_class === "source_relationship" &&
    layer.source &&
    !layer.source.checked
  ) {
    return false;
  }

  return true;
}

function getSearchText(node) {
  return [
    node.node_id,
    node.display_label,
    node.entity_type,
    node.event_type,
    node.node_kind
  ].filter(Boolean).join(" ").toLowerCase();
}

function filteredNodes() {
  const enabledClusters = new Set(
    clusterFilters
      .filter((checkbox) => checkbox.checked)
      .map((checkbox) => checkbox.value)
  );

  const query = searchInput?.value.trim().toLowerCase() || "";

  return graphData.nodes.filter((node) => {
    if (
      node.node_kind === "unresolved_reference" &&
      layer.unresolved &&
      !layer.unresolved.checked
    ) {
      return false;
    }

    const nodeCluster = cluster(node);

    if (
      nodeCluster !== "events" &&
      clusterFilters.length &&
      !enabledClusters.has(nodeCluster)
    ) {
      return false;
    }

    return !query || getSearchText(node).includes(query);
  });
}

function toLink(edge) {
  return { ...edge, source: edge.from_node, target: edge.to_node };
}

function makeGraphLinks(nodes) {
  const ids = new Set(nodes.map((node) => node.node_id));

  return graphData.edges
    .filter((edge) =>
      edgeVisible(edge) &&
      ids.has(edge.from_node) &&
      ids.has(edge.to_node)
    )
    .map(toLink);
}

function setEmptyState(message, visible = true) {
  if (!emptyState) return;

  emptyState.replaceChildren(document.createTextNode(message));

  if (message === "No nodes match these filters.") {
    emptyState.appendChild(document.createElement("br"));

    const button = document.createElement("button");
    button.className = "small-btn";
    button.textContent = "Clear filters";
    button.addEventListener("click", clearFilters);

    emptyState.appendChild(button);
  }

  emptyState.classList.toggle("hidden", !visible);
}

function setStatus(message) {
  if (datasetStatus) datasetStatus.textContent = message;
}

function setCounts(nodes, links, suffix = "") {
  if (countsEl) {
    countsEl.textContent = `${nodes} NODES · ${links} EDGES${suffix}`;
  }
}

function renderGraph(nodes, links, suffix = "") {
  if (!graphReady) return;

  graph.graphData({ nodes, links });
  setCounts(nodes.length, links.length, suffix);
  setEmptyState("No nodes match these filters.", nodes.length === 0);
  updateClusterOverlays();
}

function refresh() {
  if (!graphReady) return;

  const nodes = filteredNodes();
  const links = makeGraphLinks(nodes);

  focusMode = false;
  renderGraph(nodes, links);

  if (selectedId && !nodes.some((node) => node.node_id === selectedId)) {
    selectedId = null;
    renderInspector(null);
  }
}

function zoomBy(factor) {
  const cam = graph.camera().position;
  const target = graph.controls().target;

  moveCamera(
    {
      x: target.x + (cam.x - target.x) * factor,
      y: target.y + (cam.y - target.y) * factor,
      z: target.z + (cam.z - target.z) * factor
    },
    undefined,
    300
  );
}

function onNodeClick(node) {
  selectedId = node.node_id;
  renderInspector(node);

  if (
    Number.isFinite(node.x) &&
    Number.isFinite(node.y) &&
    Number.isFinite(node.z)
  ) {
    const distance = 260;

    moveCamera(
      { x: node.x, y: node.y, z: node.z + distance },
      { x: node.x, y: node.y, z: node.z },
      700
    );
  }
}

function renderInspector(node) {
  const inspectorEmpty = $("#inspector-empty");
  const inspector = $("#inspector");

  if (!inspector || !inspectorEmpty) return;

  inspectorEmpty.classList.toggle("hidden", Boolean(node));
  inspector.classList.toggle("hidden", !node);

  if (!node) {
    inspector.innerHTML = "";
    return;
  }

  const type =
    node.entity_type ||
    node.event_type ||
    node.node_kind ||
    "Node";

  const connectedEdges = graphData.edges.filter(
    (edge) =>
      edge.from_node === node.node_id ||
      edge.to_node === node.node_id
  );

  const neighbors = connectedEdges.map((edge) => {
    const neighborId =
      edge.from_node === node.node_id
        ? edge.to_node
        : edge.from_node;

    return {
      edge,
      node: nodeById.get(neighborId)
    };
  });

  const attributes =
    node.attributes &&
    typeof node.attributes === "object" &&
    !Array.isArray(node.attributes)
      ? node.attributes
      : {};

  const attributeHtml = Object.entries(attributes)
    .slice(0, 12)
    .map(([key, value]) => {
      let displayValue;

      try {
        displayValue =
          typeof value === "object" && value !== null
            ? JSON.stringify(value)
            : String(value ?? "—");
      } catch {
        displayValue = "[Unserializable value]";
      }

      return `<div>
        <span style="color:#72829b">${esc(key)}</span><br>
        ${esc(displayValue)}
      </div>`;
    })
    .join("");

  const sourceIds = Array.isArray(node.source_ids)
    ? node.source_ids
    : node.source_ids != null
      ? [node.source_ids]
      : [];

  const sourceRefs = Array.isArray(node.source_record_refs)
    ? node.source_record_refs
    : node.source_record_refs != null
      ? [node.source_record_refs]
      : [];

  const neighborsHtml = neighbors
    .slice(0, 10)
    .map(({ edge, node: neighbor }) => `
      <div>
        <span style="color:${
          edge.edge_class === "identity_candidate"
            ? "#ffbd66"
            : "#9aa9c0"
        }">${esc(edge.edge_type || edge.edge_class || "relationship")}</span><br>
        ${esc(neighbor?.display_label || neighbor?.node_id || "Unknown node")}
      </div>
    `)
    .join("");

  inspector.innerHTML = `
    <div class="node-title">${esc(node.display_label || node.node_id)}</div>
    <span class="node-kind">${esc(type)}</span>

    <div class="detail-grid">
      <div class="detail-cell">
        <div class="detail-label">Confidence</div>
        <div class="detail-value">
          ${node.confidence == null ? "Unknown" : esc(node.confidence)}
        </div>
      </div>

      <div class="detail-cell">
        <div class="detail-label">Node kind</div>
        <div class="detail-value">${esc(node.node_kind)}</div>
      </div>

      <div class="detail-cell">
        <div class="detail-label">Connections</div>
        <div class="detail-value">${connectedEdges.length}</div>
      </div>

      <div class="detail-cell">
        <div class="detail-label">Identity status</div>
        <div class="detail-value">
          ${esc(node.identity_status || "Not specified")}
        </div>
      </div>
    </div>

    ${Object.keys(attributes).length ? `
      <div class="detail-block">
        <h4>ATTRIBUTES</h4>
        <div class="detail-list">${attributeHtml}</div>
      </div>
    ` : ""}

    ${sourceIds.length ? `
      <div class="detail-block">
        <h4>SOURCE IDS</h4>
        <div class="detail-list">
          ${sourceIds.map((value) => `<div>${esc(value)}</div>`).join("")}
        </div>
      </div>
    ` : ""}

    ${sourceRefs.length ? `
      <div class="detail-block">
        <h4>SOURCE RECORD REFERENCES</h4>
        <div class="detail-list">
          ${sourceRefs.map((value) => `<div>${esc(value)}</div>`).join("")}
        </div>
      </div>
    ` : ""}

    ${neighborsHtml ? `
      <div class="detail-block">
        <h4>CONNECTED NODES (${connectedEdges.length})</h4>
        <div class="detail-list">${neighborsHtml}</div>
      </div>
    ` : ""}

    <div class="detail-block">
      <h4>DATA NOTE</h4>
      <div class="detail-list">
        <div style="color:#ffcb83">
          Synthetic fixture · not live-verified
        </div>
      </div>
    </div>

    <button class="neighbor-button" id="focus-neighbors">
      Focus connected nodes (${neighbors.length})
    </button>
  `;

  $("#focus-neighbors")?.addEventListener("click", () => {
    const ids = new Set([
      node.node_id,
      ...neighbors.map((item) => item.node?.node_id).filter(Boolean)
    ]);

    const visibleNodes = graphData.nodes.filter(
      (item) => ids.has(item.node_id)
    );

    const visibleLinks = graphData.edges
      .filter((edge) =>
        ids.has(edge.from_node) &&
        ids.has(edge.to_node) &&
        edgeVisible(edge)
      )
      .map(toLink);

    focusMode = true;
    renderGraph(visibleNodes, visibleLinks, " · FOCUS");

    setTimeout(() => {
      if (graphReady && focusMode) {
        driftPauseUntil = performance.now() + 1500;
        graph.zoomToFit(800, 45);
      }
    }, 250);
  });
}

function showSearch() {
  const query = searchInput?.value.trim().toLowerCase() || "";

  if (!query) {
    searchResults?.classList.add("hidden");
    refresh();
    return;
  }

  const matches = graphData.nodes
    .filter((node) => getSearchText(node).includes(query))
    .slice(0, 8);

  if (searchResults) {
    searchResults.innerHTML = matches.length
      ? matches.map((node, index) => `
          <div
            class="search-result"
            data-index="${index}"
            role="button"
            tabindex="0"
          >
            ${esc(node.display_label || node.node_id)}
            <small>
              ${esc(node.entity_type || node.event_type || node.node_kind)}
              · ${esc(node.node_id)}
            </small>
          </div>
        `).join("")
      : `<div class="search-result">No matching nodes</div>`;

    searchResults.classList.remove("hidden");

    searchResults
      .querySelectorAll(".search-result[data-index]")
      .forEach((element) => {
        const selectResult = () => {
          const node = matches[Number(element.dataset.index)];
          if (!node) return;

          const nodeCluster = cluster(node);

          clusterFilters.forEach((checkbox) => {
            if (checkbox.value === nodeCluster) {
              checkbox.checked = true;
            }
          });

          if (
            node.node_kind === "unresolved_reference" &&
            layer.unresolved
          ) {
            layer.unresolved.checked = true;
          }

          Object.values(layer).forEach((checkbox) => {
            if (checkbox) checkbox.checked = true;
          });

          searchInput.value = "";
          searchResults.classList.add("hidden");
          refresh();

          const displayedNode = graphData.nodes.find(
            (item) => item.node_id === node.node_id
          );

          if (displayedNode) onNodeClick(displayedNode);
        };

        element.addEventListener("click", selectResult);

        element.addEventListener("keydown", (event) => {
          if (event.key === "Enter" || event.key === " ") {
            event.preventDefault();
            selectResult();
          }
        });
      });
  }

  refresh();
}

function clearFilters() {
  clusterFilters.forEach((checkbox) => {
    checkbox.checked = true;
  });

  Object.values(layer).forEach((checkbox) => {
    if (checkbox) checkbox.checked = true;
  });

  if (searchInput) searchInput.value = "";

  searchResults?.classList.add("hidden");
  refresh();
}

function resetAll() {
  selectedId = null;
  hoveredId = null;
  focusMode = false;

  renderInspector(null);
  showTip(null);
  clearFilters();

  setTimeout(() => fitCamera(900), 100);
}

/* ---------- Graph setup ---------- */

function initializeGraph() {
  const graphInstance = ForceGraph3D({
    rendererConfig: { alpha: true, antialias: true }
  })(graphContainer)
    .backgroundColor("rgba(0,0,0,0)")
    .showNavInfo(false)
    .enableNodeDrag(false)
    .nodeId("node_id")
    .nodeLabel(() => "")
    .nodeThreeObject(nodeObject)
    .nodeThreeObjectExtend(false)
    .linkSource("source")
    .linkTarget("target")
    .linkThreeObject(edgeObject)
    .linkThreeObjectExtend(false)
    .linkPositionUpdate((line, { start, end }, link) => {
      updateEdgeCurve(line, start, end, link);
      return true; // we position the whole curve ourselves
    })
    .linkDirectionalParticles(0)
    .linkDirectionalArrowLength(0)
    .cooldownTicks(40)
    .onNodeClick(onNodeClick)
    .onNodeHover((node) => {
      hoveredId = node ? node.node_id : null;
      graphContainer.style.cursor = node ? "pointer" : "";
      showTip(node);
    })
    .onBackgroundClick(() => {
      selectedId = null;
      renderInspector(null);
    });

  // Radial background gradient lives on the container; the canvas is transparent.
  graphContainer.style.background =
    "radial-gradient(ellipse at 50% 45%, #0b1220 0%, #070b14 55%, #05080f 100%)";

  // Positions are pinned by computeCircularLayout(); physics is disabled.
  graphInstance.d3Force("charge").strength(0);
  graphInstance.d3Force("link").strength(0);

  graphReady = true;

  graphInstance.controls().addEventListener("start", () => {
    userTouched = true;
  });

  if (typeof ResizeObserver !== "undefined") {
    resizeObserver = new ResizeObserver(() => {
      const width = graphContainer.clientWidth;
      const height = graphContainer.clientHeight;

      if (width > 0 && height > 0) {
        graphInstance.width(width);
        graphInstance.height(height);
      }
    });

    resizeObserver.observe(graphContainer);
  }

  return graphInstance;
}

let graph;

try {
  graph = initializeGraph();
} catch (error) {
  console.error("[Cortex] Graph initialization failed:", error);
  setStatus("GRAPH INIT ERROR");
  setEmptyState(`Graph initialization failed: ${error.message}`);
  throw error;
}

buildBackdrop();
createOverlayUI();
requestAnimationFrame(frame);

/* ---------- Data loading ---------- */

const DATA_URL = `${import.meta.env.BASE_URL}stage_3_zendesk_knowledge_graph.json`;

setStatus("LOADING GRAPH");

fetch(DATA_URL)
  .then(async (response) => {
    if (!response.ok) {
      throw new Error(
        `Could not load ${DATA_URL} (HTTP ${response.status}). ` +
        "Ensure the file is inside the project's public/ directory."
      );
    }

    return response.json();
  })
  .then((data) => {
    if (
      !data ||
      !Array.isArray(data.nodes) ||
      !Array.isArray(data.edges)
    ) {
      throw new Error("JSON must contain top-level nodes and edges arrays.");
    }

    const validNodes = data.nodes.filter((node) => {
      if (!node || node.node_id == null) {
        console.warn("[Cortex] Skipping node without node_id:", node);
        return false;
      }

      return true;
    });

    const nodeIds = new Set(validNodes.map((node) => node.node_id));

    const validEdges = data.edges.filter((edge) => {
      if (!edge || edge.from_node == null || edge.to_node == null) {
        console.warn("[Cortex] Skipping edge missing from_node/to_node:", edge);
        return false;
      }

      if (!nodeIds.has(edge.from_node) || !nodeIds.has(edge.to_node)) {
        console.warn("[Cortex] Skipping edge pointing to a missing node:", edge);
        return false;
      }

      return true;
    });

    graphData = { nodes: validNodes, edges: validEdges };

    // Lookup tables used by sizing, highlighting and tooltips.
    nodeById.clear();
    degreeMap.clear();
    adjacency.clear();

    validNodes.forEach((node) => {
      nodeById.set(node.node_id, node);
      degreeMap.set(node.node_id, 0);
      adjacency.set(node.node_id, new Set());
    });

    validEdges.forEach((edge) => {
      degreeMap.set(edge.from_node, (degreeMap.get(edge.from_node) || 0) + 1);
      degreeMap.set(edge.to_node, (degreeMap.get(edge.to_node) || 0) + 1);
      adjacency.get(edge.from_node)?.add(edge.to_node);
      adjacency.get(edge.to_node)?.add(edge.from_node);
    });

    maxDegree = Math.max(1, ...degreeMap.values());

    layoutMeta = computeCircularLayout(graphData.nodes);
    buildClusterOverlays();
    refresh();

    setStatus("FIXTURE LOADED");

    if (graphData.nodes.length === 0) {
      setEmptyState("The JSON loaded successfully, but it contains no valid nodes.");
      return;
    }

    requestAnimationFrame(() => {
      const width = graphContainer.clientWidth;
      const height = graphContainer.clientHeight;

      if (width > 0 && height > 0) {
        graph.width(width);
        graph.height(height);
      }

      fitCamera(1000);
    });

    setTimeout(() => {
      if (!focusMode && !userTouched && selectedId == null && graphData.nodes.length) {
        fitCamera(900);
      }
    }, 1800);
  })
  .catch((error) => {
    console.error("[Cortex] Graph loading failed:", error);

    setStatus("LOAD ERROR");
    setCounts(0, 0);
    setEmptyState(`Could not load graph data: ${error.message}`);

    if (emptyState) {
      emptyState.style.whiteSpace = "normal";
      emptyState.style.maxWidth = "min(500px, 85%)";
    }
  });

/* ---------- Event wiring ---------- */

Object.values(layer).forEach((checkbox) => {
  checkbox?.addEventListener("change", refresh);
});

clusterFilters.forEach((checkbox) => {
  checkbox.addEventListener("change", refresh);
});

searchInput?.addEventListener("input", showSearch);

searchInput?.addEventListener("keydown", (event) => {
  if (event.key === "Escape") {
    searchInput.value = "";
    searchResults?.classList.add("hidden");
    refresh();
  }

  if (event.key === "Enter") {
    searchResults
      ?.querySelector(".search-result[data-index]")
      ?.click();
  }
});

$("#reset-view")?.addEventListener("click", resetAll);
$("#clear-filters")?.addEventListener("click", clearFilters);
$("#zoom-in")?.addEventListener("click", () => zoomBy(0.7));
$("#zoom-out")?.addEventListener("click", () => zoomBy(1.4));
$("#fit-graph")?.addEventListener("click", () => fitCamera(800));

window.addEventListener("beforeunload", () => {
  resizeObserver?.disconnect();
});