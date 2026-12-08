# Cortex — 3D Knowledge Graph

A runnable browser-based 3D knowledge graph explorer built from the supplied `knowledge_graph_skeleton.json`.

## Features
- 3D force-directed graph with orbit, pan, and zoom
- Category colors for identity, content, finance, CRM, support, events, and unresolved references
- Filters for source relationships, identity candidates, event context, unresolved references, and semantic clusters
- Search and node inspector with confidence, attributes, source references, and neighboring relationships
- Explicit notice that this supplied dataset is a synthetic fixture and is not live-verified

## Run locally
Requires Node.js 18+.

```bash
npm install
npm run dev
```

Open the localhost URL printed by Vite.

## Build for deployment
```bash
npm run build
npm run preview
```

## Notes
The app visualizes the graph structure and edge classes present in the supplied JSON. It does not merge identity candidates. The visual cluster category is inferred from node entity types for presentation; it does not create new graph edges or assert that nodes are the same person.
