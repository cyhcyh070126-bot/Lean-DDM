// Typeset both viewports with one Graphviz instance. Inputs are local, label-free graphs.
const fs = require("node:fs");
const {instance} = require("@viz-js/viz");

(async () => {
  const viz = await instance();
  if (viz.graphvizVersion !== "16.1.3") throw Error("Graphviz 16.1.3 required");
  const graphs = JSON.parse(fs.readFileSync(0, "utf8"));
  const output = graphs.map(graph => viz.renderString(graph, {engine: "dot", format: "plain"}));
  process.stdout.write(JSON.stringify(output));
})().catch(e => { console.error(e); process.exitCode = 1; });
