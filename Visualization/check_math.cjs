// Validate the mathematical markup used by the tracked Markdown documents.
// See docs/FigureAudit.md for the dependency and the separate GitHub check.
const fs = require("node:fs");
const path = require("node:path");
const {execFileSync} = require("node:child_process");
const {mathjax} = require("mathjax-full/js/mathjax.js");
const {TeX} = require("mathjax-full/js/input/tex.js");
const {SVG} = require("mathjax-full/js/output/svg.js");
const {liteAdaptor} = require("mathjax-full/js/adaptors/liteAdaptor.js");
const {RegisterHTMLHandler} = require("mathjax-full/js/handlers/html.js");
require("mathjax-full/js/input/tex/AllPackages.js");

const root = path.resolve(__dirname, "..");
const adaptor = liteAdaptor();
RegisterHTMLHandler(adaptor);
const tex = new TeX({
  packages: ["base", "ams", "newcommand", "configmacros", "textmacros",
             "boldsymbol", "mathtools", "color", "cancel", "unicode", "upgreek"],
  formatError: (_jax, e) => { throw Error(e.message); },
});
const doc = mathjax.document("", {InputJax: tex, OutputJax: new SVG({fontCache:"none"})});
// Keep display equations within the narrow reading column at the default type size.
const narrow = new Set(["README.md", "References/Elasticity.md", "docs/Mechanics.md", "References/Columns/Corridor.md", "References/Interfaces/README.md", "References/Interfaces/Mesh.md",
  "References/Interfaces/ProbeDesign.md", "References/Interfaces/Corners.md", "References/Interfaces/LinearStep.md", "References/Interfaces/NestedErrors.md", "References/Interfaces/Oblique.md",
  "References/Interfaces/Spectral.md", "References/Interfaces/Completion.md",
  "References/Interfaces/Switching.md", "References/Interfaces/Vary.md", "References/Interfaces/Frame.md",
  "References/Interfaces/Exchange.md", "References/Interfaces/Allocation.md",
  "References/Interfaces/Contrast.md", "References/Interfaces/Bounded.md", "References/Interfaces/Phases.md", "References/Interfaces/BlockTests.md", "References/Interfaces/ScalingSources.md", "docs/Blueprint/Contrast.md"]);
const counts = {files: 0, inline: 0, display: 0};

function check(file, source) {
  const fail = (line, message) => { throw Error(file+" at line "+line+" — "+message); };
  // Fenced code is opaque except for fenced math. Support both $...$ and
  // backtick-protected inline math, along with the two display conventions.
  // Diagram sources use literal Markdown fences within an HTML preformatted block.
  // Keep every line break so diagnostics still refer to the manuscript.
  source = source.replace(/<pre>```mermaid\n[^$`]*?\n```<\/pre>/g,
    s => s.replace(/[^\n]/g, " "));
  const token = /^(```|~~~)([^\n]*)\n([\s\S]*?)^\1[ \t]*$|^\$\n([\s\S]*?)^\$$|\$\$([\s\S]*?)\$\$|\$([^$\n]+)\$/gm;
  const rest = source.replace(token, (whole, fence, language, body, single, pair, inline, pos) => {
    const blank = "\n".repeat(whole.split("\n").length-1);
    if (fence && language.trim() !== "math") return blank;
    const line = source.slice(0,pos).split("\n").length;
    const mode = inline === undefined ? "display" : "inline";
    let value = (body ?? single ?? pair ?? inline).trim();
    const protectedMath = value.startsWith("`") && value.endsWith("`");
    // Markdown consumes these backslashes before the inline TeX parser sees them.
    if (mode === "inline" && !protectedMath && /\\[{},|]/.test(value)) {
      fail(line, "use a backtick-protected formula or a named TeX delimiter");
    }
    if (protectedMath) value = value.slice(1,-1);
    if (!value || value.includes("`") || value.includes("$")) fail(line, "bad math delimiters");
    if (mode === "inline" &&
        /\[[^\]\n]*$/.test(source.slice(Math.max(0,pos-240),pos)) &&
        /^[^\[\]\n]*\]\(/.test(source.slice(pos+whole.length,pos+whole.length+240))) {
      fail(line, "put the link on nearby prose to keep this formula visible");
    }
    // In any Markdown document GitHub can parse a comparison as a tag,
    // even inside a fenced formula. A later > can silently swallow a case.
    if (mode === "display" && /<[A-Za-z]/.test(value)) {
      fail(line, "use \\lt before a letter in display math");
    }
    // A Markdown pass consumes one slash of a TeX row break in dollar displays.
    // Even a well-formed MathML container can then hold a visibly broken formula.
    if (mode === "display" && !fence && value.includes("\\\\")) {
      fail(line, "use a fenced math block for a multiline display");
    }
    // GitHub can add a backslash to a TeX row break at a Markdown line ending.
    if (body !== undefined && /\\[ \t]*\r?\n/.test(value)) {
      fail(line, "avoid a trailing backslash in GitHub math or specify row spacing");
    }
    // GitHub can emit <math-renderer> and then reject the command in the client.
    // Local MathJax accepts both the ordinary and starred forms.
    const rejected = value.match(/\\(operatorname|[hv]?phantom)(?![A-Za-z])/);
    if (rejected) {
      fail(line, "Unsupported on GitHub: "+rejected[1]+". Use upright notation or align at the relation.");
    }
    tex.reset();
    try {
      const svg = adaptor.outerHTML(doc.convert(value, {display: mode==="display"}));
      if ((narrow.has(file) || file.startsWith("References/Interfaces/Coupling/")) && mode === "display") {
        const width = svg.match(/<svg\b[^>]*\bwidth="([\d.]+)ex"/);
        if (!width || Number(width[1]) > 37) {
          fail(line, "display exceeds the 37 ex reading column, split it at a mathematical relation");
        }
      }
      if (/merror|mjx-error|mjx-utext|<text\b|\ufffd|NaN/.test(svg) || !svg.includes("<svg")) {
        fail(line, "missing glyph or invalid SVG");
      }
    } catch (err) {
      fail(line, err.message+" in "+value.slice(0,96));
    }
    counts[mode]++;
    return blank;
  });
  rest.split("\n").forEach((line, i) => {
    if (line.includes("$")) fail(i+1,"unpaired dollar sign");
    if ((line.match(/`/g)||[]).length % 2) fail(i+1,"unpaired inline backtick");
    for (const match of line.matchAll(/`([^`]+)`/g)) {
      if (/\]\(|^\d+(?:\.\d+)* and [A-Z]/.test(match[1])) {
        fail(i+1,"a code span may be swallowing a reference");
      }
    }
  });
  counts.files++;
}

function main() {
  // Exercise both input routes, including equations that parse in local MathJax.
  const assert = require("node:assert/strict");
  for (const cmd of ["operatorname", "operatorname*", "phantom"]) {
    const term = "\\" + cmd + "{f}(x)";
    for (const source of ["$" + term + "$", "\x60\x60\x60math\n" + term + "\n\x60\x60\x60"]) {
      assert.throws(() => check("regression.md", source), /Unsupported on GitHub/);
    }
  }
  assert.throws(() => check("chapter.md", "$$m<a$$"), /before a letter/);
  const twoRows = "\\begin{gathered}a=b\\\\[7pt]c=d\\end{gathered}";
  assert.throws(() => check("chapter.md", "$$" + twoRows + "$$"), /fenced math block/);
  const paths = execFileSync("git", ["ls-files","-z","--","*.md"], {cwd:root})
    .toString("utf8").split("\0").filter(Boolean);
  if (!paths.includes("README.md")) throw Error("No tracked README");
  for (const file of paths) {
    const source = fs.readFileSync(path.join(root,file),"utf8").replace(/\r\n/g,"\n");
    if (/[\ufffd\x00-\x08\x0B-\x0C\x0E-\x1F\x7F-\x9F]/.test(source))
      throw Error("Unexpected control or replacement character in "+file);
    check(file,source);
  }
  if (!counts.inline || !counts.display) throw Error("No inline or display math found");
  console.log("MathJax SVG check",counts);
}

if (require.main === module) main();
module.exports = {check, counts};
