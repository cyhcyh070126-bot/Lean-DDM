// Measure rendered glyphs, including math and rotated axis labels, at README width.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {pathToFileURL} = require("node:url");
const {chromium} = require("playwright-core");
const root = path.resolve(__dirname, "..");

function measure() {
  const svg = document.documentElement;
  svg.style.width = "1080px";
  svg.style.height = "auto";
  const box = node => {
    const {left, right, top, bottom} = node.getBoundingClientRect();
    return {left, right, top, bottom, mid: (left + right) / 2};
  };
  const text = [...svg.querySelectorAll('g[id^="text_"], g[id^="data-label-"]')].map(g => ({
    ...box(g), value: [...g.childNodes].find(n => n.nodeType === 8)?.textContent.trim(),
    axis: g.closest('g[id^="axes_"]')?.id
  }));
  const axes = {};
  for (const g of svg.querySelectorAll('g[id^="axes_"]')) {
    // A raster field can leave just the four spines in the vector layer.
    const lines = [...g.querySelectorAll(':scope > g[id^="patch_"] > path')].map(box);
    if (lines.length) {
      const left = Math.min(...lines.map(r => r.left));
      const right = Math.max(...lines.map(r => r.right));
      if (right > left) axes[g.id] = (left + right) / 2;
    }
  }
  return {text, axes, frame: box(svg)};
}

function center(file, i, tag, axes) {
  // These panels have no ordinary axes frame. Use their grid or column edges.
  if (file === "References/Columns/proof.svg") return 1080 * (i + .5) / 3;
  if (file.endsWith("/material-catalogue.svg")) return 1080 * (.25 + i*.5);
  if (file === "Supplements/Reactions/fields.svg") return 1.25 * (52+181+432*(i%2));
  if (file.endsWith("/grid.svg") && i === 0) return 540;
  if (file.endsWith("/patterns.svg") && i < 4) return 1.25 * (108+115+432*(i%2));
  if (file.endsWith("/assembly.svg") && i === 1) return 1.25 * (432+90+156);
  if (file.endsWith("/deluxe.svg") && i < 2) return 1080 * (.25+i*.5);
  if (file.endsWith("/transfer.svg")) return axes["axes_" + (2*i+2)];
  return axes[tag.axis || "axes_" + (i+1)];
}

async function main() {
  const readme = fs.readFileSync(path.join(root, "README.md"), "utf8");
  const files = fs.readFileSync(path.join(__dirname, "plates.txt"), "utf8")
    .split(/\r?\n/).map(line => line.split("|")[0]).filter(name => name.endsWith(".svg"));
  const browser = await chromium.launch({headless: true});
  let figures = 0, panels = 0, worst = 0;
  try {
    const page = await browser.newPage({offline: true, viewport: {width: 1080, height: 1500}});
    for (const file of files) {
      await page.goto(pathToFileURL(path.join(root, file)).href);
      const {text, axes, frame} = await page.evaluate(measure);
      const tags = text.filter(t => /^\([a-z]\)$/.test(t.value)).sort((a,b) => a.value.localeCompare(b.value));
      if (!tags.length) continue;
      figures++;
      for (const [i, tag] of tags.entries()) {
        const context = file + " " + tag.value;
        assert.equal(tag.value, "(" + String.fromCharCode(97+i) + ")", context);
        const title = text.filter(t => t.left >= tag.right && Math.abs(t.bottom-tag.bottom) < 9)
          .sort((a,b) => a.left-b.left)[0];
        assert(title && title.value && tag.right+3 < title.left, context);
        const delta = Math.abs(title.mid - center(file, i, tag, axes));
        // The ink extent can differ slightly from the typographic advance width.
        assert(delta <= 2, context + " heading offset " + delta);
        for (const item of [tag, title]) {
          assert(item.left >= 0 && item.right <= frame.right && item.top >= 0, context);
          for (const other of text) {
            if (other === item) continue;
            if (item === tag && readme.includes(file)) {
              // Leave a gutter even when the top tick technically clears the label.
              const gap = Math.max(item.left-other.right, other.left-item.right,
                                   item.top-other.bottom, other.top-item.bottom);
              assert(gap >= 12, context + " too close to " + other.value + " at 1080 px");
            }
            assert(item.left >= other.right || item.right <= other.left ||
                   item.top >= other.bottom || item.bottom <= other.top,
                   context + " overlaps " + other.value);
          }
        }
        worst = Math.max(worst, delta);
        panels++;
      }
    }
  } finally {
    await browser.close();
  }
  assert(figures >= 49 && panels >= 147, "Missing panel labels");
  console.log(figures, "figures,", panels, "panels, maximum visible offset", worst.toFixed(2), "px at 1080 px.");
}

main().catch(error => { console.error(error); process.exitCode = 1; });
