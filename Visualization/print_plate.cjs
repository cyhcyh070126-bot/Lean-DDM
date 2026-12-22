// Render the static SVGs as isolated local images. One base64 PDF per line.
const fs = require("node:fs");
const { chromium } = require("playwright-core");

async function render(files) {
  const browser = await chromium.launch({headless: true});
  try {
    const ctx = await browser.newContext({offline: true});
    const page = await ctx.newPage();
    for (const name of files) {
      const source = fs.readFileSync(name);
      const box = source.toString("utf8").match(/viewBox="0 0 ([\d.]+) ([\d.]+)"/);
      if (!box) throw new Error("Missing viewBox in " + name);
      const w = 1440, h = w * Number(box[2]) / Number(box[1]);
      await page.setContent(`<style>
        @page { size: ${w}px ${Math.ceil(h) + 1}px; margin: 0 }
        body { margin: 0; overflow: hidden }
        img { display: block; width: ${w}px; height: ${h}px }
        </style><img src="data:image/svg+xml;base64,${source.toString("base64")}">`);
      await page.evaluate(async () => {
        await document.images[0].decode();
        await document.fonts.ready;
      });
      const data = await page.pdf({preferCSSPageSize: true, printBackground: true});
      process.stdout.write(data.toString('base64') + '\n');
    }
  } finally {
    await browser.close();
  }
}

render(JSON.parse(fs.readFileSync(0, "utf8"))).catch(e => {
  console.error(e);
  process.exitCode = 1;
});
