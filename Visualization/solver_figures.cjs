/* Print the solver plates from the same local SVGs displayed in the README.
   Usage and versions are in docs/FIGURES.md. The browser stays offline. */
const fs = require('node:fs');
const path = require('node:path');
const {chromium} = require('playwright');
const {PDFDocument} = require('pdf-lib');
const root = path.resolve(__dirname, '..');

const plates = [
  ['Experiments/Figures/overlap.svg', 'Overlapping Schwarz',
   'How overlap changes the number of sweeps',
   'The sweep count is n and the grid spacing is h. The top panels show the local nodal errors after the first pair of solves with boundary data xy, mesh spacing 1/64 and overlap 1/4. The dashed cuts mark the transfer locations. Widths of 1/16, 1/8, 1/4 and 1/2 take 48, 25, 13 and 7 pairs to reach a maximum nodal error of 10⁻⁸ on each tested mesh. The lower right panel compares the discrete and continuous first-mode factors.',
   'Experiments/Figures/overlap.csv'],
  ['docs/figures/trace-fields.svg', 'Interface reactions',
   'Three reconstructions at the same interface update',
   'The field u is sampled at height y along the interface. A global P1 solve on 4,096 triangles supplies the reference. The dashed vertical line marks the cut at x = 1. Each method recovers both interiors by finite elements after 27 updates. In panel (g), directly substituting the learned reaction leaves a maximum error of 0.0133. The guarded run reaches 1.04 × 10⁻⁸. The lower color scale has a display floor of 10⁻¹⁰. The profiles and reported maxima use the original values.',
   'docs/figures/matched.csv   ·   fit 617'],
  ['docs/figures/trace-loads.svg', 'Stopping tests',
   'A small trace step can leave a large field error',
   'Each row uses five fits on a fixed mesh. The first panel samples the maximum nodal error when the absolute Euclidean step first falls below 10⁻⁸. All 50 hits exceed 10⁻³ in error. The second panel gives the final FE residual as a percentage of the interface load norm. In the last panel each fraction counts FE fallbacks among all guarded updates. All guarded runs reach the residual bound, with 1,566 fallbacks in 1,739 updates.',
   'Experiments/TraceAudit/runs.csv   ·   fits 617–621'],
  ['Supplements/Reactions/fields.svg', 'Plane strain',
   'Stress transfer and displacement error',
   'The same 16 triangles and the same displacement scale appear in all four panels. The dashed rectangle outlines the initial mesh. The displayed mesh uses 65% of the displacement. Orange identifies the shared nodes of the decomposed systems. Exact element stresses transferred as face tractions miss a nodal mode. In the last panel a guarded IQN-ILS run makes three left FE calls in nine updates. Errors are measured in the global energy norm.',
   'Supplements/Reactions/README.md   ·   elasticity.py   ·   fit 17'],
  ['Supplements/Atlas/nonlinear.svg', 'Nonlinear diffusion',
   'Local Newton calls with matched Picard corrections',
   'The fields and histories use one load at amplitude 0.65, fit 625 and tolerance parameter 0.075. The index k counts trace updates. Panel (c) gives errors in units of 10⁻⁸. Concentric markers show coincident histories. The bars total 96 runs per method and amplitude. Across all 288 cases, the constrained network saves 390 calls against two Picard steps and five against the unconstrained network with one Picard step. These counts exclude training and residual evaluation.',
   'Supplements/Atlas/nonlinear.csv   ·   suite C'],
  ['docs/figures/tube-section.svg', 'Static quarter tube',
   'Faster convergence of the learned interface map',
   'The reference ties both quadratic FE meshes at 15,741 interface locations. The index k counts interface updates. At z = 2 we compare the reference with the predicted inner field and the outer FE field recovered at the accelerated trace. The dashed arc marks the interface. Both color bars use units of 10⁻³. IQN-ILS reaches the prescribed defect tolerance in 24 updates, compared with 118 for fixed relaxation. At both exits the relative interface displacement error is approximately 2.09%. Each history uses the reference trace norm for normalization.',
   'Supplements/Refinement/README.md   ·   docs/figures/tube_p2.csv'],
  ['docs/figures/tube-balance.svg', 'Static quarter tube',
   'Checking force balance without a global solution',
   'Here k counts interface updates and the trace defect uses the current trace norm. Two additional local Dirichlet solves supply the reactions at each sample. The imbalance is the norm of their sum divided by the sum of their norms. Between IQN-ILS updates 6 and 24, the trace defect drops by a factor of about 91,300 while the imbalance rises from 9.73% to 11.47%. The connecting segments join measured checkpoints.',
   'docs/TubeBalance.md   ·   four shared checkpoints'],
];

async function print() {
  const numbers = fs.readFileSync(path.join(__dirname,'plates.txt'),'utf8').split(/\r?\n/)
    .filter(line=>line.includes('|')).map(line=>line.split('|')[0]);
  const book = await PDFDocument.create({updateMetadata:false});
  const browser = await chromium.launch({headless:true});
  try {
    const page = await browser.newPage({viewport:{width:1080,height:1520},offline:true});
    for (const [i,[file, topic, title, caption, source]] of plates.entries()) {
      const number = numbers.indexOf(file) + 1;
      if (!number) throw Error('No figure number for ' + file);
      const bytes = fs.readFileSync(path.join(root,file));
      const src = 'data:image/svg+xml;base64,' + bytes.toString('base64');
      const html = [
        '<!doctype html><meta charset="utf-8"><title>Lean-DDM</title><style>',
        '@page{margin:0} *{box-sizing:border-box}body{margin:0;width:1080px;',
        'color:#000000;-webkit-print-color-adjust:exact;font:22px/1.37 "Times New Roman","Liberation Serif",serif}',
        'article{padding:32px 15px 26px}header,footer{display:flex;align-items:center;justify-content:space-between;',
        'font:17px/1.4 "Times New Roman",serif;color:#000000}',
        'header{border-bottom:1px solid #b2c5d4;padding-bottom:12px;letter-spacing:.5px}',
        'strong{color:#000000;letter-spacing:1.2px;font-size:16px}h1{font-size:35px;text-align:center;font-weight:bold;',
        'margin:19px 0 23px;line-height:1.13}img{display:block;width:100%;height:auto}',
        'p{text-align:justify;margin:22px 0 0;padding:15px 0 18px;border-top:1px solid #bfceda}.nowrap{white-space:nowrap}',
        'footer{font-size:17px;color:#000000}</style><article>',
        '<header><strong>LEAN-DDM</strong><span>'+topic+'</span></header>',
        '<h1>'+title+'</h1><img src="'+src+'"><p><b>Fig. '+number+'.</b> '+
          caption.replace(/IQN-ILS|FE–NO|FE–FE|[0-9.]+ × 10[⁻⁰¹²³⁴⁵⁶⁷⁸⁹]+/g,
                          '<span class="nowrap">$&</span>')+'</p>',
        '<footer><span>'+source+'</span><span>'+(i+1)+' / '+plates.length+'</span></footer></article>'
      ].join('');
      await page.setContent(html);
      const height = await page.evaluate(async()=>{
        await document.images[0].decode();
        await document.fonts.ready;
        return Math.ceil(document.querySelector('article').getBoundingClientRect().height)+3;
      });
      const bytesPDF = await page.pdf({width:'1080px',height:height+'px',printBackground:true,
                                       displayHeaderFooter:false,tagged:false});
      const sourcePDF = await PDFDocument.load(bytesPDF,{updateMetadata:false});
      if(sourcePDF.getPageCount()!==1) throw Error('Overflow in '+file);
      const [sheet] = await book.copyPages(sourcePDF,[0]);
      book.addPage(sheet);
      console.log(i+1,file, height);
    }
  } finally {
    await browser.close();
  }
  book.setTitle('Lean-DDM | Domain decomposition and interface solvers');
  book.setAuthor('Lean-DDM');
  const target = path.join(root,'docs/figures/solver-figures.pdf');
  const result = await book.save();
  if(process.argv.includes('--write')) fs.writeFileSync(target, result);
  console.log(book.getPageCount(),'pages,',result.length,'bytes');
}
print().catch(e=>{console.error(e);process.exitCode=1});
