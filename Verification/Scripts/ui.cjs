/* Optional offline smoke test. Use Playwright Chromium or DDM_CHROME. */
const {chromium}=require('playwright');
const {pathToFileURL}=require('node:url');
const path=require('node:path');
const assert=require('node:assert/strict');
async function test(){
 const browser=await chromium.launch({headless:true,executablePath:process.env.DDM_CHROME||undefined});
 const errors=[],network=[];
 try {
  const p=await browser.newPage({viewport:{width:1450,height:940},locale:'en-US',offline:true});
  p.setDefaultTimeout(4500);
  p.on('pageerror',err=>{errors.push(err.message);console.error(err.message);});
  p.on('request',r=>{if(/^https?:/.test(r.url()))network.push(r.url());});
  const shot=async file=>{if(process.env.DDM_PREVIEWS)await p.screenshot({path:path.join(process.env.DDM_PREVIEWS,file+'.png')});};
  const tab=m=>p.locator('[data-mode="'+m+'"]').click();
  const count=()=>p.locator('.dot').count();
  const read=()=>p.locator('#panel').innerText();
  await p.goto(pathToFileURL(path.resolve('Visualization/Website/index.html')).href);
  const totals=await p.locator('#payload').evaluate(el=>{
   const rows=JSON.parse(el.textContent).nodes;return [rows.length,rows.filter(n=>!n.generated).length];
  });
  assert.equal(await p.locator('html').getAttribute('lang'),'en');
  assert.equal(await count(),totals[1]);
  await shot('proof');
  await p.locator('[data-n="FEMNO.bias_example"]').click();
  assert.match(await read(),/FEMNO.bias_example/);
  await p.locator('#find').fill('robin_optimum');
  await p.locator('#find').press('Enter');
  assert.match(await read(),/DDM.Modes.robin_optimum/);
  await p.locator('#tech').check();assert.equal(await count(),totals[0]);
  await p.locator('#scope').check();assert.ok(await count()<totals[0] && await count()>1);
  await p.locator('#scope').uncheck();await p.locator('#tech').uncheck();
  await p.locator('#branch').selectOption('Schur');assert.equal(await count(),14);
  await p.locator('#kind').selectOption('b');
  await p.locator('#plus').click();await p.locator('#reset').click();
  const download=p.waitForEvent('download');await p.locator('#export').click();
  assert.match((await download).suggestedFilename(),/svg$/);
  await tab('tree');await shot('tree');
  await p.getByText('Stable splitting',{exact:true}).click();
  assert.match(await read(),/Stable splitting/);
  await tab('concept');await shot('concept');
  const obscured=await p.evaluate(()=>{
   const issues=[];
   const boxes=Array.from(document.querySelectorAll('.topic'),el=>{
    const {x,y,width,height}=el.getBBox();
    const {e,f}=el.getCTM(), m=el.transform.baseVal.consolidate().matrix;
    if(!Number.isFinite(e+f))issues.push('Invalid position '+el.dataset.m);
    return {id:el.dataset.m,x:x+m.e,y:y+m.f,w:width,h:height};
   });
   for(const a of boxes)for(const b of boxes)if(a.id<b.id &&
       a.x<b.x+b.w && b.x<a.x+a.w && a.y<b.y+b.h && b.y<a.y+a.h)
    issues.push(a.id+' overlaps '+b.id);
   const edges=document.querySelectorAll('path[data-from]');
   for(const edge of edges){
    const {from,to}=edge.dataset,len=edge.getTotalLength();
    const end=edge.getPointAtLength(len), target=boxes.find(b=>b.id===to);
    const gap=Math.max(target.x-end.x,end.x-target.x-target.w,target.y-end.y,end.y-target.y-target.h);
    if(gap<0||gap>4)issues.push(from+' → '+to+' endpoint gap '+gap);
    for(const b of boxes)if(b.id!==from && b.id!==to){
     for(let k=0;k<=len;k+=3){
      const pt=edge.getPointAtLength(k);
      if(pt.x>b.x && pt.x<b.x+b.w && pt.y>b.y && pt.y<b.y+b.h){
       issues.push(from+' → '+to+' behind '+b.id);break;
      }
     }
    }
   }
   const src=JSON.parse(document.querySelector('#payload').textContent);
   if(edges.length!==src.concepts.length||boxes.length!==Object.keys(src.modules).length)
    issues.push('Missing concepts');
   return issues;
  });
  assert.deepEqual(obscured,[]);
  await p.locator('.topic[data-m="Vector"]').click();assert.match(await read(),/coupled error directions/);
  await tab('refs');await p.locator('#query').fill('10.1137/1034116');
  await p.locator('#level').selectOption('DOI metadata');
  assert.match(await read(),/Space Decomposition/);
  await p.locator('#year').selectOption('1992');await shot('bib');
  await p.locator('#year').selectOption('');
  for(const {requested,returned} of require('../References/aliases.json').matches){
   await p.locator('#query').fill(requested);
   const citation=await read();
   assert.ok(citation.includes(returned.title)&&citation.includes(requested)&&citation.includes(returned.doi),requested);
   assert.ok(citation.includes('Cited by'),requested);
  }
  await tab('classic');
  for(const key of ['step_two_insufficient','step_three','example_slow','arbitrarily_slow','transient','blind_grid','dirichlet_neumann','local_uniform','dense_proper','op_sq','halperin','physical_iff','orthogonal_iff','uniform_iff','half_fails','end_to_end','false_stop','schwarz_dense_iff']){
    await p.locator('#needle').fill(key);assert.ok((await read()).includes(key),key);
  }
  assert.match(await read(),/schwarz_dense_iff/);await p.locator('#needle').fill('');
  await p.locator('#original').selectOption('schwarz');
  await p.locator('[data-result="H2"]').click();assert.match(await read(),/glue/);await shot('classic');
  await p.locator('[data-id="DDM.Alternating.glue"]').click();assert.match(await read(),/DDM.Alternating.glue/);
  await tab('stop');await shot('stop');assert.match(await read(),/would stop too early/);
  await p.locator('#wideStop').click();assert.match(await read(),/Tolerance not reached/);
  await p.locator('#passStop').click();assert.match(await read(),/Safe to stop/);
  await p.locator('#earlyStop').click();assert.match(await read(),/would stop too early/);
  await p.locator('[data-id="DDM.Budget.uniform_iff"]').click();
  assert.match(await read(),/DDM.Budget.uniform_iff/);
  await tab('demo');assert.match(await read(),/Converges to a biased fixed point/);
  await shot('demo');await p.locator('#unstable').click();assert.match(await read(),/Error can grow/);
  await p.locator('#edge').click();assert.match(await read(),/Critical threshold/);
  await p.locator('#exact').click();assert.match(await read(),/Converges to the true solution/);
  await p.locator('#study').click();
  assert.match(await read(),/Cached increments/);
  await p.locator('#measure').selectOption('increment');assert.match(await read(),/Normalized increment/);
  await p.locator('#measure').selectOption('residual');await shot('experiment');
  if(process.argv.includes('--export')){
    const chart=p.waitForEvent('download');await p.locator('#saveChart').click();
    await (await chart).saveAs(path.resolve('Experiments/traces.svg'));
  }
  await p.locator('#scalar').click();
  await p.setViewportSize({width:390,height:844});
  for(const m of ['proof','tree','concept','classic','refs','stop','demo']){
    await tab(m);if(m==='proof'){await p.locator('#branch').selectOption('');await shot('mobile');}
    assert.ok(await p.locator('nav').evaluate(el=>el.scrollWidth<=el.clientWidth+1),m+' navigation overflow');
    assert.doesNotMatch(await p.locator('body').innerText(),/\p{Script=Han}/u);
    assert.ok(await p.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth),m+' mobile overflow');
  }
  await p.locator('#study').click();
  assert.ok(await p.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  await tab('proof');await p.locator('#levelProof').selectOption('review');
  assert.equal(await count(),Object.keys(require('../docs/Blueprint/review.json')).length);
  assert.deepEqual(errors,[]);assert.deepEqual(network,[]);
  console.log('8 views, 2 viewports, offline search, SVG export, proof filters, citations, four experiments passed');
 } finally {await browser.close();}
}
test().catch(err=>{console.error(err);process.exitCode=1;});
