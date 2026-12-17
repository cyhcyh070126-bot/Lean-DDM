const {chromium}=require('playwright-core'),assert=require('node:assert/strict');
const {pathToFileURL}=require('node:url'),path=require('node:path');
(async()=>{
 const b=await chromium.launch({headless:true});
 try{
  const p=await b.newPage({viewport:{width:1360,height:836}});
  const failures=[];
  p.on('pageerror',e=>{failures.push(e.message);console.log(e.message)});
  p.on('request',r=>{if(!r.url().startsWith('file:'))failures.push(r.url())});
  await p.goto(pathToFileURL(path.resolve('explorer.html')).href);
  await p.waitForTimeout(270);
  if(process.argv[2])await p.screenshot({path:path.join(process.argv[2],'atlas70.png')});
  assert.deepEqual(failures,[]);
  assert.equal(await p.innerText('#key'),'DDM.Schur.condensation');
  await p.click('#next');assert.equal(await p.innerText('#key'),'DDM.Schwarz.geometric');
  for(let step=2;step<8;step++)await p.click('#next');
  await p.click('#next');assert.equal(await p.innerText('#key'),'DDM.Schur.condensation');
  await p.fill('#search','TraceRecovery.exact_error');await p.press('#search','Enter');
  assert.equal(await p.innerText('#key'),'DDM.TraceRecovery.exact_error');
  assert.match(await p.innerText('#source'),/^theorem exact_error/);
  assert.match(await p.getAttribute('#location a','href'),/TraceRecovery.lean#L113$/);
  await p.locator('#tabs button').nth(1).click();
  assert.match(await p.innerText('#adj'),/inexact/);
  await p.locator('#adj button').filter({hasText:'TraceRecovery.inexact'}).first().click();
  assert.equal(await p.innerText('#key'),'DDM.TraceRecovery.inexact');
  await p.click('#play');await p.waitForTimeout(265);await p.click('#play');
  const middle=Number(await p.inputValue('#scrub'));
  assert(middle>0&&middle<900);
  await p.click('#show');
  await p.click('#spin');await p.waitForTimeout(260);await p.click('#spin');
  assert.equal(await p.getAttribute('#spin','aria-pressed'),'false');
  await p.click('#in');await p.click('#out');await p.click('#reset');
  const r=await p.locator('canvas').boundingBox();
  await p.mouse.move(r.width*.45,r.y+r.height*.6);await p.mouse.down();
  await p.mouse.move(r.width*.72,r.y+r.height*.44,{steps:5});await p.mouse.up();
  await p.waitForTimeout(160);await p.click('#reset');await p.waitForTimeout(180);
  const [x,y]=await p.evaluate(()=>{let n=D.nodes[D.stops[0].mod];const {width:w,height:h}=document.getElementById('map').getBoundingClientRect();
    const a=Math.min(w/904,(h-151)/947);return [w/2+(n.p[0]-500)*a,h/2-20+(n.p[1]-500)*a]});
  // A zoom in and out over the same trace must leave that trace under the pointer.
  await p.mouse.move(x+r.x,y+r.y);await p.waitForTimeout(80);
  assert.match(await p.innerText('#tip'),/DDM\.Schur +·/);
  for(const delta of [-120,120,-120,120]){
    await p.mouse.wheel(0,delta);await p.waitForTimeout(100);
    await p.mouse.move(x+r.x+1,y+r.y);await p.mouse.move(x+r.x,y+r.y);
    assert.match(await p.innerText('#tip'),/DDM\.Schur +·/);
  }
  await p.mouse.click(x+r.x,y+r.y);
  assert.equal(await p.innerText('#key'),'DDM.Schur.condensation');
  await p.setViewportSize({width:390,height:844});await p.waitForTimeout(160);
  await p.fill('#search','WindowDN.converges');await p.press('#search','Enter');await p.waitForTimeout(80);
  if(process.argv[2])await p.screenshot({path:path.join(process.argv[2],'mobile70.png'),fullPage:true});
  assert.equal(await p.innerText('#key'),'DDM.WindowDN.converges');
  assert(await p.evaluate(()=>document.documentElement.scrollWidth<=390));
  assert.deepEqual(failures,[]);
  console.log('Offline, eight stops, source links, body references, search, scrubbing, rotation, zoom, picking and mobile layout passed.');
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
