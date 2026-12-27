const {chromium}=require('playwright-core'),assert=require('node:assert/strict');
const {pathToFileURL}=require('node:url'),path=require('node:path');
(async()=>{
 // Keep the same canvas backend across the two readbacks in the Fit test.
 const b=await chromium.launch({headless:true,args:['--disable-accelerated-2d-canvas']});
 try{
  const p=await b.newPage({viewport:{width:1360,height:836}});
  const expected=require('./source-revision.json').commit;
  const failures=[];
  p.on('pageerror',e=>{failures.push(e.message);console.log(e.message)});
  p.on('request',r=>{if(!r.url().startsWith('file:'))failures.push(r.url())});
  await p.goto(pathToFileURL(path.resolve('explorer.html')).href);
  await p.waitForTimeout(270);
  if(process.argv[2])await p.screenshot({path:path.join(process.argv[2],'atlas70.png')});
  assert.deepEqual(failures,[]);
  assert.equal(await p.innerText('#key'),'DDM.Poisson.primitive');
  const paths=await p.evaluate(()=>D.routes.map(r=>r.steps.map(s=>D.decl[s.id][0])));
  assert.equal(paths.length,require('./manifest.json').counts.routes);
  assert.equal(paths.length,129);
  for (const [i,steps] of paths.entries()){
    await p.selectOption('#route',String(i));
    for (const [j,key] of steps.entries()){
      assert.equal(await p.innerText('#key'),key);
      assert.equal(await p.innerText('#steps [aria-pressed=true]'),String(j+1));
      assert.ok((await p.innerText('#source')).includes('theorem '));
      assert.ok((await p.getAttribute('#location a','href')).includes('/blob/'+expected+'/'));
      if(j+1<steps.length)await p.click('#next');
    }
    await p.locator('#steps button').first().click();
    assert.equal(await p.innerText('#key'),steps[0]);
  }
  await p.selectOption('#route','film');
  assert.equal(await p.innerText('#key'),'DDM.Schur.condensation');
  await p.click('#next');assert.equal(await p.innerText('#key'),'DDM.Schwarz.geometric');
  for(let step=2;step<8;step++)await p.click('#next');
  await p.click('#next');assert.equal(await p.innerText('#key'),'DDM.Schur.condensation');
  for(const [module,name,line] of [['HistoryGuard','converges_and_stops',101],['IncrementTest','feasible_iff',62],
                                   ['IncrementTest.Example','more_calls',190],
                                   ['NonlinearLift','nonlinear_solve',261],['SmallLoad','load_cubic',85]]){
    await p.fill('#search',module+'.'+name);await p.press('#search','Enter');
    assert.equal(await p.innerText('#key'),'DDM.'+module+'.'+name);
    assert.ok((await p.innerText('#source')).includes('theorem '+name));
    assert.ok((await p.getAttribute('#location a','href')).endsWith('/Supplements/Atlas/'+module.split('.')[0]+'.lean#L'+line));
  }
  await p.fill('#search','DiskSquare.classical');await p.press('#search','Enter');
  assert.equal(await p.innerText('#key'),'DDM.DiskSquare.classical');
  assert.ok((await p.getAttribute('#location a','href')).endsWith('/docs/Proofs.md?plain=1#L4411'));
  await p.fill('#search','TraceRecovery.exact_error');await p.press('#search','Enter');
  assert.equal(await p.innerText('#key'),'DDM.TraceRecovery.exact_error');
  assert.match(await p.innerText('#source'),/^theorem exact_error/);
  assert.match(await p.getAttribute('#location a','href'),/TraceRecovery.lean#L113$/);
  await p.locator('#tabs button').nth(1).click();
  assert.match(await p.innerText('#adj'),/inexact/);
  await p.locator('#adj button').filter({hasText:'TraceRecovery.inexact'}).first().click();
  assert.equal(await p.innerText('#key'),'DDM.TraceRecovery.inexact');
  assert.equal(await p.inputValue('#layout'),'dendrite');
  const pin=await p.locator('#location a').getAttribute('href');
  await p.selectOption('#layout','fibers');
  await p.waitForTimeout(140);
  assert.equal(await p.innerText('#key'),'DDM.TraceRecovery.inexact');
  assert.equal(await p.locator('#location a').getAttribute('href'),pin);
  if(process.argv[2])await p.screenshot({path:path.join(process.argv[2],'fibers72.png')});
  await p.click('#labels');assert.equal(await p.getAttribute('#labels','aria-pressed'),'false');
  await p.click('#labels');
  await p.click('#play');await p.waitForTimeout(265);await p.click('#play');
  const middle=Number(await p.inputValue('#scrub'));
  assert(middle>0&&middle<900);
  await p.selectOption('#layout','dendrite');
  await p.waitForTimeout(180);assert.equal(Number(await p.inputValue('#scrub')),middle);
  await p.click('#show');
  await p.click('#spin');await p.waitForTimeout(260);await p.click('#spin');
  assert.equal(await p.getAttribute('#spin','aria-pressed'),'false');
  await p.click('#in');await p.click('#out');await p.click('#reset');
  const r=await p.locator('canvas').boundingBox();
  for(const key of ['dendrite','fibers']){
    await p.selectOption('#layout',key);await p.waitForTimeout(130);
    const [vx,vy]=await p.evaluate(k=>{
      const g=volume.geometry(k),cv=document.getElementById('map');
      const {width:w,height:h}=cv.getBoundingClientRect();
      const sc=volume.scaleFor(g,w,h-142,true);
      const [x,y]=volume.camera(0,0)(g.points[D.stops[7].mod]);
      return [w/2+sc*x,h/2-20+sc*y]
    },key);
    await p.mouse.click(vx+r.x,vy+r.y);
    assert.equal(await p.innerText('#key'),'DDM.WindowDN.converges');
    await p.click('#prev');assert.equal(await p.innerText('#key'),'DDM.FieldsDN.full_error');
  }
  await p.selectOption('#layout','paper');await p.waitForTimeout(120);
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
  await p.selectOption('#layout','dendrite');
  await p.setViewportSize({width:390,height:844});await p.waitForTimeout(160);
  await p.fill('#search','WindowDN.converges');await p.press('#search','Enter');await p.waitForTimeout(80);
  if(process.argv[2])await p.screenshot({path:path.join(process.argv[2],'mobile70.png'),fullPage:true});
  assert.equal(await p.innerText('#key'),'DDM.WindowDN.converges');
  assert(await p.evaluate(()=>document.documentElement.scrollWidth<=390));
  assert(await p.locator('#labels').isHidden());
  await p.selectOption('#layout','fibers');await p.waitForTimeout(160);
  assert.equal(await p.innerText('#key'),'DDM.WindowDN.converges');
  const canvas=p.locator('#map');
  const pose=async value=>p.waitForFunction(s=>document.getElementById('map').dataset.pose===s,value,{timeout:3000});
  await pose('fibers,0,0,1,0,0');
  // Retain the reference pixels in the page so no image is re-encoded.
  const change=()=>canvas.evaluate(el=>{
    const a=el.getContext('2d').getImageData(0,0,el.width,el.height).data;
    for(let i=3;i<a.length;i+=4)if(a[i]!==255)throw Error('Partly painted backing pixel at '+((i-3)/4));
    if(!window.initialPixels){window.initialPixels=a;return 0}
    const b=window.initialPixels;
    if(a.length!==b.length)throw Error('Canvas size changed');
    let total=0, peak=0, changed=0;
    for(let i=0;i<a.length;i++){
      const d=Math.abs(a[i]-b[i]);
      total+=d; peak=Math.max(peak,d); changed+=d>0
    }
    return [total/a.length,peak,changed]
  });
  await change();
  const client=await p.context().newCDPSession(p);
  const touch=async(type,x)=>client.send('Input.dispatchTouchEvent',{type,
    touchPoints:x?[{x:110,y:265,id:1},{x,y:265,id:2}]:[]});
  await touch('touchStart',235);await touch('touchMove',315);await touch('touchEnd',0);
  await p.waitForFunction(()=>Number(document.getElementById('map').dataset.pose.split(',')[3])>1.3,null,{timeout:3000});
  assert((await change())[0]>1,'Pinch must visibly enlarge the graph');
  await p.click('#reset');await pose('fibers,0,0,1,0,0');
  assert.equal(await p.innerText('#key'),'DDM.WindowDN.converges');
  // The pose is exact. Canvas antialiasing can round a channel by one unit.
  const [mean,peak]=await change();
  assert(peak<=1&&mean<.005,'Changed pixels after Fit, peak '+peak+', mean '+mean);
  assert.deepEqual(failures,[]);
  console.log(paths.length + ' proof routes, all three layouts, pinch, offline use, eight stops, source links, body references, search, scrubbing, rotation, zoom, picking and mobile layout passed.');
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
