const {chromium}=require('playwright-core'),path=require('node:path'),{pathToFileURL}=require('node:url'),ok=require('node:assert/strict');
(async()=>{
  const b=await chromium.launch({headless:true});
  try{
    for(const width of [1280,390]){
      const p=await b.newPage({viewport:{width,height:844},reducedMotion:width===390?'reduce':'no-preference'});
      const errors=[];p.on('pageerror',e=>errors.push(e.message));p.setDefaultTimeout(4600);
      await p.goto(pathToFileURL(path.resolve('proof-graph.html')).href);
      if(width===390)ok.equal(await p.evaluate(()=>turn),0);
      else await p.waitForFunction(()=>turn>.003);
      await p.locator('#reset').click();ok.equal(await p.evaluate(()=>turn),0);
      const labels=await p.locator('.target').all();
      ok.equal(labels.length,18);
      for(const target of labels){
        const title=(await target.getAttribute('title')).split(' · ')[1];
        await target.click();
        ok.equal(await p.locator('#name').textContent(),title);
        ok((await p.locator('#source').getAttribute('href')).includes('#L'));
        ok((await p.locator('#snippet').textContent()).includes(title.split('.').at(-1)));
        await p.locator('#close').click();
      }
      await p.locator('#find').click();ok.equal(await p.locator('#results button').count(),2104);
      await p.locator('#query').fill('DDM.Schur.condensation');
      await p.getByText('DDM.Schur.condensation',{exact:true}).first().click();
      await p.locator('#more').click();ok((await p.locator('#results button').count())>1);
      await p.keyboard.press('Escape');
      const box=await p.locator('canvas').boundingBox();
      await p.mouse.move(box.x+box.width/2,box.y+box.height/2);
      await p.mouse.down();await p.mouse.move(box.x+box.width*.75,box.y+box.height/2,{steps:3});await p.mouse.up();
      ok(Math.abs((await p.evaluate(()=>turn))-.25)<.008);
      await p.locator('#toggle').click();await p.waitForFunction(()=>turn>.27);
      await p.locator('#toggle').click();
      const info=await p.evaluate(()=>{
        const n=tips.find(t=>t.i===ids.get('DDM.Schur.condensation'));
        const r=canvas.getBoundingClientRect(),[x,y]=scene.project(n.point);
        return [r.left+x*r.width/1080,r.top+y*r.height/(mobile.matches?1240:864)]
      });
      await p.mouse.click(...info);
      ok(await p.locator('dialog').isVisible());ok.equal(errors.length,0);
      const tested=await p.evaluate(()=>records.every(j=>D.snippets[j]&&D.decl[j][2]>0));
      ok(tested);
      console.log(width,'passed rotation, 18 captions, search, filter, drag, tip and all 2104 excerpts.');
      await p.close();
    }
  }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
