// Check the anchor of every label and all projected tips over the complete movie.
const {chromium}=require('playwright-core');
const {pathToFileURL}=require('node:url');
const path=require('node:path');
(async()=>{
  const browser=await chromium.launch({headless:true});
  try{
    const page=await browser.newPage();
    await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
    for(const file of ['pair.js','single.js'])await page.addScriptTag({path:path.resolve(file)});
    const result=await page.evaluate(()=>{
      const check=(ok,msg)=>{if(!ok)throw Error(msg)};
      const cv=document.createElement('canvas'),frames=1200,stats=[];
      for(const small of [false,true]){
        cv.width=1080;cv.height=small?1240:864;
        const ref=single.frame(cv,0,small);
        const front=cv.toDataURL();
        let nearest=Infinity,gap=Infinity;
        for(let i=0;i<=frames;i++){
          const {labels,nodes,elbow,project}=single.frame(cv,i/frames,small,i===frames);
          check(new Set(labels.map(n=>n.i)).size===18,'missing label');
          for(const [k,n] of labels.entries()){
            const r=ref.labels[k];
            check(n.theorem===r.theorem&&n.x0===r.x0&&n.y0===r.y0,'unstable caption');
            check(D.decl.some(([id,m,line,kind])=>id===n.theorem && m===n.i && line && kind==='theorem'),'wrong anchor');
            check(n.x===nodes[n.i][0]&&n.y===nodes[n.i][1],'disconnected leader')
          }
          for(const [x,y] of nodes.concat(tips.map(t=>project(t.point)))){
            nearest=Math.min(nearest,x,1080-x,y,cv.height-y);
            gap=Math.min(gap,x-elbow,1080-elbow-x);
          }
        }
        check(nearest>4&&gap>0,'drawing margin '+nearest+' / '+gap);
        check(cv.toDataURL()===front,'loop seam');
        stats.push({small,frames,nearest,gap,anchors:frames*18})
      }
      return stats
    });
    console.log(result);
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
