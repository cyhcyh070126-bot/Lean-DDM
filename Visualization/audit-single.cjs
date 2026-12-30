// Check both the film and the independently sampled image sequences.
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
      const cv=document.createElement('canvas'),stats=[];
      for(const frames of [1200,1400]) for(const small of [false,true]){
        cv.width=1080;cv.height=small?1980:864;
        const ref=single.frame(cv,0,small);
        const front=cv.toDataURL();
        let nearest=Infinity,gap=Infinity,spacing=Infinity,maxStep=0;
        const ys=ref.labels.map(n=>[n.y0]);
        const names=new Map(D.decl.map(([id,m,line,kind])=>[id,{m,line,kind}]));
        const step=small?116:49;
        for(let i=0;i<=frames;i++){
          const {labels,nodes,elbow,project}=single.frame(cv,i/frames,small,i===frames);
          check(new Set(labels.map(n=>n.i)).size===31,'missing label');
          for(const [k,n] of labels.entries()){
            const r=ref.labels[k];
            check(n.theorem===r.theorem&&n.x0===r.x0&&n.isLeft===r.isLeft,'changed side or identity');
            if(k>0&&labels[k-1].isLeft===n.isLeft){
              const sep=n.y0-labels[k-1].y0;
              spacing=Math.min(spacing,sep);
              check(sep>=step-1e-6,'overlapping labels')
            }
            check(n.y0>=(small?83:32)&&n.y0<=cv.height-(small?83:32),'caption clipped');
            maxStep=Math.max(maxStep,Math.abs(ys[k].at(-1)-n.y0));
            ys[k].push(n.y0);
            const anchor=names.get(n.theorem);
            check(anchor.m===n.i&&anchor.line&&anchor.kind==='theorem','wrong anchor');
            check(n.x===nodes[n.i][0]&&n.y===nodes[n.i][1],'disconnected leader')
          }
          for(const [x,y] of nodes.concat(tips.map(t=>project(t.point)))){
            nearest=Math.min(nearest,x,1080-x,y,cv.height-y);
            gap=Math.min(gap,x-elbow,1080-elbow-x);
          }
        }
        check(nearest>4&&gap>0,'drawing margin '+nearest+' / '+gap);
        check(cv.toDataURL()===front,'loop seam');
        const ranges=ys.map(row=>Math.max(...row)-Math.min(...row));
        check(ranges.every(r=>r>1)&&maxStep<2,'fixed or jumping labels');
        stats.push({small,frames,nearest,gap,anchors:frames*ref.labels.length,spacing,maxStep,ranges:ranges.map(Math.round)})
      }
      return stats
    });
    console.log(result);
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
