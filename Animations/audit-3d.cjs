// Validate identities and the camera envelope independently of the encoder.
const assert=require('node:assert/strict');
const {chromium}=require('playwright-core');
const {pathToFileURL}=require('node:url');
const path=require('node:path');

(async()=>{
  const browser=await chromium.launch({headless:true});
  try{
    const page=await browser.newPage();
    await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
    for(const mode of ['dendrite','fibers']){
      const audit=await page.evaluate(key=>{
        const g=volume.geometry(key);
        const check=(ok,label)=>{if(!ok)throw Error(key+' '+label)};
        const expect=new Map(),observed=new Map();
        for(const [a,b] of D.deps){
          const u=D.decl[a][1],v=D.decl[b][1];
          if(u===v)continue;
          const id=u+'>'+v;
          expect.set(id,(expect.get(id)||0)+1)
        }
        for(const [a,b,n] of D.links){
          check(expect.get(a+'>'+b)===n,'module weight');
        }
        const members=new Set(D.decl.flatMap(([id,m,n,k],j)=>n&&k==='theorem'?[m+':'+j]:[]));
        const counts=[expect.size,members.size];
        for(const edge of g.paths){
          const {a,b,member,p,q,start,end}=edge;
          check(p===g.points[a],'origin');
          check(start>=M[a].t&&end>start&&end<=MAX,'activation');
          if(b<0){
            check(members.delete(a+':'+member),'duplicated or unexpected theorem');
          }else{
            check(member===-1&&q===g.points[b]&&end===M[b].t,'target');
            check(expect.delete(a+'>'+b),'duplicated or unexpected connection');
            if(edge.spine)observed.set(a,b)
          }
        }
        check(!members.size&&!expect.size,'missing paths');
        const first=M.findIndex(m=>m.m==='DDM.Schur');
        let cursor=first;
        for(let j=0;j<D.h;j++){
          cursor=observed.get(cursor);check(cursor!==undefined,'broken highlighted path')
        }
        check(observed.size===D.h&&M[cursor].m==='WindowDN','spine');
        const cv=document.createElement('canvas');
        cv.width=g.folded?1600:1080;cv.height=g.folded?900:1350;
        const {width:w,height:h}=cv,s=volume.scaleFor(g,w,h,true);
        const control=Array.from(new Set(g.paths.flatMap(e=>[e.p,e.q,e.c1,e.c2])));
        let margin=Infinity;
        // A projected cubic stays inside the hull of its projected controls.
        for(let i=0;i<864;i++){
          const f=i/863,theta=TAU*f-.21;
          const pr=volume.camera(theta,.096+.082*sin(theta+.72));
          for(const pt of control){
            const [x,y]=pr(pt);
            margin=Math.min(margin,w*.314-Math.abs(x*s),h*.5-Math.abs(y*s))
          }
        }
        check(margin>5,'camera crosses text band by '+(-margin));
        const {boxes,layers,pick}=volume.orbit(cv,1,key);
        check(boxes.length===17&&layers===M.length+g.paths.length,'incomplete final frame');
        check(pick.length===M.length+counts[1],'incomplete hit map');
        for(const [i,[x,y,a,b]] of boxes.entries()){
          check(x>=0&&y>=0&&x+a<=w&&y+b<=h,'clipped label');
          check(x+a<=w*.186||x>=w*.814,'text in graph area');
          for(const [u,v,c,d] of boxes.slice(i+1)){
            check(x+a<u||u+c<x||y+b<v||v+d<y,'label collision')
          }
        }
        return {mode:key,modules:g.points.length,connections:counts[0],tips:counts[1],
          testedFrames:864,minimumClearance:Math.floor(margin),captions:boxes.length};
      },mode);
      assert.equal(audit.mode,mode);
      console.log(audit)
    }
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
