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
        cv.width=g.folded?2560:1440;cv.height=g.folded?1440:1800;
        const {width:w,height:h}=cv,s=volume.scaleFor(g,w,h,true);
        const control=Array.from(new Set(g.paths.flatMap(e=>[e.p,e.q,e.c1,e.c2])));
        let margin=Infinity;
        // A projected cubic stays inside the hull of its projected controls.
        for(let i=0;i<2160;i++){
          const f=i/2159,theta=TAU*f-.21;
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
          testedFrames:2160,minimumClearance:Math.floor(margin),captions:boxes.length};
      },mode);
      assert.equal(audit.mode,mode);
      console.log(audit)
    }
    // Both views must fit at every viewing angle, including the seam of each loop.
    const pairs=await page.evaluate(()=>{
      const stats=[];
      for (const [n,w] of [[200,960],[250,1120],[1080,2560]]){
        const h=w/2, c=document.createElement('canvas');c.width=w;c.height=h;
        let gap=w,minMargin=w;
        const search=volume.modes.map((key,i)=>{
          const g=volume.geometry(key),cx=(i?.668:.188)*w,s=volume.scaleFor(g,(i?.54:.37)*w,h,false);
          const points=Array.from(new Set(g.paths.flatMap(l=>[l.p,l.q,l.c1,l.c2])));
          return {s,cx,points,key,g}
        });
        for(let j=0;j<n;j++){
          const t=j/n,angle=TAU*t-.21,tilt=.096+.082*sin(angle+.72),project=volume.camera(angle,tilt);
          let right=0;
          for(const [i,{s,cx,points,key,g}] of search.entries()){
            let lo=w,hi=0;
            for(const pt of points){
              const [u,v]=project(pt),x=cx+u*s,y=h/2+v*s;
              lo=Math.min(lo,x);hi=Math.max(hi,x);
              minMargin=Math.min(minMargin,x,w-x,y,h-y)
            }
            if(i===0)right=hi;else gap=Math.min(gap,lo-right);
            if(j%23===0){
              const info=volume.draw(c.getContext('2d'),key,MAX,angle,tilt,cx,h/2,s);
              if(info.pick.length!==M.length+g.paths.length-D.links.length || info.layers!==M.length+g.paths.length)throw Error('incomplete graph')
            }
          }
        }
        if(gap<=4||minMargin<=3)throw Error('tight framing');
        stats.push({n,w,h,gap,minMargin});
      }
      return stats
    });
    console.log(pairs)
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
