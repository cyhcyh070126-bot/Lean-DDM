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
    await page.addScriptTag({path:path.resolve('pair.js')});
    // Read the exact layout used by the renderer. Check the projected control
    // hulls and all 18 anchors on every frame, including both sides of the seam.
    const pairs=await page.evaluate(()=>{
      const stats=[];
      for(const [n,w,h] of [[200,960,480],[250,1120,560],[250,800,1120],[1080,2560,1280]]){
        const cv=document.createElement('canvas');cv.width=w;cv.height=h;
        const views=pairView.layout(w,h).map(v=>({...v,
          points:Array.from(new Set(v.g.paths.flatMap(l=>[l.p,l.q,l.c1,l.c2])))
        }));
        let gap=w,margin=w,clearance=w;
        const check=(ok,msg)=>{if(!ok)throw Error(w+' px: '+msg)};
        for(let j=0;j<n;j++){
          const paint=j%41===0||j===n-1;
          const {notes,views:rendered}=pairView.frame(cv,j/n,paint);
          check(notes.length===18&&new Set(notes.map(e=>e.module)).size===18,'module labels');
          const angle=TAU*j/n-.21,project=volume.camera(angle,.096+.082*sin(angle+.72));
          let firstEnd;
          for(const [i,{points,s,cx,cy,g,key,start,left,size}] of views.entries()){
            let lo=Infinity,hi=-Infinity;
            for(const pt of points){
              const [u,v]=project(pt),x=cx+u*s,y=cy+v*s,z=w>h?x:y;
              lo=Math.min(lo,z);hi=Math.max(hi,z);
              margin=Math.min(margin,x,w-x,y,h-y);
              clearance=Math.min(clearance,left?x-start:start-x)
            }
            if(!i)firstEnd=hi;else gap=Math.min(gap,lo-firstEnd);
            if(paint){
              check(rendered[i].layers===M.length+g.paths.length,'graph layers');
              check(rendered[i].pick.length===M.length+g.paths.length-D.links.length,'graph coverage')
            }
            for(const note of notes.filter(r=>r.key===key)){
              const [x,y,a,b]=note.box;
              check(x>0&&y>0&&x+a<w&&y+b<h,'cropped '+note.text);
              check((left?start-x-a:x-start)>size*.32,'leader touches '+note.text);
              check(M[note.i].m===note.module,'module mismatch');
              const [u,v]=project(g.points[note.i]);
              check(Math.hypot(cx+s*u-note.x1,cy+s*v-note.y1)<.01,'detached endpoint');
              if(paint){
                const p=rendered[i].pick.find(e=>e[2]===-1&&e[3]===note.i);
                check(p&&Math.hypot(p[0]-note.x1,p[1]-note.y1)<.01,'rendered vertex')
              }
              for(const other of notes){
                if(other===note)continue;
                const [r,t,c,d]=other.box;
                check(x+a<r||r+c<x||y+b<t||t+d<y,'label collision')
              }
            }
          }
        }
        check(gap>4&&margin>4&&clearance>0,'insufficient graph separation '+[gap,margin,clearance]);
        stats.push({n,w,h,labels:18,gap,margin,clearance})
      }
      return stats
    });
    console.log(pairs)
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
