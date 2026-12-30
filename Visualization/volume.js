// A shared perspective camera for the two movies and the offline reader.
// Only the drawing coordinates change. Each path retains the exported IDs.
const volume = (() => {
  const cache=new Map();
  const vec=(a,b,t)=>a.map((v,j)=>mix(v,b[j],t));
  const add3=(p,x,y,z)=>[p[0]+x,p[1]+y,p[2]+z];
  const labels=paperLabels.flatMap((row,k)=>row.map(([i,s])=>({i,s,k})));
  const seed=i=>sin(i*33.179+1.423);
  const hues=['#6a2589','#056d91','#a71658','#533178','#157a78','#86276d','#235990','#b41f47'];
  const modes=['dendrite','fibers'];
  function geometry(key){
    if(cache.has(key))return cache.get(key);
    if(!modes.includes(key))throw Error('Invalid scene');
    const folded=key==='fibers';
    const lane=[],points=[],ink=[],paths=[];
    // Balance the folds at each level, following the heaviest available
    // incoming connection when adjacent modules can share the same lane.
    for(let level=0;level<=D.h;level++){
      const load=Array(8).fill(0);
      const row=M.map((m,i)=>i).filter(i=>M[i].d===level).sort((i,j)=>M[j].n-M[i].n);
      for(const i of row){
        const guide=arcs.filter(e=>e.b===i&&!route.has(e.a)).sort((a,b)=>b.w-a.w)[0];
        const pref=guide?lane[guide.a]:(3*i+level)%8;
        const min=Math.min(...load);
        const k=[0,3,5,1,7,4,2,6].map(h=>(h+pref)%8).find(g=>load[g]===min);
        lane[i]=k;
        if(!route.has(i))load[k]++;
      }
    }
    function strand(t,k,spine){
      const a=k*PI/4+1.1*t+1.32*sin(5.9*t+.38), r=Math.pow(Math.max(.001,sin(t*PI)),.68);
      const b=sin(2*PI*t+k*.79);
      const core=[-232+428*t+69*sin(t*TAU+.43),340-697*t+55*sin(10*t-.52),74*sin(8.2*t-.4)];
      if(spine)return core;
      return add3(core,r*(336+49*b)*cos(a)+22*sin(12*t+k),
        r*(89*sin(a*2+.2)+66*cos(8.7*t+.72*k)),
        r*(300+32*b)*sin(a)+21*cos(16*t+1.3*k));
    }
    M.forEach((m,i)=>{
      const [x,y,z]=m.p, central=route.has(i),k=lane[i], d=m.d/D.h;
      const t=central?d:.033+.934*d+.02*seed(i);
      points.push(folded?add3(strand(t,k,central),central?0:14*seed(i+8),central?0:16*seed(i+3),central?0:24*seed(i+1)):
        [x-484,y-500,central?39*sin(d*8.3):.68*z+141*sin(PI*d+.1)*sin(k*PI*.25+4*d)]);
      ink.push(folded?(central?'#41144e':hues[k]):nodeColor[i]);
    });
    function connect(p,c1,c2,q,a,b,member,start,end,color,width,r,spine){
      paths.push({p,c1,c2,q,a,b,member,start,end,color,width,r,spine})
    }
    for(const [i,e] of arcs.entries()){
      const {a,b,spine}=e,p=points[a],q=points[b],k=lane[a];
      let u,v;
      if(folded){
        const ta=M[a].d/D.h,tb=M[b].d/D.h;
        const rad=spine?0:Math.min(102,32+12*(M[b].d-M[a].d));
        const h=k*PI/4+ta*3.1+.5*seed(i);
        u=add3(vec(p,q,.29),rad*cos(h),-rad*(.4+.36*seed(i)),rad*sin(h));
        v=add3(vec(p,q,.71),rad*cos(h+.83),rad*(.35+.44*seed(i+1)),rad*sin(h+.83));
        if(spine||k===lane[b]&&!route.has(a)&&!route.has(b)){
          const sample=t=>strand(t,k,spine);
          const grad=t=>sample(t+.001).map((x,j)=>(x-sample(t-.001)[j])*(tb-ta)/.006);
          u=add3(p,...grad(ta));v=add3(q,...grad(tb).map(x=>-x));
        }
      }else{
        const rise=spine?0:Math.min(142,24+Math.abs(p[1]-q[1])*.16);
        u=[e.c1[0]-484,e.c1[1]-500,mix(p[2],q[2],.29)+rise*seed(i)];
        v=[e.c2[0]-484,e.c2[1]-500,mix(p[2],q[2],.72)+rise*seed(i+1)];
      }
      connect(p,u,v,q,a,b,-1,e.start,e.end,spine?'#381544':blend(ink[a],ink[b],.57),
        spine?4.9:.65+.28*Math.log2(e.w+1),0,!!spine)
    }
    for(const [j,l] of tips.entries()){
      const p=points[l.m],m=M[l.m],k=lane[l.m];
      let u,v,q;
      if(folded){
        const a=k*PI/4+2.5*m.d/D.h+1.31*sin(m.d*.47)+.56*seed(l.m);
        const r=42+40*(.5+.5*seed(j))+Math.sqrt(m.n)*3.1;
        const b=a+1.35*seed(j*.935),f=(.92*seed(2*j+1)-.34);
        u=add3(p,r*.32*cos(a),-r*.4,r*.32*sin(a));
        v=add3(p,r*.75*cos(b),r*.46*f-r*.32,r*.75*sin(b));
        q=add3(p,r*cos(b),r*f,r*sin(b));
      }else{
        const dz=(l.point[2]-m.p[2])+35*seed(l.m);
        u=[l.c1[0]-484,l.c1[1]-500,p[2]+.21*dz];v=[l.c2[0]-484,l.c2[1]-500,p[2]+.59*dz];
        q=[l.point[0]-484,l.point[1]-500,p[2]+dz];
      }
      connect(p,u,v,q,l.m,-1,l.i,l.start,l.start+.48,ink[l.m],l.dense?.5:.81,l.r,false);
    }
    // Perspective bounds over a full revolution, including the cubic controls.
    const controls=Array.from(new Set(paths.flatMap(l=>[l.p,l.c1,l.c2,l.q])));
    for(const p of controls){
      if(folded){
        const r=Math.hypot(p[0],p[2]);
        const stretch=Math.min(1.19,525/Math.max(1,r));
        p[0]*=stretch;p[2]*=stretch;
        p[1]*=.95;
      }else{
        const r=Math.hypot(p[0],p[2]);
        const stretch=.895-.202*(r/355)**2;
        p[0]*=stretch;p[2]*=stretch*.90;
      }
    }
    const radius=Math.max(...controls.map(p=>Math.hypot(p[0],p[2])));
    const height=Math.max(...controls.map(p=>Math.abs(p[1])));
    const model={points,paths,ink,radius,height,folded};
    cache.set(key,model);return model
  }
  function camera(theta,tilt){
    const a=cos(theta),b=sin(theta),c=cos(tilt),d=sin(tilt);
    return ([x,y,z])=>{
      const Z=z*a-x*b,depth=Z*c+y*d,p=2400/(2400-depth);
      return [(x*a+z*b)*p,(y*c-Z*d)*p,depth,p]
    }
  }
  function scaleFor(g,w,h,caption){
    const r=g.radius,b=g.height;
    // The tilted folds need clearance for the outer shear and assembly branches.
    const safeX=(r+4)*(g.folded?1.15:1.025),safeY=(b+6)*(g.folded?1.28:1.06);
    return Math.min(w*(caption?.61:.94)/(2*safeX), h*.94/(2*safeY));
  }
  function legends(c,model,projected,phase,w,h,scale,cx,cy,fs){
    const {ink}=model,box=[];
    const gap=fs*1.84;
    const len=w*.195;
    const base=w*.014;
    for(let k=0;k<2;k++){
      const nodes=labels.filter(l=>l.k===k).map(l=>{
        let [x,y]=projected[l.i];
        return {...l,x:cx+scale*x,y:cy+scale*y}
      });
      // Reserve a permanent line for every label. Its leader follows the orbit.
      const step=Math.min(h*.84/(nodes.length-1),Math.max(gap,h*.099));
      const left=k===0;
      nodes.forEach(({x,y,i,s},j)=>{
        const yy=h*.5+step*(j-(nodes.length-1)*.5),xx=left?len:w-len;
        const op=ease((phase-M[i].t)/.27);
        if(!op)return;
        c.font=fs+'px Times New Roman';
        const size=Math.min(fs,fs*(len-base-9)/c.measureText(s).width);
        const tx=left?base:w-base;
        line(c,xx,yy,x,y,.049*fs,ink[i],.50*op);
        dot(c,[xx,yy],.092*fs,ink[i],op);
        dot(c,[x,y],.14*fs,ink[i],op);
        label(c,s,tx,yy+.34*size,size,ink[i],left?'left':'right','Times New Roman',400,op);
        const a=c.measureText(s).width;
        box.push([left?tx:tx-a,yy-size*.58,a,size*1.2])
      })
    }
    c.globalAlpha=1;return box
  }
  function draw(c,key,phase,angle,tilt,cx,cy,scale,options={}){
    const g=geometry(key),pr=camera(angle,tilt);
    const pts=g.points.map(pr),layers=[],pick=[],sel=options.sel??-1,chosen=options.id??-1;
    for(const l of g.paths){
      if(phase<=l.start)continue;
      const t=ease((phase-l.start)/(l.end-l.start));
      const p=pts[l.a],q=l.b===-1?pr(l.q):pts[l.b],u=pr(l.c1),v=pr(l.c2);
      const z=(p[2]+(u[2]+v[2]+q[2]-p[2]*3)*t/4);
      layers.push({l,p,q,u,v,z,t});
    }
    for(let i=0;i<M.length;i++)if(phase>=M[i].t)layers.push({i,p:pts[i],z:pts[i][2]+3});
    layers.sort((a,b)=>a.z-b.z);
    c.save();c.translate(cx,cy);c.scale(scale,scale);c.lineCap='round';
    const viewport=(p,j,m,r)=>pick.push([cx+p[0]*scale,cy+p[1]*scale,j,m,r]);
    for(const {i,p,q,u,v,z,t,l} of layers){
      const near=sat(.52+.53*z/g.radius);
      if(l){
        const hit=l.a===sel||l.b===sel&&sel>=0, focus=chosen>=0&&l.member===chosen;
        const alpha=(sel<0||hit?1:.66)*(.37+.63*near);
        const point=cubic(c,p.slice(0,2),u.slice(0,2),v.slice(0,2),q.slice(0,2),t);
        const width=l.width*(.93+.43*near);
        if(l.spine)stroke(c,'#68266f',width*1.46,.29*alpha);
        stroke(c,focus?'#241530':l.color,width*(focus?3:hit?1.2:1),
          focus?1:hit?.86:l.spine?.98:alpha*(l.b===-1?(M[l.a].n>1000?.27:1):.63));
        if(l.r){
          dot(c,point,l.r*(.86+.32*near)*(focus?1.7:1),l.color,alpha);
          if(t===1)viewport(point,l.member,l.a,Math.max(4,3*scale));
          if(focus){c.beginPath();c.arc(...point,7,0,TAU);stroke(c,'#421245',1.5,1)}
        }
      }else{
        const pt=p.slice(0,2),r=badges[i].w*(.66+.24*near),a=sel<0||sel===i?1:.78;
        dot(c,pt,r+.92,'#fff',a);dot(c,pt,r,g.ink[i],a);
        if(sel===i||M[i].d===D.h&&route.has(i)||M[i].m==='DDM.Schur'){
          c.beginPath();c.arc(...pt,r+(sel===i?4:2),0,TAU);stroke(c,g.ink[i],1.33,1)
        }
        viewport(pt,-1,i,Math.max(7,6*scale));
      }
    }
    c.restore();
    const boxes=options.labels?legends(c,g,pts,phase,options.w,options.h,scale,cx,cy,options.fs):[];
    return {pick,boxes,layers:layers.length}
  }
  function orbit(cv,f,key,all=false){
    const c=cv.getContext('2d'),w=cv.width,h=cv.height,g=geometry(key);
    const t=TAU*f-.21,tilt=.096+.082*sin(t+.72);
    const phase=all?MAX:mix(-.04,MAX,sat((36*f-.26)/29.74));
    const scale=scaleFor(g,w,h,true);
    bg(c,w,h);
    return draw(c,key,phase,t,tilt,w/2,h/2,scale,
      {labels:true,w,h,fs:w*(w>=h?.0178:.0193)})
  }
  return {geometry,camera,draw,orbit,scaleFor,modes,labels}
})();
