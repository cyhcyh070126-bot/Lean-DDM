// The same geometry is used by the offline reader and the film renderer.
const M=D.nodes,L=D.leaves,A=D.links,S=D.stops,MAX=D.h+1.07;
const PI=Math.PI,TAU=PI*2, sin=Math.sin,cos=Math.cos;
const sat=x=>Math.min(1,Math.max(0,x)), ease=x=>sat(x)**2*(3-2*sat(x));
const mix=(a,b,t)=>a+(b-a)*t;
const colors=['#26eee4','#26bdff','#508bff','#8484ff','#ba7afe','#eb78dc','#ff827c','#ffb75c','#ffdb74','#8ae8bb'];
function blend(a,b,f){return '#'+[1,3,5].map(i=>Math.round(mix(parseInt(a.slice(i,i+2),16),parseInt(b.slice(i,i+2),16),f)).toString(16).padStart(2,'0')).join('')}
function hue(x){
  const k=sat(x)*8.999;
  return blend(colors[k|0],colors[(k|0)+1],k%1)
}
const nodeColor=M.map(({p:[x,y,z],d,s})=>hue(.02+(1-y/990)*.89+(x-500)*.00046+z*.00021));
const stopColors=S.map(s=>nodeColor[s.mod]);
const tips=L.map(([m,i,dx,dy,dz,cx,cy,start],j)=>{
  const [x,y,z]=M[m].p;
  const point=[x+dx,y+dy,z+dz], c1=[x+cx,y+cy,z+dz*.1];
  const c2=[x+dx*.59+cx*.92,y+dy*.3+cy*.98,z+dz*.58];
  const ink=blend(nodeColor[m],hue((1-y/1000)*.92+(x-500)*.00095+.085*sin(7*j)),.48);
  return {m,i,point,c1,c2,start,ink,tip:blend(ink,'#ffffff',.33),r:1.08+.94*(.5+.5*sin(j*734.71))}
});
const route=new Set(A.filter(t=>t[3]).flatMap(t=>t.slice(0,2)));
const arcs=A.map(([a,b,w,spine],j)=>{
  const p=M[a].p,q=M[b].p;
  const [x,y,z]=p, [u,v,h]=q;
  let dx=u-x,dy=v-y, d=Math.hypot(dx,dy);
  let off=(12+.11*d)*sin(j*8.53);
  let c1=[x+off+.05*dx,y+.56*dy-.06*d,z+.1*(h-z)],c2=[u+.57*off-.24*dx,v-.08*dy-.13*d,z+.62*(h-z)];
  if(spine){
    c1=[x+.31*dx,y+.34*dy,z+.34*(h-z)];
    c2=[u-.33*dx,y+.67*dy,h-.33*(h-z)]
  }
  return {a,b,w,spine,p,q,c1,c2,color:blend(nodeColor[a],nodeColor[b],.64),
    start:M[b].t-.38,end:M[b].t}
}).sort((a,b)=>a.spine-b.spine||a.w-b.w);
const badges=M.map((m,i)=>({m,i,c:nodeColor[i],w:2.65+Math.pow(m.n,.35)*.68+(route.has(i)?1.2:0)}));
const makeProjection=(angle=0,tilt=0)=>{const co=cos(angle),si=sin(angle),ct=cos(tilt),st=sin(tilt);
  return ([x,y,z])=>[500+co*(x-500)+si*z,500+ct*(y-500)+st*(si*(x-500)-co*z)]};
function dot(c,p,r,col,opacity=1){
  c.globalAlpha=sat(opacity);c.fillStyle=col;c.beginPath();c.arc(p[0],p[1],r,0,TAU);c.fill()
}
function halo(c,p,r,col,a){
  let g=c.createRadialGradient(...p,0,...p,r);g.addColorStop(0,col);
  g.addColorStop(.25,col+'75');g.addColorStop(1,col+'00');
  c.globalAlpha=a;c.fillStyle=g;c.fillRect(p[0]-r,p[1]-r,2*r,2*r)
}
function line(c,x,y,X,Y,w,col,a=1){
  c.strokeStyle=col;c.lineWidth=w;c.globalAlpha=sat(a);c.beginPath();c.moveTo(x,y);c.lineTo(X,Y);c.stroke()
}
function cubic(c,p,a,b,q,t=1){
  c.beginPath();c.moveTo(...p);
  if(t>=1){c.bezierCurveTo(...a,...b,...q);return q}
  const s=1-t;
  const f=[0,1].map(i=>s*p[i]+t*a[i]);
  const g=[0,1].map(i=>s*s*p[i]+2*t*s*a[i]+t*t*b[i]);
  const h=[0,1].map(i=>s**3*p[i]+3*s*s*t*a[i]+3*s*t*t*b[i]+t**3*q[i]);
  c.bezierCurveTo(...f,...g,...h);return h
}
function stroke(c,color,w,a){
  if(a<=0)return;
  c.strokeStyle=color;c.lineWidth=w;c.globalAlpha=sat(a);c.stroke()
}
function paint(c,project,phase,focus=-1,member=-1,ghost=.052,dim=0,loc=null,lum=1){
  const pts=M.map(m=>project(m.p));
  const near=new Set([focus]);
  const hits=[];
  for(const l of arcs)if(l.a===focus||l.b===focus){near.add(l.a);near.add(l.b)}
  const inRange=(x,y,r)=>!loc||Math.abs(x-loc[0])<loc[2]+r&&Math.abs(y-loc[1])<loc[2]+r;
  c.save();c.lineCap='round';
  for(const a of arcs){
    const f=sat((phase-a.start)/(a.end-a.start)), on=a.a===focus||a.b===focus;
    if(!f&&!ghost)continue;
    const p=pts[a.a],q=pts[a.b],aa=project(a.c1),bb=project(a.c2);
    if(loc&&[p,q,aa,bb].every(pt=>pt[0]<loc[0]-loc[2]))continue;
    if(loc&&[p,q,aa,bb].every(pt=>pt[0]>loc[0]+loc[2]))continue;
    let end=cubic(c,p,aa,bb,q,f||1);
    let alpha=(f?lum:ghost)*(on?1:1-dim);
    if(a.spine){
      stroke(c,a.color,16,.083*alpha);
      stroke(c,a.color,8,.33*alpha);
      stroke(c,a.color,4,.89*alpha);
      stroke(c,'#e6f7ff',1.28,alpha)
    }else{
      const k=Math.log2(a.w+1);
      stroke(c,on?'#ecfbff':a.color,on?1.7:.52+.155*k,(on?.94:.23+.055*k)*alpha)
    }
    if(f>0&&f<1)dot(c,end,1.95,'#dcffff',alpha*.88)
  }
  for(const l of tips){
    let u=sat((phase-l.start)/.48);
    if(!u&&!ghost)continue;
    const a=pts[l.m];
    if(!inRange(...a,178))continue;
    let on=l.m===focus,hi=l.i===member;
    let alpha=(u?lum:ghost)*(near.has(l.m)?1:1-dim);
    let p=cubic(c,a,project(l.c1),project(l.c2),project(l.point),u||1);
    stroke(c,hi?'#ffffff':l.ink,hi?2.6:on?1.15:.78,(hi?1:on?.93:.72)*alpha);
    if(u>0&&u<1)dot(c,p,2.1,'#fcfdff',alpha*.96);
    else dot(c,p,hi?3.7:on?l.r*1.3:l.r,hi?'#ffffff':l.tip,alpha*.94);
    if(hi&&u===1){
      halo(c,p,15,l.ink,.72);dot(c,p,3.4,'#fff',1);
      c.beginPath();c.arc(...p,6,0,TAU);stroke(c,'#f9ffff',.72,1)
    }
    if(u===1&&on)hits.push([p,l.i])
  }
  for(const {m,i,c:ink,w} of badges){
    const p=pts[i],on=focus===i;
    if(!inRange(...p,32))continue;
    let a=(phase>=m.t?lum:ghost)*(near.has(i)?1:1-dim);
    let pulse=phase<m.t?0:1-sat((phase-m.t)/.65);
    if(a>.1)halo(c,p,w*(on?9:6),ink,(.44+pulse*.45)*a);
    dot(c,p,w+1.1,'#050919',a);
    dot(c,p,w,ink,a);dot(c,p,w*.51,'#fff',a);
    if(on||pulse>0){
      c.beginPath();c.arc(...p,w+(on?5:1+(1-pulse)*15),0,TAU);
      stroke(c,on?'#f6fdff':ink,on?1.3:.95,(on?1:pulse)*a)
    }
  }
  c.restore();return {pts,hits}
}
function bg(c,w,h){
  c.save();c.globalAlpha=1;c.fillStyle='#030710';c.fillRect(0,0,w,h);
  const g=c.createRadialGradient(w*.35,h*.45,0,w*.35,h*.45,w*.59);
  g.addColorStop(0,'#0a1727');g.addColorStop(1,'#030710');
  c.fillStyle=g;c.fillRect(0,0,w,h);c.restore()
}
function label(c,s,x,y,size,col='#e9f3ff',align='left',family='Arial',weight=400,a=1){
  c.globalAlpha=sat(a);c.font=weight+' '+size+'px '+family;c.textAlign=align;c.textBaseline='alphabetic';
  c.fillStyle=col;c.fillText(s,x,y)
}
function corners(c,x,y,w,h,len,k,col,alpha){
  for(const i of [0,1])for(const j of [0,1]){
    let a=x+w*i,b=y+h*j;
    line(c,a,b,a+len*(1-2*i),b,k,col,alpha);line(c,a,b,a,b+len*(1-2*j),k,col,alpha)
  }
}
function view(c,p,x,y,scale,scene){
  c.save();c.translate(x,y);c.scale(scale,scale);c.translate(-p[0],-p[1]);
  let out=scene();c.restore();return out
}
function render(cv,f,mode='cinema'){
  const c=cv.getContext('2d'), portrait=mode==='portrait',W=portrait?1120:1600,H=portrait?1440:900;
  c.save();c.scale(cv.width/W,cv.height/H);bg(c,W,H);
  let project=makeProjection(), p0=[500,500];
  const pull=ease((f-.016)/.038)*(1-ease((f-.944)/.036));
  const duration=sat((f-.047)/.90)*S.length;
  let scene=Math.min(S.length-1,Math.floor(duration)),t=duration-scene;
  const curr=S[scene],prev=S[Math.max(0,scene-1)], ink=stopColors[scene];
  let timeline=m=>M[m.mod].t+.89;
  let phase=mix(scene?timeline(prev):-.3,timeline(curr),ease(t/.50));
  if(f<.033)phase=MAX;
  if(f>.95)phase=MAX;
  const center=m=>{
    let [x,y]=project(M[m.mod].p), tip=project(tips.find(l=>l.i===m.id).point);
    return [Math.min(848,Math.max(137,mix(x,tip[0],.29))),Math.min(898,Math.max(107,mix(y,tip[1],.29)))]
  };
  let point=center(curr),prior=center(prev);
  let cam=prior.map((v,j)=>mix(v,point[j],ease(t/.31)));
  let energy=ease((t-.136)/.15)*(1-ease((t-.929)/.071))*pull;
  let attention=energy>.2&&phase>=M[curr.mod].t?curr.mod:-1;
  let item=energy>.2?curr.id:-1;
  if(portrait){
    const progress=ease(sat((f-.02)/.87));
    phase=MAX*progress;
    c.save();c.translate(560,696);c.scale(.805,1.30);c.translate(-500,-500);
    const p=paint(c,project,phase,-1,-1,.042);c.restore();
    const names=[['DDM.Schur','Schur complement'],['DDM.Schwarz','Schwarz exchange'],['DDM.SharpDN','Optimal relaxation'],['DDM.XZ','Subspace correction'],['TraceRecovery','Field recovery'],['FieldStop','Learned reactions'],['FieldsDN','Energy control'],['WindowDN','History search'],['DDM.Interface','Force balance'],['DDM.Projection','Projections'],['DDM.Thin','Thin overlap'],['MortarWork','Mortar transfer'],['Substructures','Substructuring'],['NoisyTrace','Noisy traces']];
    for(let side of [-1,1]){
      const rows=names.map(([m,s])=>[M.findIndex(n=>n.m===m),s]).filter(([i])=>Math.sign(p.pts[i][0]-500)===side).sort(([a],[b])=>p.pts[a][1]-p.pts[b][1]);
      let last=-50;
      rows.forEach(([i,s],n)=>{
        const [a,b]=p.pts[i],x=560+(a-500)*.805,y=696+(b-500)*1.30;
        const Y=Math.max(last+80,Math.min(1280-80*(rows.length-1-n),y));
        last=Y;const u=ease((phase-M[i].t)/.34);
        if(!u)return;
        let dx=side<0?26:1094;
        const col=nodeColor[i];
        const bend=side<0?196:924;
        line(c,dx,Y+11,bend,Y+11,1.05,col,.59*u);
        line(c,bend,Y+11,x,y,1.1,col,.56*u);
        dot(c,[x,y],3,col,u);
        label(c,s,dx,Y,19,'#e5eef8',side<0?'left':'right','Arial',400,u)
      })
    }
    label(c,'LEAN–DDM',26,1392,23,'#bed4e5','left','Arial',600);
    label(c,M.length+' modules    /    '+L.length.toLocaleString('en-US')+' theorems',1094,1392,22,'#b2c5d8','right');
  }else{
    const cx=430,cy=449,scale=.89;
    view(c,p0,cx,cy,scale,()=>paint(c,project,phase,attention,item,.045,0,null,f<.033?1-.95*ease((f-.015)/.018):1));
    
    const x=cx+(cam[0]-500)*scale,y=cy+(cam[1]-500)*scale;
    const z=mix(2.96,3.77,ease((t-.24)/.76));
    const boxW=606,boxH=420,X=893,Y=79;
    const w=boxW/z*scale,h=boxH/z*scale;
    if(pull>0 && f>=.033){
      corners(c,x-w/2,y-h/2,w,h,12,1.6,'#d4e9ff',.76*pull);
      corners(c,X,Y,boxW,boxH,23,2.2,ink,.79*pull);
      c.save();c.beginPath();c.rect(X+3,Y+3,boxW-6,boxH-6);c.clip();
      view(c,cam,X+boxW/2,Y+boxH/2,z,()=>paint(c,project,phase,attention,item,.052,.42,[...cam,boxW/z*.55]));
      c.restore();
      c.globalAlpha=1-pull*ease((f-.033)/.02);c.fillStyle='#040914';c.fillRect(X+2,Y+2,boxW-4,boxH-4)
    }
    if(energy>0){
      const x0=X,uu=energy,dy=(1-uu)*9;
      label(c,'0'+(scene+1)+'    /    0'+S.length+'      '+D.decl[curr.id][0],x0,559+dy,21,ink,'left','Consolas, monospace',400,uu);
      label(c,curr.label,x0,626+dy,52,'#f4f7ff','left','Georgia, serif',400,uu);
      label(c,curr.eq,x0,693+dy,38,'#eef4fa','left','Cambria Math, Georgia, serif',400,uu);
      let a='',h0=749;
      c.font='26px Arial';
      for(const word of curr.read.split(' ')){
        const s=a?a+' '+word:word;
        if(c.measureText(s).width>634){label(c,a,x0,h0+dy,26,'#bccde1','left','Arial',400,uu);a=word;h0+=34}
        else a=s
      }
      label(c,a,x0,h0+dy,26,'#bccde1','left','Arial',400,uu)
    }
    if(pull<1){
      const u=1-pull, x=X;
      label(c,'LEAN–DDM     /     PROOF ATLAS',x,254,24,'#66e3de','left','Arial',600,u);
      label(c,'Schwarz methods',x,354,76,'#f7faff','left','Georgia, serif',400,u);
      label(c,'in Lean 4',x,438,76,'#f7faff','left','Georgia, serif',400,u);
      const ct=M.length+' modules     ·     '+L.length.toLocaleString('en-US')+' theorems';
      label(c,ct,x,525,32,'#d0dff4','left','Arial',400,u);
      label(c,A.length+' cross-module links',x,576,30,'#a8bcd4','left','Arial',400,u)
    }
    S.forEach((q,i)=>line(c,X+i*77,843,X+i*77+64,843,3.3,stopColors[i],pull*(i<scene?.92:.25)));
    line(c,X+scene*77,843,X+scene*77+64*t,843,3.3,ink,pull)
  }
  c.restore()
}
