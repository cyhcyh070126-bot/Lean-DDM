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
// White-paper edition. Keep membership and dependency IDs shared across exports.
const paper=!location.search.includes('render&dark');
function bow(t){return 500+62*sin((t-.12)*6.84)-14*sin(11*t+.7)-28}
function spread(t){return .70*Math.pow(sat(Math.sin(PI*(.016+.978*t))),.38)}
if(paper){
  const spine=M.map((m,i)=>i).filter(i=>A.some(a=>a[3]&&(a[0]===i||a[1]===i)));
  const xs=M.map(m=>m.p[0]);
  M.forEach((m,i)=>{
    const t=m.d/D.h,axis=spine.find(k=>M[k].d===m.d),on=i===axis;
    m.p[0]=bow(t)+spread(t)*(xs[i]-xs[axis])+(on?0:13*sin(7*i)+15*sin(i*2.3));
    m.p[1]=on?956-912*t:Math.max(84,Math.min(926,500+(m.p[1]-500)*1.012+11*Math.sin(7.5*i)));
    m.p[2]*=.74
  });
  // Place selected modules nearer their captions in the initial view.
  // Only horizontal coordinates change. All edges retain their endpoints.
  const guide=new Map(Object.entries({
    MomentumPlan:609, GameEnergy:648, NeuralTrace:680, 'DDM.Dirichlet':696,
    'DDM.Robin':390, HybridSolve:370, 'DDM.Maximum':386, 'DDM.Projection':425,
    ReactionData:328, 'DDM.Alternating':700, 'DDM.Stable':355
  }));
  for(const n of M)if(guide.has(n.m))n.p[0]=guide.get(n.m);
  L.forEach((l,i)=>{
    const [x,y]=M[l[0]].p;
    let angle=Math.atan2(l[3],l[2])+.34*sin(l[0]*3.52);
    let r=Math.hypot(l[2],l[3])*(.91+.14*sin(i*.733));
    // Taper the outer fans instead of cutting off their tips at one x.
    const dx=r*cos(angle),room=dx>0?790-x:x-203;
    l[2]=room>0?room*Math.tanh(dx/room):0;
    l[3]=r*sin(angle);
    if(y+l[3]<41)l[3]=(42-y)*(.5+.43*sin(i*.26));
    if(y+l[3]>982)l[3]=(983-y)*(.57+.4*sin(i*.29));
    l[4]*=.75;l[5]*=.76;l[6]*=.74
  })
}
// Reserve space for the two long chapters. Their stems still start at the
// declaring module. Consecutive statements in source order share a bow.
const chapters={
  'Ref.ForceLoop':{x:351,y:238,w:143,h:190,s:-1,ink:'#795096'},
  'Ref.DualPrimal':{x:638,y:773,w:142,h:188,s:1,ink:'#ab355e'}
};
const uses=new Uint16Array(D.decl.length);
for(const [src,,mode] of D.deps)if(mode&2)uses[src]++;
const cursor=new Uint32Array(M.length);
for(const n of M){
  const a=chapters[n.m];
  if(a&&paper){n.p[0]=a.x;n.p[1]=a.y}
}
function bundle(l) {
  const m=l[0],n=M[m],b=chapters[n.m],j=cursor[m]++;
  const rows=22,k=Math.floor(j/rows),p=j%rows;
  const u=Math.sqrt((k+.25)/Math.ceil(n.n/rows)),v=k*2.399963+b.s*1.2;
  const a=Math.sqrt((p+.5)/rows),c=(p*2.399963+.9*k);
  const dx=(.816*u*cos(v)+.166*a*cos(c))*(1-.14*u*sin(v));
  const dy=.828*u*sin(v)+.142*a*sin(c);
  const x=b.w*(dx+.129*sin(3.9*dy)*b.s),y=b.h*dy;
  const z=108*sin(k*1.672)+22*cos(1.19*j);
  return [m,l[1],x,y,z,.3*x+.205*y*b.s,.37*y-.22*x*b.s,l[7]];
}
function printInk(m,i){
  if(chapters[m.m])return chapters[m.m].ink;
  const [x,y]=m.p, t=m.d/D.h, side=x-bow(t), noise=Math.sin(121*i)*.5+.5;
  const axis=Math.abs(side)<4;
  if(axis)return blend('#321440','#69307a',.21+.33*noise);
  if(side>39&&y>288&&y<777&&!(y>459&&noise<.22))return blend('#930e45','#be2057',noise);
  if(y<282||Math.abs(side)<90&&y<510||side<0&&y<388)return blend('#55216d','#8334a0',noise);
  if(side<25&&noise<.06)return '#a41b53';
  return blend('#074962','#056c8e',noise)
}
const nodeColor=paper?M.map(printInk):M.map(({p:[x,y,z],d,s})=>hue(.02+(1-y/990)*.89+(x-500)*.00046+z*.00021));
const stopColors=S.map(s=>nodeColor[s.mod]);
const tips=L.map((row,j)=>{
  const thick=chapters[M[row[0]].m];
  const [m,i,dx,dy,dz,cx,cy,start]=paper&&thick?bundle(row):row;
  const [x,y,z]=M[m].p;
  const point=[x+dx,y+dy,z+dz], c1=[x+cx,y+cy,z+dz*.1];
  const c2=[x+dx*.59+cx*.92,y+dy*.3+cy*.98,z+dz*.58];
  const ink=paper?blend(nodeColor[m],'#170d26',.04):blend(nodeColor[m],hue((1-y/1000)*.92+(x-500)*.00095+.085*sin(7*j)),.48);
  const dense=!!thick;
  return {m,i,point,c1,c2,start,ink,dense,tip:paper?ink:blend(ink,'#ffffff',.33),r:dense?.65+Math.min(1.45,.34*Math.sqrt(uses[i])):paper?.89+1.44*(.5+.5*sin(j*734.71)):1.08+.94*(.5+.5*sin(j*734.71))}
});
const route=new Set(A.filter(t=>t[3]).flatMap(t=>t.slice(0,2)));
const arcs=A.map(([a,b,w,spine],j)=>{
  const p=M[a].p,q=M[b].p;
  const [x,y,z]=p, [u,v,h]=q;
  let dx=u-x,dy=v-y, d=Math.hypot(dx,dy);
  let off=(12+(paper?.145:.11)*d)*sin(j*8.53);
  let c1=[x+off+.05*dx,y+.56*dy-.06*d,z+.1*(h-z)],c2=[u+.57*off-.24*dx,v-.08*dy-.13*d,z+.62*(h-z)];
  if(spine){
    c1=[x+.31*dx,y+.34*dy,z+.34*(h-z)];
    c2=[u-.33*dx,y+.67*dy,h-.33*(h-z)];
    if(paper){c1[0]=x+(bow((M[a].d+.005)/D.h)-bow(M[a].d/D.h))*67;c2[0]=u-(bow(M[b].d/D.h)-bow((M[b].d-.005)/D.h))*67}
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
    if(paper){
      if(a.spine){
        stroke(c,'#542062',6.4,.42*alpha);
        stroke(c,'#37113f',3.8,.92*alpha);
      }else{
        const k=Math.log2(a.w+1);
        stroke(c,on?'#40134b':a.color,on?1.38:.52+.155*k,(on?.87:.155+.054*k)*alpha)
      }
      if(f>0&&f<1)dot(c,end,1.58,a.color,alpha);
      continue
    }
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
    if(paper){
      stroke(c,hi?'#25112e':l.ink,hi?2.05:on?1.08:l.dense?.48:.72,(hi?1:on?.95:l.dense?.18:.50)*alpha);
      dot(c,p,hi?3.2:on?l.r*1.12:l.r,hi?'#300739':l.tip,alpha*(l.dense?.82:.95));
      if(hi&&u===1){
        c.beginPath();c.arc(...p,5.6,0,TAU);stroke(c,'#571c6d',.86,1)
      }
      if(u===1&&on)hits.push([p,l.i]);
      continue
    }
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
    if(paper){
      const end=m.m==='DDM.Schur'||m.m==='WindowDN', r=end?5.15:w*.62;
      dot(c,p,r+.6,'#ffffff',a);dot(c,p,r,ink,a);
      if(on||end||pulse>0){
        c.beginPath();c.arc(...p,r+(on?3.5:end?2.1:1+(1-pulse)*11),0,TAU);
        stroke(c,ink,on?1.3:.85,(on||end?1:pulse)*a)
      }
      continue
    }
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
  if(paper){c.save();c.globalAlpha=1;c.fillStyle='#fff';c.fillRect(0,0,w,h);c.restore();return}
  c.save();c.globalAlpha=1;c.fillStyle='#030710';c.fillRect(0,0,w,h);
  const g=c.createRadialGradient(w*.35,h*.45,0,w*.35,h*.45,w*.59);
  g.addColorStop(0,'#0a1727');g.addColorStop(1,'#030710');
  c.fillStyle=g;c.fillRect(0,0,w,h);c.restore()
}
function label(c,s,x,y,size,col='#e9f3ff',align='left',family='Times New Roman',weight=400,a=1){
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
  if(paper)return printFrame(cv,f,mode);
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
    c.save();c.translate(560,696);c.scale(.678,1.30);c.translate(-500,-500);
    const p=paint(c,project,phase,-1,-1,.042);c.restore();
    const names=[['DDM.Schur','Schur complement'],['DDM.Schwarz','Schwarz exchange'],['DDM.SharpDN','Optimal relaxation'],['DDM.XZ','Subspace correction'],['TraceRecovery','Field recovery'],['FieldStop','Learned reactions'],['FieldsDN','Energy control'],['WindowDN','History search'],['DDM.Interface','Force balance'],['DDM.Projection','Projections'],['DDM.Thin','Thin overlap'],['MortarWork','Mortar transfer'],['Substructures','Substructuring'],['NoisyTrace','Noisy traces']];
    for(let side of [-1,1]){
      const rows=names.map(([m,s])=>[M.findIndex(n=>n.m===m),s]).filter(([i])=>Math.sign(p.pts[i][0]-500)===side).sort(([a],[b])=>p.pts[a][1]-p.pts[b][1]);
      let last=-50;
      rows.forEach(([i,s],n)=>{
        const [a,b]=p.pts[i],x=560+(a-500)*.678,y=696+(b-500)*1.30;
        const Y=Math.max(last+80,Math.min(1280-80*(rows.length-1-n),y));
        last=Y;const u=ease((phase-M[i].t)/.34);
        if(!u)return;
        let dx=side<0?26:1094;
        const col=nodeColor[i];
        const bend=side<0?221:899;
        line(c,dx,Y+11,bend,Y+11,1.05,col,.59*u);
        line(c,bend,Y+11,x,y,1.1,col,.56*u);
        dot(c,[x,y],3,col,u);
        label(c,s,dx,Y,21,'#e5eef8',side<0?'left':'right','Times New Roman',400,u)
      })
    }
    label(c,'LEAN–DDM',26,1392,23,'#bed4e5','left','Times New Roman',600);
    label(c,M.length+' modules    /    '+L.length.toLocaleString('en-US')+' source points',1094,1392,22,'#b2c5d8','right');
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
      label(c,'0'+(scene+1)+'    /    0'+S.length+'      '+D.decl[curr.id][0],x0,558+dy,23,ink,'left','Times New Roman',400,uu);
      label(c,curr.label,x0,620+dy,50,'#f4f7ff','left','Times New Roman',600,uu);
      const {path,box}=equations[scene];
      c.save();
      c.translate(x0-.45*box[0],690+dy);
      c.scale(.45,.45);
      c.fillStyle='#eef4fa';
      c.globalAlpha=uu;
      c.fill(new Path2D(path));
      c.restore();
      let a='',h0=749;
      c.font='26px Times New Roman';
      for(const word of curr.read.split(' ')){
        const s=a?a+' '+word:word;
        if(c.measureText(s).width>634){label(c,a,x0,h0+dy,26,'#bccde1','left','Times New Roman',400,uu);a=word;h0+=34}
        else a=s
      }
      label(c,a,x0,h0+dy,26,'#bccde1','left','Times New Roman',400,uu)
    }
    if(pull<1){
      const u=1-pull, x=X;
      label(c,'LEAN–DDM     /     PROOF ATLAS',x,254,24,'#66e3de','left','Times New Roman',600,u);
      label(c,'Schwarz methods',x,354,76,'#f7faff','left','Times New Roman',600,u);
      label(c,'in Lean 4',x,438,76,'#f7faff','left','Times New Roman',600,u);
      const ct=M.length+' modules     ·     '+L.length.toLocaleString('en-US')+' source points';
      label(c,ct,x,525,32,'#d0dff4','left','Times New Roman',400,u);
      label(c,A.length+' cross-module links',x,576,30,'#a8bcd4','left','Times New Roman',400,u)
    }
    S.forEach((q,i)=>line(c,X+i*77,843,X+i*77+64,843,3.3,stopColors[i],pull*(i<scene?.92:.25)));
    line(c,X+scene*77,843,X+scene*77+64*t,843,3.3,ink,pull)
  }
  c.restore()
}


// Short labels describe the module they point to. The tour uses declarations.
const paperLabels=[
  [['FieldsDN','Energy control'],['NeuralTrace','Neural traces'],['InexactPatch','Inexact patches'],
   ['FieldStop','Learned reactions'],['TraceRecovery','Field recovery'],['DDM.XZ','Subspace correction'],
   ['Substructures','Substructuring'],['DDM.Poisson','Poisson problem']],
  [['WindowDN','History search'],['SearchSpace','Search subspaces'],['DDM.Thin','Thin overlap'],['DDM.Robin','Robin transmission'],
   ['NonlinearPorts','Nonlinear coupling'],['MortarWork','Mortar transfer'],['DDM.SharpDN','Optimal relaxation'],
   ['DDM.Schwarz','Schwarz exchange'],['DDM.Schur','Schur complement']]
].map(rows=>rows.map(([m,text])=>[M.findIndex(o=>o.m===m),text]));
function printFrame(cv,f,kind){
  const tall=kind==='portrait', page=kind==='paper'||kind==='loop', arb=kind==='landscape';
  const w=tall?1080:page?980:1600,h=tall?1350:page?855:900;
  const c=cv.getContext('2d'),project=makeProjection();
  c.save();c.scale(cv.width/w,cv.height/h);bg(c,w,h);
  if(tall||page||arb){
    const poster=kind==='loop'&&f<.105;
    const t=sat((f-(kind==='loop'?.105:0))/(kind==='loop'?.755:.92));
    const phase=poster?MAX:mix(.32,MAX,t*.64+ease(t)*.36);
    const lum=poster?1-ease((f-.08)/.025):1;
    const scale=tall?1.295:page?.834:1.49;
    const ty=tall?-2:page?-4:0;
    const proj=arb?([x,y])=>[1000-y,500+(x-486)*.762]:tall?([x,y])=>[500+.78*(x-486),y]:project;
    const p=view(c,[500,500],w/2,h/2+ty,scale,()=>paint(c,proj,phase,-1,-1,0,0,null,lum));
    for(let col=0;col<2;col++){
      let rows=paperLabels[col].filter(([i])=>!arb||M[i].m!=='SearchSpace').map(([i,s])=>{
        const [px,py]=p.pts[i],x=w/2+(px-500)*scale,y=h/2+ty+(py-500)*scale;
        return {i,s,x,y,anchor:arb?x:y}
      }).sort((a,b)=>a.anchor-b.anchor);
      const size=tall?21:arb?19:19.6, gap=arb?197:tall?70:44;
      const lower=arb?108:tall?60:51,upper=arb?w-108:tall?h-62:h-64;
      let last=lower-gap;
      rows.forEach(({i,s,x,y,anchor},j)=>{
        const k=Math.max(last+gap, Math.min(upper-gap*(rows.length-1-j),!arb&&M[i].m==='SearchSpace'?anchor+32:anchor));
        last=k;
        const u=ease((phase-M[i].t)/.33)*lum;
        if(u<=0)return;
        const color=nodeColor[i];
        const x0=arb?k:col?w-208:208,y0=arb?(col?h-74:74):k;
        const dx=col?w-15:15,dy=col?h-37:45;
        line(c,x,y,x0,y0,tall?.83:.63,color,u*.64);
        dot(c,[x0,y0],tall?1.8:1.22,color,u);
        label(c,s,arb?k:dx,arb?dy:k+size*.34,size,color,arb?'center':col?'right':'left','Times New Roman',400,u)
      })
    }
  }else{
    // Overview and detail share one camera target and one dependency clock.
    const full=kind==='travel',position=Math.min(S.length-1e-7,f*S.length);
    const j=Math.floor(position),u=position-j,s=S[j],last=S[Math.max(0,j-1)];
    const locus=o=>{
      let p=M[o.mod].p,q=tips.find(l=>l.i===o.id).point;
      return [mix(p[0],q[0],.42),mix(p[1],q[1],.42)]
    };
    const from=locus(last),to=locus(s),move=ease(u/.39);
    const cam=to.map((a,k)=>mix(from[k],a,move));
    let phase=mix(j?M[last.mod].t+.9:.37,j===S.length-1?MAX:M[s.mod].t+.9,ease(u/.43));
    const landed=ease((u-.42)/.13)*(1-ease((u-.93)/.07));
    const on=landed>.1;
    const width=full?1552:832,height=full?660:484,left=full?24:715,top=full?120:142;
    const z=(full?3.25:3.72)*(1-.18*sin(PI*move)+.08*ease(u));
    cam[1]=Math.min(997-height/z*.41,Math.max(24+height/z*.42,cam[1]));
    if(!full){
      const scale=.73,cx=368,cy=475;
      view(c,[500,500],cx,cy,scale,()=>paint(c,project,phase,-1,-1,0));
      const a=width/z*scale,b=height/z*scale;
      corners(c,cx+(cam[0]-500)*scale-a/2,cy+(cam[1]-500)*scale-b/2,a,b,12,1.15,'#3a1847',.88)
    }
    c.save();c.beginPath();c.rect(left,top,width,height);c.clip();
    view(c,cam,left+width/2,top+height/2,z,()=>paint(c,project,phase,on?s.mod:-1,on?s.id:-1,0,.22,[...cam,.59*width/z]));
    for(const [x0,y0,x1,y1] of [[0,0,46,0],[0,0,0,46],[width,0,width-46,0],[0,height,0,height-46]]){
      const fade=c.createLinearGradient(x0+left,y0+top,x1+left,y1+top);
      fade.addColorStop(0,'#ffffff');fade.addColorStop(1,'#ffffff00');
      c.globalAlpha=1;c.fillStyle=fade;c.fillRect(left,top,width,height)
    }
    c.restore();
    label(c,s.label,full?62:left+16,full?848:723,42,'#26152f','left','Times New Roman',700,landed);
  }
  c.restore()
}
