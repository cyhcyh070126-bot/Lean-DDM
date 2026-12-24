'use strict';
const $ = id => document.getElementById(id);
const DATA = JSON.parse($('payload').textContent);
const {nodes,modules,edges,concepts,refs,books,cites,commit}=DATA;
const byId=Object.fromEntries(nodes.map(n=>[n.id,n]));
const canvas=$('scene'), panel=$('panel'), controls=$('toolbar'), caption=$('caption');
const home='https://github.com/cyhcyh070126-bot/Lean-DDM/blob/'+commit+'/';
const esc = text => String(text??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const tag = (name,a,body='') => '<'+name+' '+a+'>'+body+'</'+name+'>';
const link = (href,txt) => '<a href="'+esc(href)+'" target="_blank" rel="noopener noreferrer">'+esc(txt)+' ↗</a>';
const btn = (txt,id) => '<button type="button" class="btn" id="'+id+'">'+esc(txt)+'</button>';
const option = (id,txt) => '<option value="'+esc(id)+'">'+esc(txt)+'</option>';
const join = list => list.join('');
const toArray = input => Array.from(new Set(input));
const ofModule = m => nodes.filter(n=>!n.generated&&n.module===m).sort((a,b)=>a.line-b.line);
let mode='proof', selected=modules.Rectangle.focus, tech=false, branch='', scope='all', level='all', kind='all';
let zoom=1,dx=0,dy=0,drag=null,moved=false;
let connected, prior, post, proofEdges;
function start(title,tagline,counts){
 $('title').textContent=title; $('tag').textContent=tagline;
 $('counts').innerHTML=join(counts.map(([num,key])=>'<span><b>'+num+'</b>'+key+'</span>'));
 controls.innerHTML='';caption.innerHTML='';canvas.innerHTML='';canvas.className='';
 canvas.scrollTop=0;$('tip').hidden=true;drag=null;
}
function detail(id){
 const n=byId[id],m=modules[n.module],d=n.review;
 const rn=arr=>join(arr.map(a=>related(a)));
 const rel=(label,arr,open=false)=>'<details '+(open?'open':'')+'><summary>'+label+' · '+arr.length+'</summary>'+rn(arr)+'</details>';
 const up=edges.filter(e=>e[1]===id).map(e=>e[0]),down=edges.filter(e=>e[0]===id).map(e=>e[1]);
 const code= n.code?'<details><summary>Lean source · L'+n.line+'</summary><pre>'+esc(n.code)+'</pre>'+
   link(home+'DDM/'+n.module+'.lean#L'+n.line,'Open pinned revision')+'</details>':'';
 panel.innerHTML='<div class="row"><span class="pill">✓ Kernel checked</span><span class="tag">'+
  esc(n.generated?'Auxiliary declaration':n.kind==='theorem'?'Theorem':'Definition')+' · '+n.module+'</span></div>'+
  '<h2>'+esc(n.title)+'</h2><div class="ident">'+esc(id)+'</div>'+
  (n.generated?'<p>Generated helper. Its kernel type and direct dependencies are available below.</p>':
   (d?'':'<h3>Module formula</h3>')+'<div class="formula">'+esc(d?.formula??m.formula)+'</div>'+
   (d?'<h3>Assumptions</h3><p>'+esc(d.assumptions)+'</p><h3>Proof idea</h3>':'<h3>Module overview</h3>')+'<p>'+esc(d?.argument??m.desc)+'</p>')+
  '<details><summary>Full Lean type and assumptions</summary><pre>'+esc(n.type)+'</pre></details>'+code+
  (n.crosswalk?'<details><summary>Source correspondence '+esc(n.crosswalk.group??'')+'</summary>'+sourceCard(refs[n.crosswalk.source])+
    '<h3>'+esc(n.crosswalk.locator)+'</h3><p>'+esc(n.crosswalk.scope)+'</p></details>':'')+
  rel('Direct prerequisites',up,true)+rel('Used directly by',down)+
  '<details><summary>Axioms and external constants</summary><p class="muted">Axioms · '+esc(n.axioms.join(', ')||'None')+'</p><pre>'+esc(n.external.join('\n')||'No external references')+'</pre></details>'+
  '<details><summary>Module references · '+m.refs.length+'</summary><small>These sources cover the module. See the correspondence above for statement-specific qualifications.</small>'+join(m.refs.map(key=>sourceCard(refs[key])))+'</details>'+
  '<details><summary>Named declarations in this module</summary>'+rn(ofModule(n.module).map(v=>v.id))+'</details>'+
  '<hr><div class="muted">Lean 4.36.0 · '+esc(commit.slice(0,7))+' · '+link(home+'Verification/Scripts/Audit.lean','Audit script')+'</div>';
 panel.scrollTop=0;
}
function related(id){
 const n=byId[id];
 return '<button class="related '+(id===selected?'active':'')+'" data-id="'+esc(id)+'">'+esc(n.title)+
  '<small>'+esc(id)+'</small></button>';
}
function alternateSource(r){
 const copy = DATA.access[r.id];
 return copy ? '<small>'+link(copy[1],copy[0])+'</small>' : '';
}
function sourceCard(r){
 return '<div class="related">'+link(r.url,r.title)+alternateSource(r)+'<small>'+esc([r.year,r.level,r.location].filter(Boolean).join(' · '))+'</small>'+(r.sha256?'<details><summary>Source file · '+esc(r.pages)+' pages</summary><pre>SHA-256 '+esc(r.sha256)+'</pre></details>':'')+'</div>';
}
function select(id,goto=false){
 if(goto&&mode!=='proof'){kind='all';scope='all';branch='';}
 if(!byId[id])return;
 selected=id;
 if(level==='review'&&!byId[id].review){level='all';if($('levelProof'))$('levelProof').value=level;}
 if(byId[id].generated)tech=true;
 if(branch&&branch!==byId[id].module)branch='';
 if(goto || mode!=='proof'){mode='proof';draw();}else{paint();detail(id);}
 if(innerWidth<=880)panel.scrollIntoView({block:'start'});
}
function tip(el,line1,line2){
 el.addEventListener('pointermove',ev=>{
  if(drag)return;
  let div=$('tip');div.innerHTML=esc(line1)+'<small>'+esc(line2)+'</small>';div.hidden=false;
  div.style.left=Math.max(8,Math.min(innerWidth-div.offsetWidth-10,ev.clientX+12))+'px';
  div.style.top=Math.min(innerHeight-div.offsetHeight-10,ev.clientY+12)+'px';
 });
 el.addEventListener('pointerleave',()=>$('tip').hidden=true);
}
function save(content,mime,file){
 const url=URL.createObjectURL(new Blob([content],{type:mime}));
 const a=document.createElement('a');a.href=url;a.download=file;a.click();setTimeout(()=>URL.revokeObjectURL(url),1200);
}
function transform(){
 const target=$('world');if(target)target.setAttribute('transform','translate('+dx+' '+dy+') scale('+zoom+')');
}
function reset(){dx=dy=0;zoom=1;transform();}
function scaleBy(k,x,y){
 const box=canvas.querySelector('svg').viewBox.baseVal;
 x=x??box.width/2;y=y??box.height/2;
 const z=Math.min(6,Math.max(.6,zoom*k));
 dx=x-(x-dx)*z/zoom;dy=y-(y-dy)*z/zoom;zoom=z;transform();
}
function diagram(contents,w,h,legend){
 canvas.className='diagram';
 canvas.innerHTML='<svg xmlns="http://www.w3.org/2000/svg" role="group" aria-label="Zoomable graph" viewBox="0 0 '+w+' '+h+'"><g id="world">'+contents+'</g></svg>';
 const svg=canvas.firstChild;
 caption.innerHTML='<div class="terms">'+legend+'</div><div class="actions">'+btn('−','minus')+btn('+','plus')+btn('Reset','reset')+btn('Export SVG','export')+'</div>';
 $('minus').onclick=()=>scaleBy(.8);$('plus').onclick=()=>scaleBy(1.25);$('reset').onclick=reset;
 $('export').onclick=()=>save(new XMLSerializer().serializeToString(svg),'image/svg+xml','Lean-DDM-'+mode+'.svg');
 const point=e=>new DOMPoint(e.clientX,e.clientY).matrixTransform(svg.getScreenCTM().inverse());
 svg.onwheel=e=>{e.preventDefault();const p=point(e);scaleBy(e.deltaY>0?.89:1.12,p.x,p.y);};
 svg.onpointerdown=e=>{if(e.button!==0)return;const p=point(e);moved=false;drag={x:p.x,y:p.y,dx,dy};};
 svg.onpointermove=e=>{
   if(!drag)return;const p=point(e);
   if(Math.abs(p.x-drag.x)+Math.abs(p.y-drag.y)>4)moved=true;
   if(moved){$('tip').hidden=true;svg.setPointerCapture(e.pointerId);dx=drag.dx+p.x-drag.x;dy=drag.dy+p.y-drag.y;transform();}
 };
 svg.onlostpointercapture=svg.onpointercancel=svg.onpointerup=()=>{drag=null;};
 svg.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();moved=false;e.target.dispatchEvent(new MouseEvent('click',{bubbles:true}));}};
 transform();
}
const previous={
 Schur:[102,115],Interface:[289,107],MatrixEnergy:[497,108],Assembly:[690,68],Refresh:[594,234],
 Guard:[774,222],Pair:[924,118],Projection:[92,310],Stable:[135,495],Many:[99,663],
 Bar:[348,323],Coupling:[534,376],Sensitivity:[788,395],Multisecant:[935,406],Acceleration:[842,565],
 Modes:[630,669],Error:[300,652],Robust:[459,512],Vector:[656,471]};
const coord={Threshold:[1170,1420],Obstruction:[1470,1410],Planes:[595,1420],Slow:[905,1420],MetricExample:[1300,1250],SharpDN:[507,1230],Contrast:[1065,1212],ClosedSum:[98,765],Cyclic:[180,1210],XZ:[810,1208],Samples:[1510,1225],LocalLimit:[1288,1084],Layers:[1100,590],Interior:[1330,98],Edge:[1530,195],Boundary:[1320,339],Dirichlet:[1525,480],Rectangle:[1297,596],Stopping:[1510,710],Thin:[1290,867],Budget:[1500,982],VonNeumann:[1053,262],Poisson:[105,92],Schwarz:[322,91],Parallel:[533,95],Transmission:[754,93],Dual:[970,93],Robin:[1162,93],Maximum:[107,263],Strips:[330,260],Alternating:[555,256],Conventions:[799,257],...Object.fromEntries(Object.entries(previous).map(([k,[x,y]])=>[k,[x+118,y+335]]))};
const palette={Threshold:'#953048',Obstruction:'#a03645',Planes:'#036660',Slow:'#62489a',MetricExample:'#984224',SharpDN:'#984224',Contrast:'#984224',ClosedSum:'#694b8a',Cyclic:'#694b8a',XZ:'#6c448c',Samples:'#b54520',LocalLimit:'#0a6d61',Layers:'#984224',Interior:'#694b8a',Edge:'#694b8a',Boundary:'#694b8a',Dirichlet:'#694b8a',Rectangle:'#0a6d61',Stopping:'#0a6d61',Thin:'#b54520',Budget:'#0a6d61',VonNeumann:'#6c448c',Poisson:'#24588a',Schwarz:'#126d60',Parallel:'#126d60',Transmission:'#984224',Dual:'#984224',Robin:'#99601d',Maximum:'#6859a1',Strips:'#6859a1',Alternating:'#6859a1',Conventions:'#984224',Refresh:'#2e6ba0',Sensitivity:'#117c72',MatrixEnergy:'#2e6ba0',Assembly:'#2e6ba0',Many:'#804b92',Schur:'#2e6ba0',Interface:'#2e6ba0',Guard:'#c54e32',Pair:'#c54e32',
 Projection:'#804b92',Stable:'#804b92',Bar:'#117c72',Coupling:'#117c72',Multisecant:'#ac671b',
 Acceleration:'#ac671b',Modes:'#5147a2',Error:'#5147a2',Robust:'#5147a2',Vector:'#5147a2'};
const names={Threshold:'Step 2 tests',Obstruction:'Failed split',Planes:'Slow pair',Slow:'Slow orbits',MetricExample:'Norm comparison',SharpDN:'Matrix D–N',Contrast:'Robust weights',ClosedSum:'Closed sums',Cyclic:'Cyclic projections',XZ:'XZ identity',Samples:'Grid aliasing',LocalLimit:'Local limits',Layers:'Two materials',Interior:'Harmonic limits',Edge:'Edge lifts',Boundary:'Four sides',Dirichlet:'Dirichlet data',Rectangle:'Rectangles',Stopping:'Stopping',Thin:'False stop',Budget:'Work criterion',VonNeumann:'Two projections',Poisson:'Poisson',Schwarz:'Alternating',Parallel:'Parallel',Transmission:'D–N / N–N',Dual:'Dual flux',Robin:'Robin traces',Maximum:'Max principle',Strips:'Strips',Alternating:'Gluing',Conventions:'Weights',Refresh:'Cache',Sensitivity:'Sensitivity',MatrixEnergy:'Energy test',Assembly:'Assembly',Many:'Subspaces',Schur:'Condensation',Interface:'Reactions',Guard:'Residual test',Pair:'Two unknowns',
 Projection:'Projection',Stable:'Stable splitting',Bar:'Scalar Schwarz',Coupling:'FEM–NO',Multisecant:'IQN–ILS',Acceleration:'Aitken',Modes:'Robin modes',Error:'Recurrences',Robust:'Slopes',Vector:'Vectors'};
function trace(edges,id,j){
 const adj={};for(const e of edges)(adj[e[j]]??=[]).push(e[1-j]);
 const todo=[id],seen=new Set();
 while(todo.length){const a=todo.pop();if(seen.has(a))continue;seen.add(a);todo.push(...(adj[a]||[]));}
 return seen;
}
function paint(){
 proofEdges=edges.filter(e=>kind==='all'||e[2].includes(kind));
 prior=trace(proofEdges,selected,1);post=trace(proofEdges,selected,0);connected=new Set([...prior,...post]);
 const show=n=>(level==='all'||n.review)&&(tech||!n.generated)&&(!branch||branch===n.module)&&(scope==='all'||connected.has(n.id));
 const visible=nodes.filter(show),loc={},labels=[];
 let content='<defs>'+['#177e71','#c65127','#91a9b1'].map((c,i)=>'<marker id="arrow'+i+'" markerWidth="6" markerHeight="6" refX="5" refY="3" orient="auto-start-reverse" markerUnits="userSpaceOnUse"><path d="M0 0L6 3L0 6Z" fill="'+c+'"/></marker>').join('')+'</defs>';
 for(let [m,[X,Y]] of Object.entries(coord)){
  const list=visible.filter(n=>n.module===m).sort((a,b)=>a.rank-b.rank);
  if(!list.length)continue;
  let r=branch?232:Math.min(86,25+8.1*Math.sqrt(list.length));
  if(branch){X=510;Y=373;}
  for(let [i,n] of list.entries()){
    const angle=i*2.39996+.84;const s=r*Math.sqrt((i+.16)/list.length);
    loc[n.id]=[X+s*Math.cos(angle)*(branch?1.47:1.18),Y+s*Math.sin(angle)*.92];
  }
  labels.push([m,X,Y+r*.94+20]);
 }
 const shown=proofEdges.filter(([s,t])=>loc[s]&&loc[t]);
 const group=(a,b)=>prior.has(a)&&prior.has(b)?0:post.has(a)&&post.has(b)?1:2;
 for(let [a,b,k] of [...shown].sort((e,f)=>group(f[0],f[1])-group(e[0],e[1]))){
   const [x,y]=loc[a],[u,v]=loc[b],col=group(a,b);
   const single=a===selected||b===selected,h=col<2;
   const l=Math.hypot(u-x,v-y)||1, bend=Math.min(l*.21,56);
   const cx=(x+u)/2-(v-y)*bend/l,cy=(y+v)/2+(u-x)*bend/l;
   const dist=Math.hypot(cx-u,cy-v),end=Math.min(.85,(b===selected?10:6)/dist);
   const d='M'+x+' '+y+' Q'+cx+' '+cy+' '+(u+end*(cx-u))+' '+(v+end*(cy-v));
   content+='<path d="'+d+'" stroke="'+['#177e71','#c65127','#91a9b1'][col]+'" stroke-width="'+(single?2.5:h?1.55:1.1)+'" '+(k==='t'?'stroke-dasharray="4 3"':'')+' fill="none" opacity="'+(single?.95:h?.63:.29)+'" '+(h||branch?'marker-end="url(#arrow'+col+')"':'')+'/>';
 }
 for(let n of visible){
   const [x,y]=loc[n.id],hot=n.id===selected,inPath=connected.has(n.id);
   const fill=hot?'#112c3e':inPath?(prior.has(n.id)?'#11796a':'#c65127'):palette[n.module];
   let r=hot?8:n.generated?2.9:n.kind==='definition'?4.4:5.6;if(branch)r*=1.4;
   content+='<g class="dot" tabindex="0" role="button" aria-label="'+esc(n.title)+'" data-n="'+esc(n.id)+'" transform="translate('+x+' '+y+')">'+
    (hot?'<circle r="14" stroke="#123140" stroke-width="1.4" fill="white"/>':'')+
    '<circle r="'+(r+2.5)+'" fill="transparent"/><circle class="core" r="'+r+'" fill="'+(n.kind==='definition'&&!hot?'white':fill)+'" stroke="'+fill+'" stroke-width="2" opacity="'+(inPath?1:.77)+'"/></g>';
 }
 for(let [m,x,y] of labels){
    content+='<text class="heading" data-m="'+m+'" text-anchor="middle" x="'+x+'" y="'+y+'" font-size="17" font-weight="600" stroke="white" stroke-width="5" paint-order="stroke" fill="'+palette[m]+'">'+names[m]+'</text>';
 }
 diagram(content,branch?1020:1650,branch?770:1530,'<span style="color:#167869">● Upstream</span><span style="color:#bd4f2b">● Downstream</span> ○ Definition · Dashed for type only · '+visible.length+' nodes / '+shown.length+' pairs');
 canvas.querySelectorAll('[data-n]').forEach(el=>{
   const n=byId[el.dataset.n];tip(el,n.title,n.id);
   el.onclick=()=>{if(!moved){$('tip').hidden=true;select(n.id);}};
 });
 canvas.querySelectorAll('[data-m]').forEach(el=>el.onclick=()=>{if(!moved){branch=branch?'':el.dataset.m;selected=modules[el.dataset.m].focus;proof();}});
}
