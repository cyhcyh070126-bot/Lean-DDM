function proof(){
 start('Proof dependencies','01 / Lean dependency graph',[
   [nodes.filter(n=>!n.generated&&n.kind==='theorem').length,'Theorems'],
   [nodes.filter(n=>!n.generated&&n.kind==='definition').length,'Definitions'],
   [edges.length,'Direct pairs']]);
 controls.innerHTML='<div class="find"><input type="search" id="find" autocomplete="off" placeholder="Formula, topic or name" aria-label="Search declarations"><div id="hits"></div></div>'+
   '<select id="branch" aria-label="Select a module">'+option('','All modules')+join(Object.keys(modules).map(m=>option(m,names[m])))+'</select>'+
   '<select id="kind" aria-label="Dependency type">'+option('all','All references')+option('b','Proofs and bodies')+option('t','Types')+'</select>'+
   '<select id="levelProof" aria-label="Explanations">'+option('all','All entries')+option('review','With proof notes')+'</select>'+
   '<label><input type="checkbox" id="tech">Helpers</label><label><input type="checkbox" id="scope">Related only</label>';
 $('levelProof').value=level;
 $('levelProof').onchange=e=>{level=e.target.value;if(level==='review'&&!byId[selected].review){branch='';$('branch').value='';selected=modules.Refresh.focus;detail(selected);}paint();};
 $('tech').checked=tech;$('branch').value=branch;$('kind').value=kind;$('scope').checked=scope!=='all';
 $('branch').onchange=e=>{branch=e.target.value;selected=branch?modules[branch].focus:modules.Rectangle.focus;reset();paint();detail(selected);};
 $('kind').onchange=e=>{kind=e.target.value;paint();};
 $('tech').onchange=e=>{tech=e.target.checked;if(!tech&&byId[selected].generated){selected=modules[byId[selected].module].focus;detail(selected);}paint();};
 $('scope').onchange=e=>{scope=e.target.checked?'path':'all';paint();};
 $('find').oninput=e=>{
    const q=e.target.value.toLowerCase().trim();
    const matches=nodes.filter(n=>(!n.generated||tech)&&[n.id,n.title,n.review?.formula,modules[n.module].title].join(' ').toLowerCase().includes(q));
    $('hits').innerHTML=q?join(matches.slice(0,32).map(n=>related(n.id)))||'<p class="muted">No matches</p>':'';
 };
 $('find').onkeydown=e=>{
    if(e.key==='Enter')$('hits').querySelector('button')?.click();
    if(e.key==='Escape')$('hits').innerHTML='';
 };
 reset();paint();detail(selected);
}
function modulePanel(m,note){
 let mod=modules[m];
 panel.innerHTML='<div class="kicker">DDM / '+m+'</div><h2>'+esc(mod.title)+'</h2>'+
 '<div class="formula">'+esc(mod.formula)+'</div><p>'+esc(mod.desc)+'</p>'+
 '<hr><p class="muted">'+note+'</p><h3>Explore the proof</h3>'+related(mod.focus)+
 '<details open><summary>Named declarations · '+ofModule(m).length+'</summary>'+join(ofModule(m).filter(n=>n.id!==mod.focus).map(n=>related(n.id)))+'</details>';
 panel.scrollTop=0;
}
function tree(){
 start('Module atlas','02 / Module imports',[[Object.keys(modules).length,'Modules'],[nodes.filter(n=>!n.generated).length,'Named entries']]);
 controls.innerHTML='<small>Branches show imports. Select a label or leaf to inspect a declaration.</small>';
 const doc=new DOMParser().parseFromString(DATA.atlas,'image/svg+xml');
 const root=doc.documentElement;
 diagram(root.innerHTML,Number(root.getAttribute('width')),Number(root.getAttribute('height')),'Layout adapted from '+link('https://github.com/lamm-mit/multiscale-fracture-lean/tree/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz','MIT LAMM')+' · Apache 2.0');
 const note='The atlas uses fixed coordinates and extracted imports. The proof graph uses Lean types and proof terms.';
 modulePanel('Coupling',note);
 canvas.querySelectorAll('title').forEach(t=>{
   const el=t.parentElement,txt=t.textContent;
   if(!txt.startsWith('DDM'))return;
   const [name,a,b]=txt.split(' '),m=name.slice(4);
   el.classList.add('module');el.style.pointerEvents='all';
   el.onclick=()=>{if(moved)return;if(a==='contains'&&byId[b])select(b,true);else modulePanel(modules[m]?m:(b?.slice(4)||'Coupling'),note);};
 });
 canvas.querySelectorAll('text').forEach(t=>{
   const mod=DATA.labels[t.textContent];
   if(mod){t.classList.add('module');t.onclick=()=>{if(!moved)modulePanel(mod,note);};}
 });
}
function concept(){
 start('From local solves to error control','03 / Mathematical routes',[[concepts.length,'Links'],[Object.keys(modules).length,'Modules']]);
 controls.innerHTML='<small>Select a module to inspect its Lean proofs.</small>';
 const pos={
  Maximum:[110,56],Strips:[400,56],Alternating:[690,56],Interior:[1226,56],
  Poisson:[110,170],Schwarz:[400,170],Parallel:[690,170],Robin:[998,170],Edge:[1226,188],
  Conventions:[110,284],Transmission:[400,284],Layers:[690,284],Dual:[998,284],Boundary:[1226,320],
  Schur:[110,418],Interface:[332,418],Contrast:[554,418],MatrixEnergy:[776,418],Assembly:[998,418],
  Dirichlet:[1226,452],LocalLimit:[1465,452],
  Bar:[110,548],SharpDN:[332,548],MetricExample:[554,548],Guard:[776,548],Refresh:[998,548],
  Rectangle:[1226,584],Pair:[998,666],Stopping:[1226,716],
  Projection:[110,702],VonNeumann:[332,702],Coupling:[554,702],Acceleration:[776,702],
  Stable:[110,852],ClosedSum:[332,852],Robust:[554,852],Sensitivity:[776,832],
  Multisecant:[998,832],Thin:[1226,848],Budget:[1226,980],
  Many:[110,1002],Cyclic:[110,1140],XZ:[332,1140],Error:[554,1002],
  Vector:[776,1002],Modes:[998,1002],Samples:[1226,1120],
  Planes:[110,1300],Slow:[332,1300],Obstruction:[554,1300],Threshold:[776,1300]
 };
 // Route long edges around intervening boxes. Only the concept file supplies links.
 const routes={
  'Transmission-Dual':'M400 284 V343 H998 V322',
  'Interface-MatrixEnergy':'M332 418 V362 H776 V380',
  'Interface-Guard':'M332 418 L452 484 H662 L692 510',
  'Bar-Coupling':'M110 548 V624 H554 V664',
  'Multisecant-Guard':'M998 832 H887 V548 H867',
  'Robust-Modes':'M554 852 L663 916 H998 V964',
  'VonNeumann-Cyclic':'M332 702 L221 767 V1080 L181 1102',
  'ClosedSum-Planes':'M332 852 H234 V1236 H110 V1262',
  'ClosedSum-Obstruction':'M332 852 H444 V1236 L490 1262',
  'Stopping-Samples':'M1226 716 H1360 V1120 H1317',
  'Thin-Samples':'M1226 848 H1108 V1120 H1135',
  'Layers-Contrast':'M690 284 L570 380'
 };
 let draw='<defs><marker id="ca" markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto"><path fill="#93a6ae" d="M0 0L7 3.5L0 7Z"/></marker></defs>';
 for(const {source,target,evidence} of concepts){
  const [x,y]=pos[source],[u,v]=pos[target],angle=Math.atan2(v-y,u-x);
  let a=Math.cos(angle),b=Math.sin(angle),d=Math.min(89/Math.abs(a),36/Math.abs(b));
  const route=routes[source+'-'+target]||('M'+x+' '+y+'L'+(u-a*(d+2))+' '+(v-b*(d+2)));
  draw+='<path data-from="'+source+'" data-to="'+target+'" d="'+route+'" fill="none" stroke="#93a6ae" stroke-width="2" marker-end="url(#ca)"><title>'+esc(evidence)+'</title></path>';
 }
 for(let [m,[x,y]] of Object.entries(pos))draw+='<g role="button" tabindex="0" aria-label="'+names[m]+'" class="topic" data-m="'+m+'" transform="translate('+x+' '+y+')">'+
  '<rect x="-89" y="-36" width="178" height="72" rx="8" stroke="'+palette[m]+'" stroke-width="1.6" fill="white"/>'+
  '<text y="-3" text-anchor="middle" font-size="16" fill="'+palette[m]+'" font-weight="600">'+names[m]+'</text>'+
  '<text y="20" text-anchor="middle" font-size="14" fill="#547080">'+m+'</text></g>';
 diagram(draw,1580,1370,'Arrows suggest a reading order. Use Proofs to see actual references.');
 const set=m=>modulePanel(m,concepts.filter(e=>e.target===m||e.source===m).map(e=>names[e.source]+' → '+names[e.target]+' · '+e.evidence).join('<br>'));
 set('Poisson');canvas.querySelectorAll('[data-m]').forEach(el=>el.onclick=()=>{if(!moved)set(el.dataset.m);});
}
function classic(){
 const groups=DATA.classics, keys=toArray(groups.map(g=>g.source));
 start('Classical results · Sources and proofs','04 / Classical sources',[
   [groups.length,'Groups'],[groups.flatMap(g=>g.theorems).length,'Theorems'],[groups.flatMap(g=>g.definitions).length,'Definitions']]);
 controls.innerHTML='<div class="find"><input type="search" id="needle" placeholder="Search Schwarz, flux, H2 or Lean name" aria-label="Search theorem groups"></div>'+
   '<select id="original" aria-label="Select a source">'+option('','All sources')+join(keys.map(k=>option(k,(refs[k].year||'Mathlib')+' · '+refs[k].title.split(' · ').at(-1).slice(0,28))))+'</select>';
 function openGroup(g){
  canvas.querySelectorAll('[data-result]').forEach(b=>b.classList.toggle('active',b.dataset.result===g.id));
  panel.innerHTML='<div class="row"><span class="pill">✓ Lean Checked</span><span class="tag">'+esc(g.module)+' / '+esc(g.id)+'</span></div>'+
   '<h2>'+esc(g.title)+'</h2><p>'+esc(g.conditions)+'</p><h3>Source location</h3>'+sourceCard(refs[g.source])+
   '<p>'+esc(g.locator)+'</p><h3>Scope of this proof</h3><p>'+esc(g.scope)+'</p>'+
   '<hr><h3>Open Lean declarations · '+g.items.length+'</h3>'+join(g.items.map(id=>related(id)));
  panel.scrollTop=0;
 }
 function list(){
  const q=$('needle').value.trim().toLowerCase(),source=$('original').value;
  const out=groups.filter(g=>(!source||source===g.source)&&[g.title,g.id,g.locator,g.conditions,g.scope,refs[g.source].title,...g.items].join(' ').toLowerCase().includes(q));
  const exact=g=>g.items.some(id=>[id,id.split('.').at(-1)].some(name=>name.toLowerCase()===q));
  if(q)out.sort((a,b)=>Number(exact(b))-Number(exact(a)));
  canvas.innerHTML='<div class="papers">'+(join(out.map(g=>'<button data-result="'+esc(g.id)+'"><span>'+esc(g.id)+'</span><b>'+esc(g.title)+'<small>'+esc(refs[g.source].year||'Mathlib')+' · '+esc(g.locator)+'</small></b><span class="tag">'+esc(names[g.module])+'</span></button>'))||'<p>No matching results.</p>')+'</div>';
  caption.textContent='Showing '+out.length+' groups in mathematical order. IDs are local. Select a group for its source and scope.';
  canvas.scrollTop=0;
  if(out.length)openGroup(out[0]);else panel.innerHTML='';
  canvas.querySelectorAll('[data-result]').forEach((b,i)=>b.onclick=()=>{openGroup(out[i]);if(innerWidth<=880)panel.scrollIntoView({block:'start'});});
 }
 $('needle').oninput=$('original').onchange=list;list();
}
const registry=Object.values(refs);
const bookList=books.map(b=>({...b,id:b.doi,level:'DOI metadata',url:'https://doi.org/'+encodeURI(b.doi).replaceAll('#','%23'),location:b.venue}));
const papers=[...registry,...bookList];
function paperInfo(id){
 const r=papers.find(p=>p.id===id);
 if(!r){panel.innerHTML='<h2>Unresolved DOI</h2>'+link('https://doi.org/'+encodeURI(id),id);return;}
 const chains=(list,title)=>list.length?'<h3>'+title+' · '+list.length+'</h3>'+join(toArray(list).map(k=>{
   const a=papers.find(p=>p.id===k);return '<button class="related" data-paper="'+esc(k)+'">'+esc(a?.title||k)+'<small>'+esc(a?.year??'metadata pending')+'</small></button>'; })):'';
 const doi=r.doi??(r.url.startsWith('https://doi.org/')?r.url.slice(16).toLowerCase():'');
 panel.innerHTML='<div class="row"><span class="pill">'+esc(r.level)+'</span><span class="tag">'+esc(r.year??(r.level==='Source code'?'Mathlib':'Undated'))+'</span></div><h2>'+esc(r.title)+'</h2><p>'+
  esc((r.authors??[]).join(' · '))+'</p><p>'+esc(r.location)+'</p>'+link(r.url,r.doi||'Reading record')+alternateSource(r)+
  (r.aliases?'<h3>DOI in the original citation</h3>'+r.aliases.map(code=>'<p>'+esc(code)+'</p>').join(''):'')+(r.sha256?'<details><summary>Source fingerprint · '+esc(r.pages)+' pages</summary><pre>SHA-256 '+esc(r.sha256)+'</pre></details>':'')+
  '<hr><p class="muted">The lists give direct citations in the recorded bibliography. A paper can appear under both its reading record and its DOI.</p>'+
  chains(cites.filter(e=>e[1]===doi).map(e=>e[0]),'References')+chains(cites.filter(e=>e[0]===doi).map(e=>e[1]),'Cited by')+
  join(Object.keys(modules).filter(m=>modules[m].refs.includes(id)).map(m=>related(modules[m].focus)));
 panel.scrollTop=0;
}
function bibliography(){
 start('Sources and citations','05 / Reading & citation index',[[registry.length,'Reading records'],[books.length,'DOI entries'],[cites.length,'Citations']]);
 controls.innerHTML='<div class="find"><input type="search" id="query" placeholder="Title, author, DOI or keyword" aria-label="Search references"></div>'+
 '<select id="level" aria-label="Evidence level">'+option('','All evidence')+join(toArray(papers.map(r=>r.level)).map(k=>option(k,k)))+'</select>'+
 '<select id="year" aria-label="Publication year">'+option('','All years')+join(toArray(papers.map(r=>r.year).filter(Boolean)).sort().map(y=>option(y,y)))+'</select>';
 function filter(){
   let q=$('query').value.toLowerCase(),year=$('year').value,level=$('level').value;
   let out=papers.filter(r=>(!level||r.level===level)&&(!year||String(r.year)===year)&&
    [r.title,r.id,r.location,...(r.authors||[]),...(r.aliases||[])].join(' ').toLowerCase().includes(q));
   out.sort((a,b)=>Number(!!a.doi)-Number(!!b.doi)||(a.year||3000)-(b.year||3000));
   canvas.innerHTML='<div class="papers">'+(join(out.map(r=>'<button data-paper="'+esc(r.id)+'"><span>'+esc(r.year||'—')+'</span><b>'+esc(r.title)+'<small>'+esc(r.location)+'</small></b><span class="tag">'+esc(r.level)+'</span></button>'))||'<p>No matching records.</p>')+'</div>';
   canvas.scrollTop=0;
   caption.textContent='Showing '+out.length+' records. Search by the original or current DOI. Metadata alone does not establish a theorem.';
   if(out.length)paperInfo(out[0].id);else panel.innerHTML='';
 }
 $('query').oninput=$('year').onchange=$('level').onchange=filter;filter();
}
