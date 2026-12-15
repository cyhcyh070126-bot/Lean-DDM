function proof(){
 start('域分解证明图谱','01 / Lean dependency graph',[
   [nodes.filter(n=>!n.generated&&n.kind==='theorem').length,'具名定理'],
   [nodes.filter(n=>!n.generated&&n.kind==='definition').length,'定义'],
   [edges.length,'直接依赖对']]);
 controls.innerHTML='<div class="find"><input type="search" id="find" autocomplete="off" placeholder="搜索公式、中文或 Lean 名称" aria-label="搜索声明"><div id="hits"></div></div>'+
   '<select id="branch" aria-label="选择模块">'+option('','所有模块')+join(Object.keys(modules).map(m=>option(m,names[m])))+'</select>'+
   '<select id="kind" aria-label="依赖类型">'+option('all','全部依赖')+option('b','证明与定义体')+option('t','类型引用')+'</select>'+
   '<select id="levelProof" aria-label="讲解状态">'+option('all','全部条目')+option('review','逐条讲解')+'</select>'+
   '<label><input type="checkbox" id="tech">辅助项</label><label><input type="checkbox" id="scope">只看关联</label>';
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
    $('hits').innerHTML=q?join(matches.slice(0,32).map(n=>related(n.id)))||'<p class="muted">无匹配结果</p>':'';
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
 '<hr><p class="muted">'+note+'</p><h3>从这里进入证明图</h3>'+related(mod.focus)+
 '<details open><summary>具名定义与定理 · '+ofModule(m).length+'</summary>'+join(ofModule(m).filter(n=>n.id!==mod.focus).map(n=>related(n.id)))+'</details>';
 panel.scrollTop=0;
}
function tree(){
 start('模块与定理','02 / Module imports',[[Object.keys(modules).length,'数学模块'],[nodes.filter(n=>!n.generated).length,'具名条目']]);
 controls.innerHTML='<small>主脉表示模块导入，细枝表示成员。点击分支或叶片查看。</small>';
 const doc=new DOMParser().parseFromString(DATA.atlas,'image/svg+xml');
 const root=doc.documentElement;
 diagram(root.innerHTML,Number(root.getAttribute('width')),Number(root.getAttribute('height')),'布局改编自 '+link('https://github.com/lamm-mit/multiscale-fracture-lean/tree/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz','MIT LAMM')+' · Apache 2.0');
 const note='模块图采用手工坐标和自动读取的导入关系。证明图则来自 Lean 的类型与证明项。';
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
 start('从子域求解到误差控制','03 / Mathematical routes',[[concepts.length,'概念联系'],[Object.keys(modules).length,'模块']]);
 controls.innerHTML='<small>箭头由人工整理。点选模块可跳转到 Lean 证明。</small>';
 const priorPos={VonNeumann:[338,369],Schur:[110,70],Interface:[347,70],MatrixEnergy:[588,70],Assembly:[976,70],Refresh:[812,148],
  Guard:[660,222],Pair:[976,222],Bar:[347,259],Projection:[110,361],Stable:[110,511],
  Many:[110,662],Coupling:[660,388],Error:[347,673],Robust:[347,480],Modes:[660,673],
  Vector:[603,543],Sensitivity:[800,535],Acceleration:[1002,388],Multisecant:[1002,552]};
 const pos={Layers:[687,284],Interior:[1226,56],Edge:[1226,188],Boundary:[1226,320],Dirichlet:[1226,452],Rectangle:[1226,584],Stopping:[1226,716],Thin:[1226,848],Budget:[1226,980],Poisson:[119,170],Schwarz:[402,170],Parallel:[687,170],Robin:[992,170],Maximum:[119,56],
   Transmission:[402,284],Dual:[992,284],Conventions:[119,284],Strips:[402,56],Alternating:[687,56],
   ...Object.fromEntries(Object.entries(priorPos).map(([k,[x,y]])=>[k,[x,y+334]]))};
 let draw='<defs><marker id="ca" markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto"><path fill="#93a6ae" d="M0 0L7 3.5L0 7Z"/></marker></defs>';
 for(const {source,target,evidence} of concepts){
  const [x,y]=pos[source],[u,v]=pos[target],angle=Math.atan2(v-y,u-x);
  let a=Math.cos(angle),b=Math.sin(angle),d=Math.min(89/Math.abs(a),36/Math.abs(b));
  if(source==='Multisecant'&&target==='Guard')draw+='<path transform="translate(0,334)" d="M913 552 C894 536 932 222 752 222" fill="none" stroke="#93a6ae" stroke-width="2" marker-end="url(#ca)"/>';
  else draw+='<path d="M'+x+' '+y+'L'+(u-a*(d+2))+' '+(v-b*(d+2))+'" fill="none" stroke="#93a6ae" stroke-width="2" marker-end="url(#ca)"><title>'+esc(evidence)+'</title></path>';
 }
 for(let [m,[x,y]] of Object.entries(pos))draw+='<g role="button" tabindex="0" aria-label="'+names[m]+'" class="topic" data-m="'+m+'" transform="translate('+x+' '+y+')">'+
  '<rect x="-89" y="-36" width="178" height="72" rx="8" stroke="'+palette[m]+'" stroke-width="1.6" fill="white"/>'+
  '<text y="-3" text-anchor="middle" font-size="18" fill="'+palette[m]+'" font-weight="600">'+names[m]+'</text>'+
  '<text y="20" text-anchor="middle" font-size="14" fill="#547080">'+m+'</text></g>';
 diagram(draw,1350,1082,'箭头表示建议阅读顺序，可与证明层交叉核对。');
 const set=m=>modulePanel(m,concepts.filter(e=>e.target===m||e.source===m).map(e=>names[e.source]+' → '+names[e.target]+' · '+e.evidence).join('<br>'));
 set('Poisson');canvas.querySelectorAll('[data-m]').forEach(el=>el.onclick=()=>{if(!moved)set(el.dataset.m);});
}
function classic(){
 const groups=DATA.classics, keys=toArray(groups.map(g=>g.source));
 start('经典域分解 · 原文与证明','04 / Classical sources',[
   [groups.length,'命题组'],[groups.flatMap(g=>g.theorems).length,'定理'],[groups.flatMap(g=>g.definitions).length,'定义']]);
 controls.innerHTML='<div class="find"><input type="search" id="needle" placeholder="搜 Schwarz、通量、H2 或 Lean 名称" aria-label="搜索经典命题"></div>'+
   '<select id="original" aria-label="选择来源">'+option('','所有来源')+join(keys.map(k=>option(k,(refs[k].year||'Mathlib')+' · '+refs[k].title.split(' · ').at(-1).slice(0,28))))+'</select>';
 function openGroup(g){
  canvas.querySelectorAll('[data-result]').forEach(b=>b.classList.toggle('active',b.dataset.result===g.id));
  panel.innerHTML='<div class="row"><span class="pill">✓ Lean 已复核</span><span class="tag">'+esc(g.module)+' / '+esc(g.id)+'</span></div>'+
   '<h2>'+esc(g.title)+'</h2><p>'+esc(g.conditions)+'</p><h3>原文位置</h3>'+sourceCard(refs[g.source])+
   '<p>'+esc(g.locator)+'</p><h3>本项目证明的范围</h3><p>'+esc(g.scope)+'</p>'+
   '<hr><h3>进入 Lean 声明 · '+g.items.length+'</h3>'+join(g.items.map(id=>related(id)));
  panel.scrollTop=0;
 }
 function list(){
  const q=$('needle').value.trim().toLowerCase(),source=$('original').value;
  const out=groups.filter(g=>(!source||source===g.source)&&[g.title,g.id,g.locator,g.conditions,g.scope,refs[g.source].title,...g.items].join(' ').toLowerCase().includes(q));
  canvas.innerHTML='<div class="papers">'+(join(out.map(g=>'<button data-result="'+esc(g.id)+'"><span>'+esc(g.id)+'</span><b>'+esc(g.title)+'<small>'+esc(refs[g.source].year||'Mathlib')+' · '+esc(g.locator)+'</small></b><span class="tag">'+esc(names[g.module])+'</span></button>'))||'<p>无匹配命题。</p>')+'</div>';
  caption.textContent='显示 '+out.length+' 组，按数学推导排列。编号为本项目索引，原文定位与适用范围见详情。';
  canvas.scrollTop=0;
  if(out.length)openGroup(out[0]);else panel.innerHTML='';
  canvas.querySelectorAll('[data-result]').forEach((b,i)=>b.onclick=()=>{openGroup(out[i]);if(innerWidth<=880)panel.scrollIntoView({block:'start'});});
 }
 $('needle').oninput=$('original').onchange=list;list();
}
const registry=Object.values(refs);
const bookList=books.map(b=>({...b,id:b.doi,level:'DOI 元数据',url:'https://doi.org/'+encodeURI(b.doi).replaceAll('#','%23'),location:b.venue}));
const papers=[...registry,...bookList];
function paperInfo(id){
 const r=papers.find(p=>p.id===id);
 if(!r){panel.innerHTML='<h2>待核对的 DOI</h2>'+link('https://doi.org/'+encodeURI(id),id);return;}
 const chains=(list,title)=>list.length?'<h3>'+title+' · '+list.length+'</h3>'+join(toArray(list).map(k=>{
   const a=papers.find(p=>p.id===k);return '<button class="related" data-paper="'+esc(k)+'">'+esc(a?.title||k)+'<small>'+esc(a?.year??'元数据待核')+'</small></button>'; })):''; 
 const doi=r.doi??(r.url.startsWith('https://doi.org/')?r.url.slice(16).toLowerCase():'');
 panel.innerHTML='<div class="row"><span class="pill">'+esc(r.level)+'</span><span class="tag">'+esc(r.year??'Mathlib')+'</span></div><h2>'+esc(r.title)+'</h2><p>'+
  esc((r.authors??[]).join(' · '))+'</p><p>'+esc(r.location)+'</p>'+link(r.url,r.doi||'核对来源')+(r.sha256?'<details><summary>原件指纹 · '+esc(r.pages)+' 页</summary><pre>SHA-256 '+esc(r.sha256)+'</pre></details>':'')+
  '<hr><p class="muted">阅读索引与 DOI 数据可能指向同一篇论文。这里只显示当前快照中的一跳引文，年份采用数据库返回的出版年。</p>'+
  chains(cites.filter(e=>e[1]===doi).map(e=>e[0]),'本文引用')+chains(cites.filter(e=>e[0]===doi).map(e=>e[1]),'引用本文')+
  join(Object.keys(modules).filter(m=>modules[m].refs.includes(id)).map(m=>related(modules[m].focus)));
 panel.scrollTop=0;
}
function bibliography(){
 start('文献与引用','05 / Reading & citation index',[[registry.length,'阅读索引'],[books.length,'DOI 条目'],[cites.length,'引文记录']]);
 controls.innerHTML='<div class="find"><input type="search" id="query" placeholder="标题、作者、DOI 或关键字" aria-label="搜索文献"></div>'+
 '<select id="level" aria-label="阅读深度">'+option('','所有证据')+join(toArray(papers.map(r=>r.level)).map(k=>option(k,k)))+'</select>'+
 '<select id="year" aria-label="出版年">'+option('','所有年份')+join(toArray(papers.map(r=>r.year).filter(Boolean)).sort().map(y=>option(y,y)))+'</select>';
 function filter(){
   let q=$('query').value.toLowerCase(),year=$('year').value,level=$('level').value;
   let out=papers.filter(r=>(!level||r.level===level)&&(!year||String(r.year)===year)&&
    [r.title,r.id,r.location,...(r.authors||[])].join(' ').toLowerCase().includes(q));
   out.sort((a,b)=>Number(!!a.doi)-Number(!!b.doi)||(a.year||3000)-(b.year||3000));
   canvas.innerHTML='<div class="papers">'+(join(out.map(r=>'<button data-paper="'+esc(r.id)+'"><span>'+esc(r.year||'—')+'</span><b>'+esc(r.title)+'<small>'+esc(r.location)+'</small></b><span class="tag">'+esc(r.level)+'</span></button>'))||'<p>当前筛选无匹配记录。</p>')+'</div>';
   canvas.scrollTop=0;
   caption.textContent='显示 '+out.length+' 条。DOI 元数据仅用于追溯，待匹配 DOI 保留在引文里。';
   if(out.length)paperInfo(out[0].id);else panel.innerHTML='';
 }
 $('query').oninput=$('year').onchange=$('level').onchange=filter;filter();
}
