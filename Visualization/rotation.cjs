// Animated vector previews for GitHub. Run with Node from Visualization.
const fs=require('node:fs'), path=require('node:path');
const {pathToFileURL}=require('node:url');
const {chromium}=require('playwright-core');

(async()=>{
  const browser=await chromium.launch({headless:true});
  try{
    const page=await browser.newPage();
    await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
    for (const src of ['pair.js','single.js']) await page.addScriptTag({path:path.resolve(src)});
    for (const mobile of [false,true]){
      const result=await page.evaluate(small=>{
        const cv=document.createElement('canvas');
        const w=1080,h=small?1980:864,N=28,k=10;
        cv.width=w;cv.height=h;
        const scene=Array.from({length:N},(_,i)=>single.frame(cv,i/N,small,false));
        const steps=scene.map(({project})=>point=>{
          const [x,y]=project(point);return Math.round(x*k)+' '+Math.round(y*k)
        });
        const header='<svg xmlns="http://www.w3.org/2000/svg" width="'+2*w+'" height="'+2*h+'" viewBox="0 0 '+w*k+' '+h*k+'" role="img" aria-labelledby="heading description">';
        const out=[header,'<title id="heading">Domain decomposition in Lean 4</title>',
          '<desc id="description">The '+D.nodes.length+' modules, '+D.links.length+' directed inter-module connections and '+D.leaves.length+' source points rotate together. '+scene[0].labels.length+' topic labels follow their modules.</desc>',
          '<rect width="100%" height="100%" fill="white"/>','<g fill="none" stroke-linecap="round" stroke-linejoin="round">'];
        const attr=(name,values)=>'<animate attributeName="'+name+'" dur="20s" repeatCount="indefinite" values="'+values.concat(values[0]).join(';')+'"/>';
        function draw(d,color,width,alpha,kind){
          out.push('<path data-kind="'+kind+'" stroke="'+color+'" stroke-width="'+Math.round(width*k)+'" opacity="'+alpha+'" d="'+d[0]+'">'+attr('d',d)+'</path>')
        }
        function groups(rows,key){
          const map=new Map();
          for(const r of rows){
            const v=key(r);if(!map.has(v))map.set(v,[]);
            map.get(v).push(r)
          }
          return [...map.values()]
        }
        function curves(rows,color,width,alpha,kind){
          // Round in the original view box first, then store offsets from
          // the start of each cubic. Interpolation preserves the same curve.
          const d=steps.map(xy=>rows.map(e=>{
            const start=xy(M[e.a??e.m].p);
            const [x,y]=start.split(' ').map(Number);
            const offsets=[e.c1,e.c2,e.point??M[e.b].p].flatMap(p=>{
              const [u,v]=xy(p).split(' ').map(Number);
              return [u-x,v-y];
            });
            return 'M'+start+'c'+offsets.join(' ').replace(/ -/g,'-');
          }).join(''));
          draw(d,color,width,alpha,kind)
        }
        function dots(points,color,diameter,kind){
          draw(steps.map(xy=>points.map(p=>'M'+xy(p)+'h0').join('')),color,diameter,1,kind);
        }
        // Batch strokes by style. Each curve is a separate subpath with the same
        // endpoints in every pose. The browser interpolates the control points.
        const normal=arcs.filter(e=>!e.spine),spine=arcs.filter(e=>e.spine);
        const tone=s=>'#'+[1,3,5].map(n=>Math.min(255,Math.round(parseInt(s.slice(n,n+2),16)/16)*16).toString(16).padStart(2,'0')).join('');
        for(const group of groups(normal,e=>tone(e.color)+'_'+Math.min(3,Math.floor(Math.log2(e.w))))){
          const e=group[0],t=Math.min(3,Math.floor(Math.log2(e.w)));
          curves(group,e.color,.65+.16*t,.25+.068*t,'edge')
        }
        curves(spine,'#542062',5.9,.38,'spine-halo');
        curves(spine,'#37113f',3.55,.96,'spine');
        for(const group of groups(tips,e=>tone(e.ink)+'_'+e.dense)){
          const t=group[0];
          curves(group,t.ink,t.dense?(small?.55:.48):(small?.89:.72),t.dense?.235:.56,'theorem')
        }
        for(const group of groups(tips,e=>tone(e.ink)+Math.round(e.r*2))){
          dots(group.map(e=>e.point),group[0].ink,Math.round(group[0].r*2)*(small?1.22:1),'tip')
        }
        for(const group of groups(badges,e=>Math.round(e.w))){
          dots(group.map(e=>M[e.i].p),'#ffffff',Math.round(group[0].w)*1.23+1.6,'module-halo')
        }
        for(const group of groups(badges,e=>tone(e.c)+Math.round(e.w))){
          dots(group.map(e=>M[e.i].p),group[0].c,Math.round(group[0].w)*1.23,'module')
        }
        const fs=small?43:21.3;
        const line=(a,b)=>'M'+a+'L'+b;
        const pos=(x,y)=>Math.round(x*k)+' '+Math.round(y*k);
        const leaders=[],text=[];
        for(const [j,l] of scene[0].labels.entries()){
          const data=scene.map(f=>f.labels[j]);
          const coords=data.map(r=>pos(r.x0,r.y0)),node=data.map(r=>pos(r.x,r.y));
          const lines=node.map((q,i)=>line(q,coords[i]));
          draw(lines,'white',fs*.11,.68,'leader-halo');
          draw(lines,l.color,fs*.043,.73,'leader');
          draw(coords.map(p=>'M'+p+'h0'),l.color,fs*.18,1,'anchor');
          const radius=(l.module==='DDM.Schur'||l.module==='WindowDN') ? .60 : .40;
          leaders.push(()=>{
            draw(node.map(p=>'M'+p+'h0'),'#fff',fs*(radius+.104),1,'focus-halo');
            draw(node.map(p=>'M'+p+'h0'),l.color,fs*radius,1,'focus')
          });
          const parts=!small?[l.text]:l.text==='Dirichlet–Neumann'?['Dirichlet–','Neumann']:l.text.split(' ');
          for(const [i,part] of parts.entries()){
            const y=data.map(e=>Math.round((e.y0+fs*(.335+1.10*(i-(parts.length-1)/2)))*k));
            const pad=small?16:10;
            const x=(l.isLeft?pad:w-pad)*k;
            text.push('<text x="'+x+'" y="'+y[0]+'" fill="'+l.color+'" text-anchor="'+(l.isLeft?'start':'end')+'">'+part+attr('y',y)+'</text>')
          }
        }
        leaders.forEach(f=>f());
        out.push('</g>','<g font-family="Times New Roman, Times, serif" font-size="'+fs*k+'" font-weight="500">',...text,'</g>','</svg>');
        return out.join('\n')+'\n'
      },mobile);
      const name='proof-graph'+(mobile?'-mobile':'')+'.svg';
      const file=path.resolve('../docs/figures',name);
      if(!fs.existsSync(file)||fs.readFileSync(file,'utf8')!==result) fs.writeFileSync(file,result);
      console.log(name,Buffer.byteLength(result))
    }
  }finally{await browser.close()}
  // Use exactly these poses for both SVG encodings, including the label baselines.
  const python=process.env.PYTHON || (process.platform==='win32'?'python':'python3');
  require('node:child_process').execFileSync(python,['-B',path.resolve(__dirname,'svg_motion.py')],{stdio:'inherit'});
})().catch(e=>{console.error(e);process.exitCode=1});
