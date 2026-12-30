// Render a single annotated graph using the same module and theorem IDs as the explorer.
// Run from Visualization with the Playwright and Chromium setup used for render.cjs.
const {chromium}=require('playwright-core');
const vector=process.argv.includes('--paths');
const sharp=vector?null:require('sharp');
const path=require('node:path'),{pathToFileURL}=require('node:url');

async function render(){
  const browser=await chromium.launch({headless:true});
  try{
    const page=await browser.newPage();
    await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
    await page.addScriptTag({path:path.resolve('pair.js')});
    await page.addScriptTag({path:path.resolve('single.js')});
    for(const mobile of vector?[false]:[false,true]){
      const result=await page.evaluate(({small,vector})=>{
        const check=(value,name)=>{if(!value)throw Error(name)};
        const view=document.createElement('canvas');
        const w=1080,h=small?1980:864,density=small?1:2;
        view.width=w*density;view.height=h*density;
        const c=view.getContext('2d');
        c.scale(density,density);bg(c,w,h);
        // PDF mode records the final paths in poster coordinates, before rasterization.
        // The renderer uses uniform scaling and one segment per path.
        const paths=[];
        if(vector){
          const unit=()=>{
            const t=c.getTransform();
            check(t.a===t.d && !t.b && !t.c && !t.e && !t.f,'unexpected transform');
            return t.a/density
          };
          let shape;
          c.beginPath=()=>{shape=[]};
          c.moveTo=(x,y)=>{shape=[x,y]};
          c.lineTo=(x,y)=>shape.push(x,y);
          c.bezierCurveTo=(...coords)=>shape.push(...coords);
          c.arc=(x,y,r,a,b)=>{
            check(a===0 && b===2*Math.PI,'partial circle');
            shape=[x,y,r]
          };
          const record=fill=>{
            check([3,4,8].includes(shape.length),'unknown path');
            const z=unit();
            paths.push([fill?'fill':'stroke',fill?c.fillStyle:c.strokeStyle,c.globalAlpha,
              fill?0:c.lineWidth*z,shape.map(x=>x*z)])
          };
          c.fill=()=>record(true);
          c.stroke=()=>record(false);
          c.fillText=(t,x,y)=>paths.push(['text',c.fillStyle,c.globalAlpha,
            parseFloat(c.font)*unit(),[x*unit(),y*unit(),t,c.textAlign]]);
        }
        const {nodes,labels,elbow,project}=single.paintScene(c,small,0);
        const located=D.decl.flatMap(([id,m,n,k],i)=>k==='theorem'&&n?[m+':'+i]:[]);
        const members=new Set(tips.map(l=>l.m+':'+l.i));
        check(members.size===tips.length&&members.size===located.length&&located.every(t=>members.has(t)),'theorem coverage');
        const links=new Set(D.deps.map(([a,b])=>[D.decl[a][1],D.decl[b][1]])
          .filter(([a,b])=>a!==b).map(([a,b])=>a+'>'+b));
        check(arcs.length===links.size&&arcs.every(e=>links.delete(e.a+'>'+e.b)),'module edges');
        check(nodes.length===M.length&&new Set(M.map(n=>n.m)).size===nodes.length,'unique modules');
        check(labels.length===31&&new Set(labels.map(n=>n.i)).size===31,'labels');
        const roots=[...M.keys()].filter(i=>!arcs.some(e=>e.b===i));
        const spine=arcs.filter(e=>e.spine).sort((u,v)=>M[u.a].d-M[v.a].d);
        check(spine.length===17 && spine.every((e,j)=>!j || spine[j-1].b===e.a),'broken module path');
        check(M[spine[0].a].m==='DDM.Schur' && M[spine.at(-1).b].m==='WindowDN','spine endpoints');
        const all=[...nodes,...tips.map(l=>project(l.point))];
        const margin=Math.min(...all.map(([x,y])=>Math.min(x,w-x,y,h-y)));
        check(margin>4,'clipped graph');
        check(all.every(([x])=>x>elbow && x<w-elbow),'graph spills into label band');
        if(vector){
          const curves=paths.filter(p=>p[0]==='stroke'&&p[4].length===8);
          check(curves.length===arcs.length+spine.length+members.size,'missing PDF curves');
          check(paths.filter(p=>p[0]==='text').length===labels.length,'missing PDF labels');
          return {w,h,paths,elbow}
        }
        return {data:view.toDataURL().split(',')[1],stats:{modules:nodes.length,edges:arcs.length,
          theorems:members.size,roots:roots.length,labels:labels.length,margin,dimensions:[view.width,view.height]}}
      },{small:mobile,vector});
      if(vector){
        process.stdout.write(JSON.stringify(result));
        return
      }
      const output=path.resolve('../docs/figures',mobile?'proof-graph-mobile.png':'proof-graph.png');
      // A fixed-size palette keeps the static images small enough for a repository page.
      await sharp(Buffer.from(result.data,'base64')).removeAlpha()
        .png({palette:true,dither:0,compressionLevel:9,effort:5}).toFile(output);
      console.log(path.basename(output),result.stats)
    }
  }finally{await browser.close()}
}
render().catch(e=>{console.error(e);process.exitCode=1});
