// Render a single annotated graph using the same module and theorem IDs as the explorer.
// Run from Animations with the Playwright and Chromium setup used for render.cjs.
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
    for(const mobile of vector?[false]:[false,true]){
      const result=await page.evaluate(({small,vector})=>{
        const check=(value,name)=>{if(!value)throw Error(name)};
        const view=document.createElement('canvas');
        const w=1080,h=small?1240:864,density=small?1:2;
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
        const index=pairView.entries.flat();
        const left=new Set(['HybridSolve','DDM.Stopping','DDM.Robin','VariableSweep','NonlinearLift',
          'DDM.Maximum','DDM.Stable','DDM.Projection','DDM.Poisson']);
        const sx=small ? .825 : .974,sy=small?1.185:.828;
        const project=([x,y])=>[w/2+(x-492)*sx,h/2+(y-503)*sy];
        const scale=small?1.21:.92;
        c.save();c.scale(scale,scale);
        // One pass through the paper renderer, with all layers fully visible.
        const {pts}=paint(c,p=>project(p).map(x=>x/scale),MAX,-1,-1,0,0);
        c.restore();
        const nodes=pts.map(([x,y])=>[x*scale,y*scale]);
        const fs=small?31:16.6,pad=small?21:23,elbow=small?280:211;
        const lines=text=>!small?[text]:text==='Dirichlet–Neumann'?['Dirichlet–','Neumann']:text.split(' ');
        const labels=[];
        for(const isLeft of [true,false]){
          const side=index.filter(e=>left.has(e.module)===isLeft).map(e=>{
            const [x,y]=nodes[e.i];return {...e,x,y}
          }).sort((a,b)=>a.y-b.y);
          const shift=small?67:41,gap=small?110:76;
          const yy=side.map((n,j)=>Math.max(shift,Math.min(h-shift,
            .44*n.y+.56*(shift+j*(h-2*shift)/(side.length-1)))));
          for(let j=1;j<yy.length;j++)yy[j]=Math.max(yy[j],yy[j-1]+gap);
          yy[yy.length-1]=Math.min(yy.at(-1),h-shift);
          for(let j=yy.length-2;j>=0;j--)yy[j]=Math.min(yy[j],yy[j+1]-gap);
          side.forEach((e,k)=>{
            const color=nodeColor[e.i],x0=isLeft?elbow:w-elbow,y0=yy[k];
            const tx=isLeft?pad:w-pad;
            const text=lines(e.text);
            c.font=fs+'px Arial';
            const width=Math.max(...text.map(l=>c.measureText(l).width));
            check(text.length<3 && text.join(' ').replace('– ','–')===e.text,'label wrapping');
            check(width<elbow-pad-6,e.text+' exceeds text band, '+width);
            check(y0>fs&&y0<h-fs,'clipped label');
            check(isLeft?e.x>x0:e.x<x0,'branch '+e.text);
            line(c,x0,y0,e.x,e.y,fs*.14,'#fff',.67);
            line(c,x0,y0,e.x,e.y,fs*.053,color,.64);
            dot(c,[x0,y0],fs*.089,color);
            text.forEach((l,j)=>label(c,l,tx,y0+(.34+1.10*(j-(text.length-1)/2))*fs,fs,color,
                isLeft?'left':'right','Arial'));
            labels.push({...e,color,isLeft,x0,y0})
          })
        }
        for(const n of labels){
          const r=fs*(n.module==='DDM.Schur'||n.module==='WindowDN' ? .30 : .196);
          dot(c,[n.x,n.y],r+fs*.072,'#fff');dot(c,[n.x,n.y],r,n.color)
        }
        const located=D.decl.flatMap(([id,m,n,k],i)=>k==='theorem'&&n?[m+':'+i]:[]);
        const members=new Set(tips.map(l=>l.m+':'+l.i));
        check(members.size===tips.length&&members.size===located.length&&located.every(t=>members.has(t)),'theorem coverage');
        const links=new Set(D.deps.map(([a,b])=>[D.decl[a][1],D.decl[b][1]])
          .filter(([a,b])=>a!==b).map(([a,b])=>a+'>'+b));
        check(arcs.length===links.size&&arcs.every(e=>links.delete(e.a+'>'+e.b)),'module edges');
        check(nodes.length===M.length&&new Set(M.map(n=>n.m)).size===nodes.length,'unique modules');
        check(labels.length===18&&new Set(labels.map(n=>n.i)).size===18,'labels');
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
          return {w,h,paths}
        }
        return {data:view.toDataURL().split(',')[1],stats:{modules:nodes.length,edges:arcs.length,
          theorems:members.size,roots:roots.length,labels:labels.length,margin,dimensions:[view.width,view.height]}}
      },{small:mobile,vector});
      if(vector){
        process.stdout.write(JSON.stringify(result));
        return
      }
      const output=path.resolve('../assets/readme',mobile?'proof-graph-mobile.png':'proof-graph.png');
      // A fixed-size palette keeps the static images small enough for a repository page.
      await sharp(Buffer.from(result.data,'base64')).removeAlpha()
        .png({palette:true,dither:0,compressionLevel:9,effort:5}).toFile(output);
      console.log(path.basename(output),result.stats)
    }
  }finally{await browser.close()}
}
render().catch(e=>{console.error(e);process.exitCode=1});
