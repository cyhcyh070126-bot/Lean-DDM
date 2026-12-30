// Record the final paper frame as editable paths, circles and live text.
const {chromium}=require('playwright-core');
const {pathToFileURL}=require('node:url');
const fs=require('node:fs'),path=require('node:path');

(async()=>{
  const browser=await chromium.launch({headless:true});
  try{
    const page=await browser.newPage();
    await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
    const svg=await page.evaluate(()=>{
      const out=['<svg xmlns="http://www.w3.org/2000/svg" width="980" height="855" viewBox="0 0 980 855" role="img" aria-labelledby="title desc">',
        '<title id="title">Schwarz domain decomposition in Lean 4</title>',
        '<desc id="desc">A dependency graph from Schur condensation to a guarded history search. Large points represent source modules. Each fine twig denotes a theorem belonging to one module.</desc>'];
      const num=x=>Number(x.toFixed(3)),pt=(x,y)=>num(x)+' '+num(y);
      const emit=s=>out.push(s);
      const escape=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
      const stack=[];
      let d,circle;
      const c={
        globalAlpha:1,
        save(){stack.push({n:0,a:this.globalAlpha})},
        restore(){const {n,a}=stack.pop();this.globalAlpha=a;emit('</g>'.repeat(n))},
        transform(s){stack.at(-1).n++;emit('<g transform="'+s+'">')},
        scale(x,y){this.transform('scale('+pt(x,y)+')')},
        translate(x,y){this.transform('translate('+pt(x,y)+')')},
        fillRect(x,y,w,h){emit('<rect width="'+w+'" height="'+h+'" fill="'+this.fillStyle+'"/>')},
        beginPath(){d='';circle=''},
        moveTo(x,y){d+='M'+pt(x,y)},
        lineTo(x,y){d+='L'+pt(x,y)},
        bezierCurveTo(x,y,a,b,p,q){d+='C'+pt(x,y)+' '+pt(a,b)+' '+pt(p,q)},
        arc(x,y,r){circle='<circle cx="'+num(x)+'" cy="'+num(y)+'" r="'+num(r)+'"'},
        shape(){return circle||'<path d="'+d+'"'},
        fill(){emit(this.shape()+' fill="'+this.fillStyle+'" opacity="'+num(this.globalAlpha)+'"/>')},
        stroke(){
          emit(this.shape()+' fill="none" stroke="'+this.strokeStyle+'" stroke-width="'+num(this.lineWidth)+
             '" stroke-linecap="round" opacity="'+num(this.globalAlpha)+'"/>')
        },
        fillText(s,x,y){
          const anchor=this.textAlign==='right'?'end':'start';
          emit('<text x="'+num(x)+'" y="'+num(y)+'" font-family="Times New Roman, Times, serif" font-size="'+
            parseFloat(this.font.split(' ')[1])+'" fill="'+this.fillStyle+'" text-anchor="'+anchor+'">'+escape(s)+'</text>')
        }
      };
      printFrame({width:980,height:855,getContext:()=>c},1,'paper');
      if(stack.length)throw Error('Unbalanced graphics state');
      emit('</svg>');
      return out.join('\n')+'\n'
    });
    require("node:child_process").execFileSync(process.env.PYTHON || "python",["network_sheet.py"],{input:svg});
    await page.setViewportSize({width:980,height:855});
    await page.goto(pathToFileURL(path.resolve('schwarz.svg')).href);
    const stats=await page.evaluate(()=>{
      const labels=[...document.querySelectorAll('text')].map(el=>el.getBBox());
      const bad=labels.filter(p=>p.x<0||p.x+p.width>980||p.y<0||p.y+p.height>855||
        (p.x<500?p.x+p.width>199:p.x<781));
      return [labels.length,bad.length,document.querySelectorAll('path').length];
    });
    const meta=JSON.parse(fs.readFileSync('manifest.json','utf8'));
    const expected=meta.counts.links+meta.spine.length-1+meta.counts.leaves+stats[0];
    if(stats[0]!==17||stats[1]||stats[2]!==expected)throw Error('Vector geometry '+stats);
    if(process.argv[2])await page.screenshot({path:process.argv[2]});
    console.log('Verified',stats[0],'clear labels and',stats[2],'SVG paths.');
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
