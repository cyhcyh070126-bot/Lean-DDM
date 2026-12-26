// Compare exported SVG geometry with all projected theorem records in the offline viewer.
// Run from Visualization with the same browser and fonts used by rotation.cjs.
const {chromium} = require('playwright-core');
const fs = require('node:fs');
const path = require('node:path');
const {pathToFileURL} = require('node:url');

(async () => {
  const b = await chromium.launch({headless:true});
  try {
    const p = await b.newPage({reducedMotion:'reduce'});
    await p.goto(pathToFileURL(path.resolve('proof-graph.html')).href);
    for (const small of [false, true]) {
      const name = 'proof-graph'+(small?'-mobile':'')+'.svg';
      const svg = fs.readFileSync(path.resolve('../docs/figures',name),'utf8');
      if (Buffer.byteLength(svg) >= 10*1024*1024) throw Error(name+' exceeds preview budget');
      const summary = await p.evaluate(({small,svg}) => {
        const must = (ok,msg) => { if(!ok) throw Error(msg) };
        const doc = new DOMParser().parseFromString(svg,'image/svg+xml');
        must(!doc.querySelector('parsererror,script,image,foreignObject'),'SVG format');
        const target = document.createElement('canvas');
        target.width=1080; target.height=small?1240:864;
        const labels = [...doc.querySelectorAll('text')];
        const paths = [...doc.querySelectorAll('path')];
        const entries = [...paths,...labels].map(node => {
          const field = node.localName==='text' ? 'y':'d';
          const frames = node.querySelector('animate').getAttribute('values').split(';');
          must(frames.length===41 && frames[0]===frames[40] && frames[0]===node.getAttribute(field),'loop closure');
          return frames;
        });
        const ctx=target.getContext('2d');
        const fs=Number(labels[0].parentNode.getAttribute('font-size'))/10;
        ctx.font='500 '+fs+'px Times New Roman';
        const ordered=new Set(D.links.map(([u,v])=>u+'>'+v));
        must(arcs.length===ordered.size && arcs.every(a=>ordered.delete(a.a+'>'+a.b)),'wrong module pair');
        const tipsById=new Set(tips.map(t=>t.i));
        must(tipsById.size===tips.length && tips.every(t=>D.decl[t.i][1]===t.m && D.decl[t.i][3]==='theorem' && D.decl[t.i][2]>0),'wrong module for theorem');
        const byKind = paths.map(x=>x.getAttribute('data-kind'));
        for(let j=0;j<40;j++) {
          const {project,labels:notes}=single.frame(target,j/40,small,false);
          const bag=new Map();
          const xy=(x,y)=>Math.round(10*x)+' '+Math.round(10*y);
          const pt=a=>xy(...project(a));
          const put=(kind,shape)=>{
            const key=kind+':'+shape;
            bag.set(key,(bag.get(key)||0)+1);
          };
          const dot=(kind,p)=>put(kind,p+'h0');
          for(const m of M) for(const k of ['module','module-halo']) dot(k,pt(m.p));
          for(const a of arcs){
            const edge=pt(M[a.a].p)+'C'+pt(a.c1)+' '+pt(a.c2)+' '+pt(M[a.b].p);
            put(a.spine?'spine':'edge',edge);
            if(a.spine) put('spine-halo',edge);
          }
          for(const t of tips){
            put('theorem',pt(M[t.m].p)+'C'+pt(t.c1)+' '+pt(t.c2)+' '+pt(t.point));
            dot('tip',pt(t.point));
          }
          let n=0;
          for(const note of notes){
            const q=xy(note.x,note.y), start=xy(note.x0,note.y0);
            for(const k of ['leader','leader-halo']) put(k,q+'L'+start);
            dot('anchor',start);
            dot('focus',q); dot('focus-halo',q);
            const lines=small ? note.text.replace('–','– ').split(' ').filter(x=>x) : [note.text];
            const active=small && !note.text.startsWith('Dirichlet') ? note.text.split(' ') : lines;
            for(const [line,part] of active.entries()){
              const val=labels[n], x=Number(val.getAttribute('x'))/10;
              const y=Number(entries[paths.length+n][j])/10;
              const yRef=note.y0+fs*(.335+1.10*(line-(active.length-1)/2));
              must(Math.abs(y-yRef)<.051 && y>fs && y<target.height && val.firstChild.nodeValue===part,'caption '+part);
              must((note.isLeft?x:1080-x)+ctx.measureText(part).width+3 < Math.min(note.x0,1080-note.x0),'caption too wide '+part);
              must(val.getAttribute('text-anchor')===(note.isLeft?'start':'end'),'text anchor');
              n++;
            }
          }
          must(n===labels.length,'caption count');
          for(const [i,kind] of byKind.entries()){
            const curves=entries[i][j].split('M');
            must(curves.shift()==='','path prefix');
            for(const curve of curves){
              let absolute=curve;
              if(curve.includes('c')){
                const [origin,offsets]=curve.split('c');
                const xy=origin.split(' ').map(Number);
                const delta=offsets.match(/-?\d+/g).map(Number);
                must(delta.length===6 && delta.join(' ').replace(/ -/g,'-')===offsets,'relative cubic');
                absolute=origin+'C'+delta.map((d,q)=>d+xy[q%2]).join(' ');
              }
              const k=kind+':'+absolute;
              must(bag.has(k),'unknown geometry '+j+' '+k);
              if(bag.get(k)===1) bag.delete(k);
              else bag.set(k,bag.get(k)-1);
            }
          }
          must(bag.size===0,'missing curves');
        }
        return {poses:40, modules:M.length, theoremTips:tips.length, moduleEdges:arcs.length, textLines:labels.length};
      }, {small,svg});
      console.log(name,summary);
    }
  } finally { await b.close() }
})().catch(e=>{console.error(e);process.exitCode=1});
