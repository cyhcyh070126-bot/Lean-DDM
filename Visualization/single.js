// One set of module anchors for the poster, vector PDF and full-turn camera.
// Author the camera in poster coordinates so the first frame matches the PDF.
const single=(()=>{
  const check=(ok,why)=>{if(!ok)throw Error(why)};
  let depth;
  function buildDepth(){
    const z=new Map(),g=volume.geometry('dendrite');
    // Bound each point's radius over 360 degrees without moving it in the front view.
    function place(p,v){
      const room=Math.sqrt(Math.max(0,310**2-((p[0]-492)*.974)**2));
      z.set(p,room?room*Math.tanh(1.78*v[2]/room):0)
    }
    M.forEach((n,i)=>place(n.p,g.points[i]));
    [...arcs,...tips].forEach((e,i)=>{
      const l=g.paths[i];
      if(i<arcs.length)check(e.a===l.a&&e.b===l.b,'edge mismatch');
      else{
        check(e.i===l.member&&e.m===l.a,'theorem mismatch');
        place(e.point,l.q)
      }
      place(e.c1,l.c1);place(e.c2,l.c2)
    });
    return z
  }
  // Project the requested heights onto a stack of non-overlapping labels.
  // Subtracting the row spacing reduces this to isotonic regression. Pool
  // adjacent conflicts so both captions yield, keeping the same reading order.
  function fitColumn(target,h,small){
    const gap=small?116:49,pad=small?83:32,limit=h-pad-gap*(target.length-1);
    const blocks=[];
    target.forEach((y,i)=>{
      blocks.push({sum:y-i*gap,n:1});
      while(blocks.length>1){
        const a=blocks.at(-2),b=blocks.at(-1);
        if(a.sum/a.n<=b.sum/b.n)break;
        a.sum+=b.sum;a.n+=b.n;blocks.pop()
      }
    });
    const rows=[];
    for(const {sum,n} of blocks){
      const y=Math.min(limit,Math.max(pad,sum/n));
      for(let i=0;i<n;i++)rows.push(y+gap*rows.length)
    }
    return rows
  }
  function paintScene(c,small,turn,draw=true){
    turn%=1;
    const w=1080,h=small?1980:864;
    const sx=small ? .797 : .948,sy=small?1.49:.828;
    const front=([x,y])=>[w/2+(x-492)*sx,h/2+(y-503)*sy];
    const theta=turn*TAU,ca=cos(theta),sa=sin(theta),tilt=.16*sin(theta*2)+.055*(1-ca);
    const ct=cos(tilt),st=sin(tilt);
    if(turn&&!depth)depth=buildDepth();
    const project=turn===0?front:p=>{
      const x=(p[0]-492)*.974,y=(p[1]-503)*.828,z=depth.get(p);
      return [w/2+(x*ca+z*sa)*(sx/.974),h/2+(y*ct+(x*sa-z*ca)*st)*(sy/.828)]
    };
    let nodes;
    if(draw){
      const scale=small?1.42:.92;
      c.save();c.scale(scale,scale);
      const {pts}=paint(c,p=>project(p).map(x=>x/scale),MAX,-1,-1,0,0);
      c.restore();
      nodes=pts.map(([x,y])=>[x*scale,y*scale])
    }else nodes=M.map(n=>project(n.p));
    const additional=[
      ['ReactionData','Reaction data','condition_exact'],
      ['GameOptimal','Adaptive probes','adaptive_width'],
      ['GameEnergy','Energy recovery','adaptive_energy'],
      ['MomentumPlan','Heavy ball','implements'],
      ['Ref.OptimalCut','Optimal cut','optimal'],
      ['Ref.ForceLoop','Error threshold','ForcePath.ordered_iff'],
      ['Ref.DualPrimal','BDDC weights','spectral_obstruction'],
      ['Ref.ColumnCut','Nonlinear cuts','grounded_cut'],
      ['Ref.RestrictedNewton','Newton step','newton_steps'],
      ['Ref.HSchwarz','Weighted Schwarz','full'],
      ['Ref.PoissonFour','Parallel RAS','one_step'],
      ['Ref.UnpairedRobin','Robin mismatch','optimal'],
      ['Ref.ProbeCaps','Probe coverage','exact_iff']
    ].map(([module,text,lemma])=>{
      const i=M.findIndex(n=>n.m===module);
      const names=D.decl.filter(([id,m,line,kind])=>m===i&&line&&kind==='theorem'&&id.endsWith('.'+lemma));
      check(i>=0&&names.length===1,'Unresolved label '+text);
      return {module,text,i,theorem:names[0][0]}
    });
    const index=[...pairView.entries.flat(),...additional];
    // Keep each callout on the same side throughout the orbit. Both columns
    // are ordered by the projected height of their anchors in the front view.
    const left=new Set([
      'HybridSolve', 'Ref.ForceLoop', 'GameOptimal', 'Ref.HSchwarz', 'DDM.Robin',
      'Ref.ProbeCaps', 'Ref.OptimalCut', 'ReactionData', 'DDM.Stable', 'DDM.Maximum',
      'DDM.Poisson', 'DDM.Thin', 'Ref.UnpairedRobin', 'DDM.XZ', 'DDM.SharpDN'
    ]);
    // At a 324 px image width, two 12.9 px lines fit in each 34.8 px row.
    const fs=small?43:21.3,pad=small?16:10,elbow=small?280:211;
    const lines=text=>!small?[text]:text==='Dirichlet–Neumann'?['Dirichlet–','Neumann']:text.split(' ');
    const labels=[];
    for(const isLeft of [true,false]){
      const side=index.filter(e=>left.has(e.module)===isLeft).map(e=>{
        const y=front(M[e.i].p)[1];return {...e,y}
      }).sort((a,b)=>a.y-b.y);
      const shift=small?90:41,gap=small?118:(isLeft?54:51);
      const yy=side.map((n,j)=>Math.max(shift,Math.min(h-shift,
        .44*n.y+.56*(shift+j*(h-2*shift)/(side.length-1)))));
      for(let j=1;j<yy.length;j++)yy[j]=Math.max(yy[j],yy[j-1]+gap);
      yy[yy.length-1]=Math.min(yy.at(-1),h-shift);
      for(let j=yy.length-2;j>=0;j--)yy[j]=Math.min(yy[j],yy[j+1]-gap);
      // Retain the poster offsets in the front view. Elsewhere track each
      // module's projected vertical displacement before resolving collisions.
      const heights=turn===0?yy:fitColumn(
        side.map((e,k)=>small ? yy[k]+.62*(nodes[e.i][1]-e.y) : yy[k]+nodes[e.i][1]-e.y),h,small);
      side.forEach((e,k)=>{
        e={...e,x:nodes[e.i][0],y:nodes[e.i][1]};
        const color=nodeColor[e.i],x0=isLeft?elbow:w-elbow,y0=heights[k];
        const tx=isLeft?pad:w-pad;
        const text=lines(e.text);
        c.font=fs+'px Times New Roman';
        const width=Math.max(...text.map(l=>c.measureText(l).width));
        check(text.length<3 && text.join(' ').replace('– ','–')===e.text,'label wrapping');
        check(width<elbow-pad-6,e.text+' exceeds text band, '+width);
        check(y0>fs&&y0<h-fs,'clipped label');
        check(isLeft?e.x>x0:e.x<x0,'branch '+e.text);
        if(draw){
          line(c,x0,y0,e.x,e.y,fs*.11,'#fff',.68);
          line(c,x0,y0,e.x,e.y,fs*.043,color,.73);
          dot(c,[x0,y0],fs*.089,color);
          text.forEach((l,j)=>label(c,l,tx,y0+(.34+1.10*(j-(text.length-1)/2))*fs,fs,color,
              isLeft?'left':'right','Times New Roman'));
        }
        labels.push({...e,color,isLeft,x0,y0})
      })
    }
    if(draw)for(const n of labels){
      const r=fs*(n.module==='DDM.Schur'||n.module==='WindowDN' ? .30 : .196);
      dot(c,[n.x,n.y],r+fs*.052,'#fff');dot(c,[n.x,n.y],r,n.color)
    }
    return {nodes,labels,elbow,project}
  }
  function frame(cv,turn,small=false,draw=true){
    const c=cv.getContext('2d'),s=cv.width/1080;
    c.save();c.scale(s,s);
    if(draw)bg(c,1080,small?1980:864);
    const data=paintScene(c,small,turn,draw);
    c.restore();
    return data
  }
  return {frame,paintScene}
})();
