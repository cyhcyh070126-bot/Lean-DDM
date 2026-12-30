// The paired export names different modules on each side of the same proof graph.
// Each callout identifies an exported module and one source-located theorem.
const pairView = (() => {
  const titles = [
    [
      ['HybridSolve', 'Hybrid solvers', 'certified'],
      ['NeuralTrace', 'Neural traces', 'certificate'],
      ['DDM.Stopping', 'Stopping criterion', 'certificate'],
      ['DDM.Dirichlet', 'Dirichlet problem', 'well_posed'],
      ['DDM.Alternating', 'Alternating Schwarz', 'glue'],
      ['DDM.Maximum', 'Maximum principle', 'compare_abs'],
      ['DDM.Stable', 'Additive Schwarz', 'additive_converge'],
      ['DDM.Projection', 'Galerkin method', 'galerkin'],
      ['DDM.Poisson', 'Poisson equation', 'equation']
    ],
    [
      ['WindowDN', 'History search', 'converges'],
      ['DDM.Thin', 'Thin overlap', 'false_stop'],
      ['DDM.Robin', 'Robin transmission', 'round_error'],
      ['VariableSweep', 'Inexact sweeps', 'limit_iff'],
      ['NonlinearLift', 'Nonlinear residual', 'nonlinear_solve'],
      ['DDM.XZ', 'Xu–Zikatanov identity', 'identity'],
      ['MortarWork', 'Mortar transfer', 'work_iff_adjoint'],
      ['DDM.SharpDN', 'Dirichlet–Neumann', 'dirichlet_neumann'],
      ['DDM.Schur', 'Schur complement', 'condensation']
    ]
  ];
  const entries=titles.map(rows=>rows.map(([module,text,lemma])=>{
    const i=M.findIndex(m=>m.m===module);
    const ids=D.decl.filter(([id,m,n,k])=>m===i&&n&&k==='theorem'&&id.endsWith('.'+lemma));
    if(i<0||ids.length!==1)throw Error('Unresolved callout '+module+'.'+lemma);
    return {i,module,text,theorem:ids[0][0]}
  }));
  // Reserve the longest title and a gap before the start of its leader.
  const metrics=document.createElement('canvas').getContext('2d');
  metrics.font='100px Times New Roman';
  const longest=Math.max(...entries.flat().map(e=>metrics.measureText(e.text).width/100));
  // Keep the type still. Only the projected vertices and their leaders move.
  function layout(w,h){
    const tall=h>w;
    return volume.modes.map((key,i)=>{
      const g=volume.geometry(key),left=i===0;
      const cx=w*(tall?(left?.671:.291):(left?.305:.615));
      const cy=h*(tall?(left?.263:.763):.5);
      const span=tall?(left?.555:.554):(left?.248:.374);
      const s=volume.scaleFor(g,span*w,h*(tall?.475:1),false);
      const pad=w*(tall?.017:.010);
      const elbow=w*(tall?.354:.184);
      const size=Math.min(w*(tall?.035:.0188),(elbow-pad)/(longest+.50));
      const start=left?elbow:w-elbow,tx=left?pad:w-pad;
      const rows=entries[i].map((item,j)=>({
        ...item,ink:g.ink[item.i],y:cy+(j-4)*h*(tall?.0485:(left?.102:.091))
      }));
      return {key,g,cx,cy,s,left,size,start,tx,rows}
    })
  }
  function frame(cv,f,paint=true){
    const c=cv.getContext('2d'),w=cv.width,h=cv.height;
    const theta=TAU*f-.21,tilt=.096+.082*sin(theta+.72);
    const pr=volume.camera(theta,tilt),notes=[],views=[];
    if(paint)bg(c,w,h);
    for(const {key,g,cx,cy,s,left,size,start,tx,rows} of layout(w,h)){
      if(paint)views.push(volume.draw(c,key,MAX,theta,tilt,cx,cy,s));
      for(const {i,module,text,theorem,ink,y} of rows){
        const [u,v]=pr(g.points[i]),x1=cx+u*s,y1=cy+v*s;
        c.font=size+'px Times New Roman';
        const width=c.measureText(text).width;
        const box=[left?tx:tx-width,y-size*.57,width,size*1.15];
        notes.push({module,text,theorem,i,key,box,x1,y1,start,y});
        if(paint){
          line(c,start,y,x1,y1,size*.13,'#fff',.46);
          line(c,start,y,x1,y1,size*.058,ink,.68);
          dot(c,[start,y],size*.099,ink);
          dot(c,[x1,y1],size*.251,'#fff');
          dot(c,[x1,y1],size*.184,ink);
          label(c,text,tx,y+size*.34,size,ink,left?'left':'right','Times New Roman',400)
        }
      }
    }
    c.globalAlpha=1;
    return {notes,views}
  }
  return {layout,frame,entries}
})();
