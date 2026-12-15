
function traceStudy(){
 const d=DATA.experiment, data=d.traces, style={
   'FE-FE':['#205b96','FE–FE',''], 'FE-NO':['#c64b2a','Direct surrogate',''],
   guarded:['#087569','Guarded','6 5'],cached:['#714497','Cached increments','2 4']};
 const label={residual:'True relative residual',displacement:'Relative displacement error',increment:'Normalized increment',energy:'Relative squared energy norm'};
 start('Interface experiment','06 / P1 finite elements & learned trace',[[7,'Trace DOFs'],[d.train_samples,'Training'],[d.held_out_samples,'Held out']]);
 controls.innerHTML=btn('← Scalar demo','scalar')+'<select id="measure" aria-label="Metric">'+Object.keys(label).map(k=>option(k,label[k])).join('')+'</select>';
 $('scalar').onclick=()=>{mode='demo';draw();};
 function chart(){
   const metric=$('measure').value;
   const kmax=Math.max(...Object.values(data).map(l=>l.length))-1;
   const floor=metric==='energy'?-22:metric==='increment'?-17:-12;
   const X=k=>86+k*790/kmax, Y=v=>48+Math.log10(Math.max(v,10**floor))*397/floor;
   let str='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 914 522" role="img" aria-label="Four iteration histories">';
   for(let p=0;p>=floor;p-=(floor< -13?3:2)){
     const y=Y(10**p);
     str+='<path d="M86 '+y+'H876" stroke="#dbe4e6"/><text x="76" y="'+(y+5)+'" text-anchor="end" font-size="16" fill="#516777">1e'+p+'</text>';
   }
   for(let k=0;k<=kmax;k+=4)str+='<text x="'+X(k)+'" y="472" fill="#516777" font-size="16" text-anchor="middle">'+k+'</text>';
   for(const [id,t] of Object.entries(data)){
     const seq=t.filter(row=>row[metric]!=null),[color,name,dash]=style[id];
     str+='<path d="M'+seq.map(row=>X(row.k)+' '+Y(row[metric])).join(' L')+'" fill="none" stroke="'+color+'" stroke-width="3" stroke-dasharray="'+dash+'"/>';
     for(let row of seq){
       const x=X(row.k),y=Y(row[metric]),fill=row.action==='refresh'||row.action==='fallback'?'white':color;
       str+='<circle cx="'+x+'" cy="'+y+'" r="4.2" stroke="'+color+'" stroke-width="2" fill="'+fill+'"><title>'+name+' · k='+row.k+' · '+row[metric].toExponential(4)+'</title></circle>';
     }
   }
   str+='<text x="481" y="510" font-size="17" text-anchor="middle">Interface iteration</text></svg>';
   canvas.innerHTML='<div class="terms">'+Object.values(style).map(([c,t])=>'<span style="color:'+c+'">● '+t+'</span>').join(' &nbsp; ')+'</div><div style="height:calc(100% - 36px)">'+str+'</div>';
   const fmt=v=>v.toExponential(3);
   panel.innerHTML='<span class="pill">P1 · Fixed mesh</span><h2>'+label[metric]+'</h2><p>Each side has 128 linear triangles. A branch–trunk network predicts the condensed left reaction. Relative test error '+(100*d.test_relative_frobenius_error).toFixed(2)+'%.</p>'+
     join(Object.entries(data).map(([id,t])=>'<div class="stat"><span style="color:'+style[id][0]+'">'+style[id][1]+' · '+(t.length-1)+' steps</span><b>'+fmt(t.at(-1)[metric])+'</b></div>'))+
     '<h3>When the update becomes misleading</h3><p>The direct surrogate nearly stalls at step 32, but its true residual is 1.44%. The guarded run falls back 13 times. The cache refreshes 8 times and uses 8 surrogate increments.</p>'+
     '<h3>Reading the curves</h3><p>Runs stop at relative residual ≤ 10⁻¹⁰ or 32 steps. The true residual is evaluated at every step. Check the final values where curves coincide. Floating-point results carry no interval guarantee or timing claim.</p>'+
     related('DDM.Refresh.cached_limit')+related('DDM.MatrixEnergy.closed_loop')+related('DDM.Sensitivity.no_local_contraction');
   caption.innerHTML='<span>Log scale · Hollow markers indicate fallback or refresh · Floor 1e'+floor+'</span>'+btn('Export SVG','saveChart');
   $('saveChart').onclick=()=>save(new XMLSerializer().serializeToString(canvas.querySelector('svg')),'image/svg+xml','Lean-DDM-'+metric+'.svg');
 }
 $('measure').onchange=chart;chart();
}

function demo(){
 start('Two failure modes on a bar','05 / Interface experiment',[[3,'Stiffness D'],[1,'Stiffness N'],['¼','Exact trace']]);
 controls.innerHTML=btn('Trained 2D case →','study')+btn('Exact step','exact')+btn('Biased root','offset')+btn('Error doubles','unstable')+btn('Oscillation','edge');
 const slider=(key,label,min,max,step)=>'<label for="'+key+'">'+label+'<b id="'+key+'Val"></b><input id="'+key+'" type="range" min="'+min+'" max="'+max+'" step="'+step+'"></label>';
 canvas.innerHTML='<div class="controls">'+slider('w','Relaxation ω',0,.65,.01)+slider('s','Bias slope s',-6,9,.25)+slider('b','Bias offset β',-.4,.4,.01)+slider('x','Initial trace',-.5,.75,.01)+'</div><div class="chart" id="chart"></div>';
 function run(){
  const [w,s,b,x0]=['w','s','b','x'].map(key=>{let v=Number($(key).value);$(key+'Val').textContent=v.toFixed(2);return v;});
  const q=1-w*(4+s),gain=Math.abs(1-4*w)+w*Math.abs(s),num=v=>Math.abs(v)<1e-10?'0':Number(v.toPrecision(5)).toString();
  const y=[x0];for(let k=0;k<8;k++){const x=y[k];y.push(x-w*(4*x-1+s*(x-.25)+b));}
  const hi=Math.max(.32,...y),lo=Math.min(0,...y),Y=v=>35+(hi-v)*230/(hi-lo);
  let paths='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 780 345" role="img" aria-label="First eight steps and reference solution">';
  for(let k=0;k<=4;k++){
   const v=lo+k*(hi-lo)/4;
   paths+='<path d="M96 '+Y(v)+'H750" stroke="#dce4e5"/><text x="86" y="'+(Y(v)+5)+'" text-anchor="end" fill="#526775" font-size="15">'+num(v)+'</text>';
  }
  paths+='<path d="M96 '+Y(.25)+'H750" stroke="#137d70" stroke-width="2" stroke-dasharray="7 4"/><path fill="none" stroke="#cf582f" stroke-width="3" d="M'+y.map((v,i)=>(100+i*80)+' '+Y(v)).join(' L')+'"/>';
  y.forEach((v,i)=>{let x=100+i*80;paths+='<circle cx="'+x+'" cy="'+Y(v)+'" r="5" fill="#cf582f" stroke="white"><title>x'+i+' = '+num(v)+'</title></circle><text x="'+x+'" y="300" text-anchor="middle" font-size="16">'+i+'</text>';});
  $('chart').innerHTML=paths+'<text x="421" y="334" text-anchor="middle" fill="#556c79">Iteration</text></svg>';
  const row=(label,v)=>'<div class="stat">'+label+'<b>'+num(v)+'</b></div>';
  const state=Math.abs(q)<1-1e-10?(Math.abs(b)<1e-10?'Converges to the true solution':'Converges to a biased fixed point'):Math.abs(q)>1+1e-10?'Error can grow':'Critical threshold';
  panel.innerHTML='<span class="tag">Synthetic bar · Floating-point example</span><h2>'+state+'</h2><p>Let b(x) = s(x−¼)+β. The true reaction is F(x) = 4x−1.</p>'+
   '<div class="formula">x⁺ = x − ω[F(x) + b(x)]</div>'+row('Actual error factor q',q)+row('Worst slope factor',gain)+row('Step 8 displacement',y[8])+row('Last update',Math.abs(y[8]-y[7]))+row('Absolute true residual',Math.abs(4*y[8]-1))+row('True displacement error',Math.abs(y[8]-.25))+
   '<h3>Which quantity matters?</h3><p>A tiny update measures movement. The actual displacement error here is |F(x)| / 4.A fixed initial point can remain stationary even without contraction.</p>'+
   related('FEMNO.bias_example')+related('FEMNO.slope_example')+related('DDM.Coupling.dn_worst');
 }
 function preset(w,s,b){$('w').value=w;$('s').value=s;$('b').value=b;$('x').value=0;run();}
 $('study').onclick=()=>{mode='trace';draw();};
 $('exact').onclick=()=>preset(.25,0,0);$('offset').onclick=()=>preset(.25,0,.2);
 $('edge').onclick=()=>preset(.5,0,0);$('unstable').onclick=()=>preset(.25,8,0);
 for(const key of ['w','s','b','x'])$(key).oninput=run;
 preset(.25,0,.2);
 caption.innerHTML='<span style="color:#b54721">● Trace</span><span style="color:#167869">┄ True solution 0.25</span><span>Eight updates per run</span>';
}
// Exact sine trajectory on a shrinking-overlap rectangle. Numbers shown are illustrative floats.
function stopStudy(){
 start('Can we stop yet?','07 / Alternating Schwarz',[[2,'Subdomains'],['π','Height']]);
 controls.innerHTML=btn('Thin overlap · False stop','earlyStop')+btn('Widen overlap','wideStop')+btn('Meet tolerance','passStop');
 canvas.innerHTML='<div class="controls"><label>Overlap half-width d<b id="dValue"></b><input id="logD" type="range" min="-6" max="-0.3" step=".01" value="-5"></label>'+
  '<label>Sweep index n<b id="nValue"></b><input id="rounds" type="range" min="0" max="30" step="1" value="5"></label></div>'+
  '<div class="chart" id="stopChart"></div><div id="stopStats"></div>';
 caption.textContent='Zero exterior data · Initial trace sin y · Sequential transfer · Floating-point evaluation';
 const fmt=v=>v<.0001?v.toExponential(4):Number(v.toPrecision(6)).toString();
 const stat=(s,v)=>'<div class="stat">'+s+'<b>'+fmt(v)+'</b></div>';
 const update=()=>{
  const d=10**Number($('logD').value),n=Number($('rounds').value),tol=1e-4;
  const R=(Math.sinh(1-d)/Math.sinh(1+d))**2,q=((1-d)/(1+d))**2;
  const E=R**n,D=E*(1-R),bound=D/(1-q),ok=bound<=tol;
  $('dValue').textContent=fmt(d);$('nValue').textContent=n;
  const x=j=>88+21.8*j, y=t=>42-38*Math.max(-6,Math.log10(t));
  const label=(u,v,s,c='#476273',a='start')=>'<text x="'+u+'" y="'+v+'" font-size="17" fill="'+c+'" text-anchor="'+a+'">'+s+'</text>';
  const line=(a,b,c,e,k,dash='')=>'<line x1="'+a+'" y1="'+b+'" x2="'+c+'" y2="'+e+'" stroke="'+k+'" stroke-dasharray="'+dash+'"/>';
  const series=(amp,color)=>'<polyline points="'+Array.from({length:31},(_,j)=>x(j)+','+y(amp*R**j)).join(' ')+'" stroke="'+color+'" stroke-width="3.5" fill="none"/>'+
    '<circle cx="'+x(n)+'" cy="'+y(amp*E)+'" r="6" stroke="white" stroke-width="1.5" fill="'+color+'"/>';
  let chart=label(88,20,'● Actual error','#ae441e')+label(310,20,'● Update size','#12695f')+label(742,20,'Dashed line = tolerance','gray','end');
  for(let i=0;i<=6;i++)chart+=line(x(0),42+38*i,x(30),42+38*i,i===4?'#69767e':'#e1e9e9',i===4?'6 4':'')+label(76,48+38*i,i===6?'≤ 1e−6':i?'1e−'+i:'1','#476273','end');
  for(let j=0;j<=30;j+=5)chart+=label(x(j),300,j,'#476273','middle');
  chart+=line(x(n),37,x(n),270,'#677889','3 4')+series(1,'#ae441e')+series(1-R,'#12695f')+label(415,329,'Sweep index n','#476273','middle');
  $('stopChart').innerHTML='<svg role="img" aria-label="Logarithmic error and update from sweep 0 to 30" viewBox="0 0 800 340">'+chart+'</svg>';
  $('stopStats').innerHTML=stat('Largest interface change Dₙ',D)+stat('Current maximum error Eₙ',E)+stat('Certified upper bound Dₙ / (1 − q)',bound);
  const title=ok?'Safe to stop':D<=tol&&E>tol?'The update alone would stop too early':E<=tol?'Accurate, but the bound is conservative':'Tolerance not reached';
  panel.innerHTML='<span class="pill">Target error ≤ 0.0001</span><h2 class="'+(ok?'on':'warn')+'">'+title+'</h2>'+
   '<p>Geometric factor q ≈ '+fmt(q)+'.Both fields meet the target if the maximum change over the full interface is at most <b>'+fmt((1-q)*tol)+'</b> . Above that value this test is inconclusive.</p>'+
   '<div class="formula">q = ((1−d)/(1+d))²\nr = sinh(1−d)/sinh(1+d)\nEₙ = (r²)ⁿ\nDₙ = Eₙ (1−r²)</div>'+
   '<p>A rectangle of width 2 splits at x = 1 ± d, with overlap 2d. The exact solution vanishes. The sine trace attains its largest error at y = π/2. The bound holds for general data. The exact error formula here uses this mode.</p>'+
   '<p>As d tends to zero, convergence uniformly over all initial errors bounded by 1 holds exactly when n d tends to infinity.</p>'+
   '<h3>Theorems and proofs</h3>'+['Rectangle.end_to_end','Stopping.accept','Thin.false_stop','Budget.uniform_iff'].map(s=>related('DDM.'+s)).join('');
 };
 $('logD').oninput=$('rounds').oninput=update;
 for(const [id,z,n] of [['earlyStop',-5,5],['wideStop',-.7,5],['passStop',-.7,12]])
  $(id).onclick=()=>{$('logD').value=z;$('rounds').value=n;update();};
 update();panel.scrollTop=0;
}

function draw(){
 document.querySelectorAll('nav button').forEach(b=>{b.classList.toggle('active',(b.dataset.mode===mode||(mode==='trace'&&b.dataset.mode==='demo')));b.setAttribute('aria-pressed',String((b.dataset.mode===mode||(mode==='trace'&&b.dataset.mode==='demo'))));});
 reset();({proof,tree,concept,classic,refs:bibliography,demo,stop:stopStudy,trace:traceStudy})[mode]();
}
document.addEventListener('click',e=>{
 const a=e.target.closest('[data-mode],[data-id],[data-paper]');
 if(a?.dataset.mode){mode=a.dataset.mode;draw();}
 else if(a?.dataset.id)select(a.dataset.id,true);
 else if(a?.dataset.paper){paperInfo(a.dataset.paper);if(innerWidth<=880)panel.scrollIntoView({block:'start'});}
 if(!e.target.closest('.find')&&$('hits'))$('hits').innerHTML='';
});
window.addEventListener('pointerup',()=>{drag=null;});
$('stamp').textContent='Lean 4.36.0 · '+commit.slice(0,7);
draw();
