
function traceStudy(){
 const d=DATA.experiment, data=d.traces, style={
   'FE-FE':['#205b96','FE–FE',''], 'FE-NO':['#c64b2a','直接代理',''],
   guarded:['#087569','逐步验收','6 5'],cached:['#714497','缓存增量','2 4']};
 const label={residual:'真实相对残差',displacement:'相对位移误差',increment:'归一化增量',energy:'相对能量平方范数'};
 start('二维界面实验','06 / P1 finite elements & learned trace',[[7,'界面自由度'],[d.train_samples,'训练样本'],[d.held_out_samples,'留出样本']]);
 controls.innerHTML=btn('← 一维试算','scalar')+'<select id="measure" aria-label="对比量">'+Object.keys(label).map(k=>option(k,label[k])).join('')+'</select>';
 $('scalar').onclick=()=>{mode='demo';draw();};
 function chart(){
   const metric=$('measure').value;
   const kmax=Math.max(...Object.values(data).map(l=>l.length))-1;
   const floor=metric==='energy'?-22:metric==='increment'?-17:-12;
   const X=k=>86+k*790/kmax, Y=v=>48+Math.log10(Math.max(v,10**floor))*397/floor;
   let str='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 914 522" role="img" aria-label="四种算法的逐步指标">';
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
   str+='<text x="481" y="510" font-size="17" text-anchor="middle">界面迭代次数</text></svg>';
   canvas.innerHTML='<div class="terms">'+Object.values(style).map(([c,t])=>'<span style="color:'+c+'">● '+t+'</span>').join(' &nbsp; ')+'</div><div style="height:calc(100% - 36px)">'+str+'</div>';
   const fmt=v=>v.toExponential(3);
   panel.innerHTML='<span class="pill">P1 · 固定网格</span><h2>'+label[metric]+'</h2><p>两侧各 128 个线性三角形，左侧用分支与主干网络预测凝聚反力。留出集相对误差 '+(100*d.test_relative_frobenius_error).toFixed(2)+'%。</p>'+
     join(Object.entries(data).map(([id,t])=>'<div class="stat"><span style="color:'+style[id][0]+'">'+style[id][1]+' · '+(t.length-1)+' 步</span><b>'+fmt(t.at(-1)[metric])+'</b></div>'))+
     '<h3>为何增量会误导</h3><p>直接代理在第 32 步几乎停止变化，但真实残差仍为 1.44%。逐步验收回退了 13 次。缓存版刷新 8 次，另 8 次使用代理增量。</p>'+
     '<h3>读图限制</h3><p>各方法在真实相对残差 ≤ 10⁻¹⁰ 或 32 步时停止。每步都计算参考残差用于记录和终止。曲线重合的地方可按最后一步数值区分。浮点估计未做区间认证，本实验没有测速。</p>'+
     related('DDM.Refresh.cached_limit')+related('DDM.MatrixEnergy.closed_loop')+related('DDM.Sensitivity.no_local_contraction');
   caption.innerHTML='<span>纵轴为对数刻度 · 空心点表示从本轮开始回退或刷新 · 下限 1e'+floor+'</span>'+btn('导出 SVG','saveChart');
   $('saveChart').onclick=()=>save(new XMLSerializer().serializeToString(canvas.querySelector('svg')),'image/svg+xml','Lean-DDM-'+metric+'.svg');
 }
 $('measure').onchange=chart;chart();
}

function demo(){
 start('同一根杆，两种误判','05 / Interface experiment',[[3,'刚度 D'],[1,'刚度 N'],['¼','真实位移']]);
 controls.innerHTML=btn('二维训练结果 →','study')+btn('精确一步','exact')+btn('停在错误位置','offset')+btn('误差翻倍','unstable')+btn('边界振荡','edge');
 const slider=(key,label,min,max,step)=>'<label for="'+key+'">'+label+'<b id="'+key+'Val"></b><input id="'+key+'" type="range" min="'+min+'" max="'+max+'" step="'+step+'"></label>';
 canvas.innerHTML='<div class="controls">'+slider('w','松弛系数 ω',0,.65,.01)+slider('s','误差斜率 s',-6,9,.25)+slider('b','常偏差 β',-.4,.4,.01)+slider('x','初始位移',-.5,.75,.01)+'</div><div class="chart" id="chart"></div>';
 function run(){
  const [w,s,b,x0]=['w','s','b','x'].map(key=>{let v=Number($(key).value);$(key+'Val').textContent=v.toFixed(2);return v;});
  const q=1-w*(4+s),gain=Math.abs(1-4*w)+w*Math.abs(s),num=v=>Math.abs(v)<1e-10?'0':Number(v.toPrecision(5)).toString();
  const y=[x0];for(let k=0;k<8;k++){const x=y[k];y.push(x-w*(4*x-1+s*(x-.25)+b));}
  const hi=Math.max(.32,...y),lo=Math.min(0,...y),Y=v=>35+(hi-v)*230/(hi-lo);
  let paths='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 780 345" role="img" aria-label="前八步位移与参考解">';
  for(let k=0;k<=4;k++){
   const v=lo+k*(hi-lo)/4;
   paths+='<path d="M96 '+Y(v)+'H750" stroke="#dce4e5"/><text x="86" y="'+(Y(v)+5)+'" text-anchor="end" fill="#526775" font-size="15">'+num(v)+'</text>';
  }
  paths+='<path d="M96 '+Y(.25)+'H750" stroke="#137d70" stroke-width="2" stroke-dasharray="7 4"/><path fill="none" stroke="#cf582f" stroke-width="3" d="M'+y.map((v,i)=>(100+i*80)+' '+Y(v)).join(' L')+'"/>';
  y.forEach((v,i)=>{let x=100+i*80;paths+='<circle cx="'+x+'" cy="'+Y(v)+'" r="5" fill="#cf582f" stroke="white"><title>x'+i+' = '+num(v)+'</title></circle><text x="'+x+'" y="300" text-anchor="middle" font-size="16">'+i+'</text>';});
  $('chart').innerHTML=paths+'<text x="421" y="334" text-anchor="middle" fill="#556c79">迭代次数</text></svg>';
  const row=(label,v)=>'<div class="stat">'+label+'<b>'+num(v)+'</b></div>';
  const state=Math.abs(q)<1-1e-10?(Math.abs(b)<1e-10?'收敛到真解':'收敛到有偏固定点'):Math.abs(q)>1+1e-10?'误差可能放大':'处在临界值';
  panel.innerHTML='<span class="tag">标量合成代理 · 浮点演示</span><h2>'+state+'</h2><p>令 b(x) = s(x−¼)+β，真实反力 F(x) = 4x−1。</p>'+
   '<div class="formula">x⁺ = x − ω[F(x) + b(x)]</div>'+row('实际误差因子 q',q)+row('斜率类最坏因子',gain)+row('第 8 步位移',y[8])+row('最后一步增量',Math.abs(y[8]-y[7]))+row('真实残差绝对值',Math.abs(4*y[8]-1))+row('真实位移误差',Math.abs(y[8]-.25))+
   '<h3>观察哪一个量</h3><p>增量接近零只能说明更新很小。这里准确的位移误差是 |F(x)| / 4。若初值恰在固定点，即便映射不收缩也可保持不动。</p>'+
   related('FEMNO.bias_example')+related('FEMNO.slope_example')+related('DDM.Coupling.dn_worst');
 }
 function preset(w,s,b){$('w').value=w;$('s').value=s;$('b').value=b;$('x').value=0;run();}
 $('study').onclick=()=>{mode='trace';draw();};
 $('exact').onclick=()=>preset(.25,0,0);$('offset').onclick=()=>preset(.25,0,.2);
 $('edge').onclick=()=>preset(.5,0,0);$('unstable').onclick=()=>preset(.25,8,0);
 for(const key of ['w','s','b','x'])$(key).oninput=run;
 preset(.25,0,.2);
 caption.innerHTML='<span style="color:#b54721">● 迭代位移</span><span style="color:#167869">┄ 真解 0.25</span><span>每次调节后自动重算 8 步</span>';
}
function draw(){
 document.querySelectorAll('nav button').forEach(b=>{b.classList.toggle('active',(b.dataset.mode===mode||(mode==='trace'&&b.dataset.mode==='demo')));b.setAttribute('aria-pressed',String((b.dataset.mode===mode||(mode==='trace'&&b.dataset.mode==='demo'))));});
 reset();({proof,tree,concept,classic,refs:bibliography,demo,trace:traceStudy})[mode]();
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
