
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
// Exact sine trajectory on a shrinking-overlap rectangle. Numbers shown are illustrative floats.
function stopStudy(){
 start('界面变化小，能停了吗？','07 / Alternating Schwarz',[[2,'子域'],['π','矩形高度']]);
 controls.innerHTML=btn('薄重叠 · 误判','earlyStop')+btn('加宽重叠','wideStop')+btn('达到精度','passStop');
 canvas.innerHTML='<div class="controls"><label>重叠半宽 d<b id="dValue"></b><input id="logD" type="range" min="-6" max="-0.3" step=".01" value="-5"></label>'+
  '<label>整轮下标 n<b id="nValue"></b><input id="rounds" type="range" min="0" max="30" step="1" value="5"></label></div>'+
  '<div class="chart" id="stopChart"></div><div id="stopStats"></div>';
 caption.textContent='齐次外边值 · 初始迹 sin y · 顺序传值 · 实数定理的浮点演示';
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
  let chart=label(88,20,'● 当前真实误差','#ae441e')+label(310,20,'● 相邻两轮变化','#12695f')+label(742,20,'虚线为容差','gray','end');
  for(let i=0;i<=6;i++)chart+=line(x(0),42+38*i,x(30),42+38*i,i===4?'#69767e':'#e1e9e9',i===4?'6 4':'')+label(76,48+38*i,i===6?'≤ 1e−6':i?'1e−'+i:'1','#476273','end');
  for(let j=0;j<=30;j+=5)chart+=label(x(j),300,j,'#476273','middle');
  chart+=line(x(n),37,x(n),270,'#677889','3 4')+series(1,'#ae441e')+series(1-R,'#12695f')+label(415,329,'整轮下标 n','#476273','middle');
  $('stopChart').innerHTML='<svg role="img" aria-label="第零至三十轮的真实误差和相邻变化量对数图" viewBox="0 0 800 340">'+chart+'</svg>';
  $('stopStats').innerHTML=stat('整条界面最大变化 Dₙ',D)+stat('当前最大误差 Eₙ',E)+stat('可证明上界 Dₙ / (1 − q)',bound);
  const title=ok?'可以停机':D<=tol&&E>tol?'只看变化量会误停':E<=tol?'误差已达标，上界仍偏大':'还未达到目标';
  panel.innerHTML='<span class="pill">目标误差 ≤ 0.0001</span><h2 class="'+(ok?'on':'warn')+'">'+title+'</h2>'+
   '<p>当前的几何因子 q ≈ '+fmt(q)+'。要保证两块上的误差都达标，整条传值线的变化量不超过 <b>'+fmt((1-q)*tol)+'</b> 就足够了。超过这个界时，单靠这个判据无法下结论。</p>'+
   '<div class="formula">q = ((1−d)/(1+d))²\nr = sinh(1−d)/sinh(1+d)\nEₙ = (r²)ⁿ\nDₙ = Eₙ (1−r²)</div>'+
   '<p>宽 2 的矩形在 x = 1 ± d 处分成两块，重叠宽度为 2d。真解为零，正弦初迹在 y = π/2 取到最大误差。换成一般初值时仍可使用上界，精确误差公式仅适用此例。</p>'+
   '<p>当 d 趋于零，若希望对初始界面误差不超过 1 的全部数据统一收敛，必须且只需 n d 趋于正无穷。</p>'+
   '<h3>查看完整命题与证明</h3>'+['Rectangle.end_to_end','Stopping.accept','Thin.false_stop','Budget.uniform_iff'].map(s=>related('DDM.'+s)).join('');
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
