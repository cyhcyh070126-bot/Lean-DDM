function demo(){
 start('同一根杆，两种误判','05 / Interface experiment',[[3,'刚度 D'],[1,'刚度 N'],['¼','真实位移']]);
 controls.innerHTML=btn('精确一步','exact')+btn('停在错误位置','offset')+btn('误差翻倍','unstable')+btn('边界振荡','edge');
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
 $('exact').onclick=()=>preset(.25,0,0);$('offset').onclick=()=>preset(.25,0,.2);
 $('edge').onclick=()=>preset(.5,0,0);$('unstable').onclick=()=>preset(.25,8,0);
 for(const key of ['w','s','b','x'])$(key).oninput=run;
 preset(.25,0,.2);
 caption.innerHTML='<span style="color:#b54721">● 迭代位移</span><span style="color:#167869">┄ 真解 0.25</span><span>每次调节后自动重算 8 步</span>';
}
function draw(){
 document.querySelectorAll('nav button').forEach(b=>{b.classList.toggle('active',b.dataset.mode===mode);b.setAttribute('aria-pressed',String(b.dataset.mode===mode));});
 reset();({proof,tree,concept,refs:bibliography,demo})[mode]();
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
