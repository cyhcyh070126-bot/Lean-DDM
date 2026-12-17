const {chromium}=require('playwright-core'), {pathToFileURL}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),{once}=require('node:events');
(async()=>{
  const b=await chromium.launch({headless:true});
  try{
  const page=await b.newPage({viewport:{width:1440,height:840}});
  page.on('pageerror',e=>{throw e});

  const mode=process.argv[2]||'paper', show=process.argv[3]==='preview';
  const dark=mode.startsWith('dark-'),kind=dark?mode.slice(5):mode;
  const names={pair:'orbit',dendrite:'dendrite-3d',fibers:'fibers-3d',paper:'dendrite',loop:'schwarz',portrait:'vertical',landscape:'horizontal',detail:'detail',travel:'travel'};
  const name=dark?kind:names[kind];
  if(!name||(dark&&!['cinema','portrait'].includes(kind)))throw Error('Unknown film '+mode);
  await page.goto(pathToFileURL(path.resolve('explorer.html')).href+(dark?'?render&dark':'?render'));
  const w=Number(process.argv[4])||(show?1088:kind==='portrait'?dark?1120:1080:kind==='paper'?1960:kind==='loop'?980:1920);
  const ratio=kind==='pair'?.5:kind==='dendrite'?1.25:kind==='portrait'?dark?1440/1120:1.25:kind==='paper'||kind==='loop'?855/980:9/16;
  const h=kind==='loop'||show?Math.round(w*ratio):2*Math.round(w*ratio/2);
  await page.evaluate(([w,h])=>{window.cv=document.createElement('canvas');cv.width=w;cv.height=h},[w,h]);
  const shot=async(t,fmt)=>Buffer.from(await page.evaluate(([t,m,fmt])=>{
    if(m==='pair'){
      const c=cv.getContext('2d'),n=cv.width,h=cv.height;
      bg(c,n,h);
      const angle=TAU*t-.21,tilt=.096+.082*sin(angle+.72);
      for(const [i,key] of volume.modes.entries()){
        const g=volume.geometry(key),a=i?.54:.37;
        const scale=volume.scaleFor(g,n*a,h,false);
        volume.draw(c,key,MAX,angle,tilt,(i?.668:.188)*n,h*.5,scale)
      }
    }else if(volume.modes.includes(m))volume.orbit(window.cv,t,m);else render(window.cv,t,m);return cv.toDataURL('image/'+fmt,['pair','dendrite','fibers'].includes(m)?1:.975).split(',')[1]
  },[t,kind,fmt]),'base64');
  if(show){
    for(const f of process.argv.slice(5).map(Number))fs.writeFileSync(mode+f+'.png',await shot(f,'png'));
    return
  }
  if(kind==='pair'&&process.argv[3]==='webp'){
    const fps=25,frames=250,file='orbit.webp';
    const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe',
      '-framerate',String(fps),'-vcodec','png','-i','-','-c:v','libwebp_anim','-quality','73',
      '-compression_level','4','-loop','0',file],{windowsHide:true,stdio:['pipe','ignore','inherit']});
    const close=once(ff,'close');
    for(let i=0;i<frames;i++){
      if(!ff.stdin.write(await shot(i/frames,'png')))await once(ff.stdin,'drain');
    }
    ff.stdin.end();if((await close)[0]!==0)throw Error('WebP encoding failed');
    console.log('Wrote',file,w,h,frames,fs.statSync(file).size);
    return
  }
  if((kind==='cinema'||kind==='loop'||kind==='pair')&&process.argv[3]==='gif'){
    const pair=kind==='pair',frames=pair?200:192, fps=pair?20:8, file=pair?'orbit.gif':dark?'proof.gif':'schwarz.gif';
    const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','png','-i','-',
        '-filter_complex','split[a][b];[a]palettegen=max_colors='+(pair?96:dark?256:160)+':reserve_transparent=0[pal];[b][pal]paletteuse=dither=none:diff_mode=rectangle',
        '-loop','0','-gifflags','+transdiff+offsetting',file],{windowsHide:true,stdio:['pipe','ignore','inherit']});
    const close=once(ff,'close');
    for(let i=0;i<frames;i++){
      if(!ff.stdin.write(await shot(i/(pair?frames:frames-1),'png')))await once(ff.stdin,'drain');
    }
    ff.stdin.end();if((await close)[0]!==0)throw Error('GIF encoding failed');
    console.log('Wrote',mode,w,h,frames,fs.statSync(file).size);
    return
  }
  const isOrbit=['dendrite','fibers','pair'].includes(kind);
  const seconds=Number(process.argv[5])||(kind==='dendrite'||kind==='fibers'?36:32),fps=isOrbit?60:24,n=fps*seconds;
  const paired=kind==='pair';
  const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','mjpeg','-i','-',...(isOrbit?['-vf','scale=in_range=full:out_range=tv','-maxrate',paired?'14600k':'7350k','-bufsize',paired?'15M':'8M']:[]),'-c:v','libx264','-pix_fmt','yuv420p','-preset',isOrbit?'fast':'veryfast','-crf',isOrbit?'15':'16','-threads','5','-movflags','+faststart','-an',name+'.mp4'],{windowsHide:true,stdio:['pipe','ignore','inherit']});
  const close=once(ff,'close');
  for(let i=0;i<n;i++){
    if(!ff.stdin.write(await shot(i/(kind==='pair'?n:n-1),'jpeg')))await once(ff.stdin,'drain');
    if(i%96===0)console.log(mode,i,n)
  }
  ff.stdin.end();if((await close)[0]!==0)throw Error('FFmpeg failed');
  console.log('Wrote',mode,w,h,n)
  }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
