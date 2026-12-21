const {chromium}=require('playwright-core'), {pathToFileURL}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),{once}=require('node:events');
(async()=>{
  const b=await chromium.launch({headless:true});
  try{
  const page=await b.newPage({viewport:{width:1440,height:840}});
  page.on('pageerror',e=>{throw e});

  const mode=process.argv[2]||'paper', show=process.argv[3]==='preview';
  const stacked=mode==='stacked';
  const dark=mode.startsWith('dark-'),kind=stacked?'pair':dark?mode.slice(5):mode;
  const names={single:'proof-graph',pair:'orbit',dendrite:'dendrite-3d',fibers:'fibers-3d',paper:'dendrite',loop:'schwarz',portrait:'vertical',landscape:'horizontal',detail:'detail',travel:'travel'};
  const name=dark?kind:names[kind];
  if(stacked&&!show&&process.argv[3]!=='webp')throw Error('Use stacked webp or stacked preview');
  if(!name||(dark&&!['cinema','portrait'].includes(kind)))throw Error('Unknown film '+mode);
  await page.goto(pathToFileURL(path.resolve('explorer.html')).href+(dark?'?render&dark':'?render'));
  if(['pair','single'].includes(kind))await page.addScriptTag({path:path.resolve('pair.js')});
  if(kind==='single')await page.addScriptTag({path:path.resolve('single.js')});
  const w=Number(process.argv[4])||(show?1088:kind==='portrait'?dark?1120:1080:kind==='paper'?1960:kind==='loop'?980:1920);
  const ratio=kind==='single'?0.8:stacked?1.4:kind==='pair'?.5:kind==='dendrite'?1.25:kind==='portrait'?dark?1440/1120:1.25:kind==='paper'||kind==='loop'?855/980:9/16;
  const h=kind==='loop'||show?Math.round(w*ratio):2*Math.round(w*ratio/2);
  await page.evaluate(([w,h])=>{window.cv=document.createElement('canvas');cv.width=w;cv.height=h},[w,h]);
  const shot=async(t,fmt)=>Buffer.from(await page.evaluate(([t,m,fmt])=>{
    if(m==='single')single.frame(cv,t);
    else if(m==='pair')pairView.frame(cv,t);
    else if(volume.modes.includes(m))volume.orbit(window.cv,t,m);else render(window.cv,t,m);return cv.toDataURL('image/'+fmt,['single','pair','dendrite','fibers'].includes(m)?1:.975).split(',')[1]
  },[t,kind,fmt]),'base64');
  if(show){
    for(const f of process.argv.slice(5).map(Number))fs.writeFileSync(mode+f+'.png',await shot(f,'png'));
    return
  }
  if(kind==='pair'&&process.argv[3]==='webp'){
    const fps=25,frames=250,file=stacked?'orbit-mobile.webp':'orbit.webp';
    const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe',
      '-framerate',String(fps),'-vcodec','png','-i','-','-c:v','libwebp_anim','-quality','85',
      '-compression_level','4','-loop','0',file],{cwd:path.resolve("media"),windowsHide:true,stdio:['pipe','ignore','inherit']});
    const close=once(ff,'close');
    for(let i=0;i<frames;i++){
      if(!ff.stdin.write(await shot(i/frames,'png')))await once(ff.stdin,'drain');
    }
    ff.stdin.end();if((await close)[0]!==0)throw Error('WebP encoding failed');
    console.log('Wrote',file,w,h,frames,fs.statSync(path.join("media",file)).size);
    return
  }
  if((kind==='cinema'||kind==='loop'||kind==='pair')&&process.argv[3]==='gif'){
    const pair=kind==='pair',frames=pair?200:192, fps=pair?20:8, file=pair?'orbit.gif':dark?'proof.gif':'schwarz.gif';
    const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','png','-i','-',
        '-filter_complex','split[a][b];[a]palettegen=max_colors='+(pair?192:dark?256:160)+':reserve_transparent=0[pal];[b][pal]paletteuse=dither=none:diff_mode=rectangle',
        '-loop','0','-gifflags','+transdiff+offsetting',file],{cwd:path.resolve("media"),windowsHide:true,stdio:['pipe','ignore','inherit']});
    const close=once(ff,'close');
    for(let i=0;i<frames;i++){
      if(!ff.stdin.write(await shot(i/(pair?frames:frames-1),'png')))await once(ff.stdin,'drain');
    }
    ff.stdin.end();if((await close)[0]!==0)throw Error('GIF encoding failed');
    console.log('Wrote',mode,w,h,frames,fs.statSync(path.join("media",file)).size);
    return
  }
  const isOrbit=['single','dendrite','fibers','pair'].includes(kind);
  const seconds=Number(process.argv[5])||(kind==='dendrite'||kind==='fibers'?36:32),fps=isOrbit?60:24,n=fps*seconds;
  const paired=kind==='pair'||kind==='single';
  const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','mjpeg','-i','-',...(isOrbit?['-vf','scale=in_range=full:out_range=tv','-maxrate',paired?'14600k':'7350k','-bufsize',paired?'15M':'8M']:[]),'-c:v','libx264','-pix_fmt','yuv420p','-preset',isOrbit?'fast':'veryfast','-crf',isOrbit?'15':'16','-threads','5','-movflags','+faststart','-an',name+'.mp4'],{cwd:path.resolve("media"),windowsHide:true,stdio:['pipe','ignore','inherit']});
  const close=once(ff,'close');
  for(let i=0;i<n;i++){
    if(!ff.stdin.write(await shot(i/(paired?n:n-1),'jpeg')))await once(ff.stdin,'drain');
    if(i%96===0)console.log(mode,i,n)
  }
  ff.stdin.end();if((await close)[0]!==0)throw Error('FFmpeg failed');
  console.log('Wrote',mode,w,h,n)
  }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
