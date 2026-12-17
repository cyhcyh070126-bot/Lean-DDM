const {chromium}=require('playwright-core'), {pathToFileURL}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),{once}=require('node:events');
(async()=>{
  const b=await chromium.launch({headless:true});
  try{
  const page=await b.newPage({viewport:{width:1440,height:840}});
  page.on('pageerror',e=>{throw e});

  const mode=process.argv[2]||'paper', show=process.argv[3]==='preview';
  const dark=mode.startsWith('dark-'),kind=dark?mode.slice(5):mode;
  const names={paper:'dendrite',loop:'schwarz',portrait:'vertical',landscape:'horizontal',detail:'detail',travel:'travel'};
  const name=dark?kind:names[kind];
  if(!name||(dark&&!['cinema','portrait'].includes(kind)))throw Error('Unknown film '+mode);
  await page.goto(pathToFileURL(path.resolve('explorer.html')).href+(dark?'?render&dark':'?render'));
  const w=Number(process.argv[4])||(show?1088:kind==='portrait'?dark?1120:1080:kind==='paper'?1960:kind==='loop'?980:1920);
  const ratio=kind==='portrait'?dark?1440/1120:1.25:kind==='paper'||kind==='loop'?855/980:9/16;
  const h=kind==='loop'||show?Math.round(w*ratio):2*Math.round(w*ratio/2);
  await page.evaluate(([w,h])=>{window.cv=document.createElement('canvas');cv.width=w;cv.height=h},[w,h]);
  const shot=async(t,fmt)=>Buffer.from(await page.evaluate(([t,m,fmt])=>{
    render(window.cv,t,m);return cv.toDataURL('image/'+fmt,.975).split(',')[1]
  },[t,kind,fmt]),'base64');
  if(show){
    for(const f of process.argv.slice(5).map(Number))fs.writeFileSync(mode+f+'.png',await shot(f,'png'));
    return
  }
  if((kind==='cinema'||kind==='loop')&&process.argv[3]==='gif'){
    const frames=192, fps=8, file=dark?'proof.gif':'schwarz.gif';
    const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','png','-i','-',
        '-filter_complex','split[a][b];[a]palettegen=max_colors='+(dark?256:160)+':reserve_transparent=0[pal];[b][pal]paletteuse=dither=none:diff_mode=rectangle',
        '-loop','0','-gifflags','+transdiff+offsetting',file],{windowsHide:true,stdio:['pipe','ignore','inherit']});
    const close=once(ff,'close');
    for(let i=0;i<frames;i++){
      if(!ff.stdin.write(await shot(i/(frames-1),'png')))await once(ff.stdin,'drain');
    }
    ff.stdin.end();if((await close)[0]!==0)throw Error('GIF encoding failed');
    console.log('Wrote',mode,w,h,frames,fs.statSync(file).size);
    return
  }
  const seconds=Number(process.argv[5])||32,fps=24,n=fps*seconds;
  const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','mjpeg','-i','-','-c:v','libx264','-pix_fmt','yuv420p','-preset','veryfast','-crf','16','-threads','5','-movflags','+faststart','-an',name+'.mp4'],{windowsHide:true,stdio:['pipe','ignore','inherit']});
  const close=once(ff,'close');
  for(let i=0;i<n;i++){
    if(!ff.stdin.write(await shot(i/(n-1),'jpeg')))await once(ff.stdin,'drain');
    if(i%96===0)console.log(mode,i,n)
  }
  ff.stdin.end();if((await close)[0]!==0)throw Error('FFmpeg failed');
  console.log('Wrote',mode,w,h,n)
  }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
