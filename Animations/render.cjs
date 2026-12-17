const {chromium}=require('playwright-core'), {pathToFileURL}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),{once}=require('node:events');
(async()=>{
  const b=await chromium.launch({headless:true});
  try{
  const page=await b.newPage({viewport:{width:1440,height:840}});
  page.on('pageerror',e=>{throw e});
  await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
  const mode=process.argv[2]||'cinema', show=process.argv[3]==='preview';
  const w=Number(process.argv[4])||(show?1088:mode==='portrait'?1120:1920);
  const h=Math.round(w*(mode==='portrait'?1440/1120:900/1600));
  await page.evaluate(([w,h])=>{window.cv=document.createElement('canvas');cv.width=w;cv.height=h},[w,h]);
  const shot=async(t,fmt)=>Buffer.from(await page.evaluate(([t,m,fmt])=>{
    render(window.cv,t,m);return cv.toDataURL('image/'+fmt,.975).split(',')[1]
  },[t,mode,fmt]),'base64');
  if(show){
    for(const f of process.argv.slice(5).map(Number))fs.writeFileSync('../../'+mode+f+'.png',await shot(f,'png'));
    return
  }
  if(mode==='cinema'&&process.argv[3]==='gif'){
    const frames=192, fps=8;
    const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','png','-i','-',
        '-filter_complex','split[a][b];[a]palettegen=reserve_transparent=0[pal];[b][pal]paletteuse=dither=none:diff_mode=rectangle',
        '-loop','0','-gifflags','+transdiff+offsetting','proof.gif'],{windowsHide:true,stdio:['pipe','ignore','inherit']});
    const close=once(ff,'close');
    for(let i=0;i<frames;i++){
      if(!ff.stdin.write(await shot(i/(frames-1),'png')))await once(ff.stdin,'drain');
    }
    ff.stdin.end();if((await close)[0]!==0)throw Error('GIF encoding failed');
    console.log('Wrote',mode,w,h,frames,fs.statSync('proof.gif').size);
    return
  }
  const seconds=Number(process.argv[5])||32,fps=24,n=fps*seconds;
  const ff=cp.spawn(process.env.FFMPEG||'ffmpeg',['-loglevel','error','-y','-f','image2pipe','-framerate',String(fps),'-vcodec','mjpeg','-i','-','-c:v','libx264','-pix_fmt','yuv420p','-preset','veryfast','-crf','16','-threads','5','-movflags','+faststart','-an',mode+'.mp4'],{windowsHide:true,stdio:['pipe','ignore','inherit']});
  const close=once(ff,'close');
  for(let i=0;i<n;i++){
    if(!ff.stdin.write(await shot(i/(n-1),'jpeg')))await once(ff.stdin,'drain');
    if(i%96===0)console.log(mode,i,n)
  }
  ff.stdin.end();if((await close)[0]!==0)throw Error('FFmpeg failed');
  console.log('Wrote',mode,w,h,n)
  }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
