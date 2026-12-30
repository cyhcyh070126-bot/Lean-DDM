// Two 20 s AVIF sequences and two shorter WebP previews. Sample exactly one revolution without a repeated final frame.
const {chromium}=require('playwright-core');
const {pathToFileURL}=require('node:url');
const {spawn,execFileSync}=require('node:child_process');
const {once}=require('node:events');
const path=require('node:path');
const ff=process.env.FFMPEG||'ffmpeg';
const base=['-v','error','-y'];
const webp=q=>['-c:v','libwebp_anim','-loop','0','-quality',String(q),'-compression_level','5'];
const avif=rate=>['-pix_fmt','yuv420p','-c:v','libsvtav1','-b:v',rate,'-preset','4',
  '-svtav1-params','lp=4:tune=1:fast-decode=1:enable-tf=0:scm=1','-g','120',
  '-f','avif','-movie_timescale','60000','-loop','0'];
async function phone(frames,fps,size,enc,file){
  const browser=await chromium.launch({headless:true});
  try{
    const page=await browser.newPage();
    await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
    for(const f of ['pair.js','single.js'])await page.addScriptTag({path:path.resolve(f)});
    await page.evaluate(()=>{
      window.preview=document.createElement('canvas');
      preview.width=1296;preview.height=2376;
    });
    const worker=spawn(ff,[...base,'-f','image2pipe','-framerate',String(fps),'-vcodec','mjpeg','-i','-',
      '-vf','scale='+size+':flags=lanczos',...enc,file],
      {windowsHide:true,stdio:['pipe','ignore','inherit']});
    const closed=once(worker,'close');
    try{
      for(let i=0;i<frames;i++){
        const jpg=await page.evaluate(t=>{
          single.frame(preview,t,true);
          return preview.toDataURL('image/jpeg',1).split(',')[1]
        },i/frames);
        if(!worker.stdin.write(Buffer.from(jpg,'base64')))await once(worker.stdin,'drain')
      }
    }finally{worker.stdin.end()}
    if((await closed)[0]!==0)throw Error('Mobile encoding failed');
  }finally{await browser.close()}
}
(async()=>{
  execFileSync(ff,[...base,'-i','media/proof-graph.mp4','-vf',
    'select=not(mod(n\\,6)),setpts=N/(20*TB),scale=800:640:flags=lanczos',
    '-r','20','-frames:v','200',...webp(46),'media/proof-graph.webp'],{windowsHide:true});
  console.log('Desktop loop complete.');
  await phone(200,20,'540:990',webp(49),'media/proof-graph-mobile.webp');
  execFileSync(ff,[...base,'-i','media/proof-graph.mp4','-vf','scale=1200:960:flags=lanczos',
    ...avif('3490k'),'../docs/figures/proof-graph.avif'],{windowsHide:true});
  await phone(1200,60,'720:1320',avif('2920k'),'../docs/figures/proof-graph-mobile.avif');
  console.log('Both 1,200-frame image sequences and the phone loop are ready.');
})().catch(e=>{console.error(e);process.exitCode=1});
