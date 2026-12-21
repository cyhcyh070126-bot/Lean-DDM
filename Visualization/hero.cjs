// Alternative WebP previews. Sample exactly one revolution without a repeated final frame.
const {chromium}=require('playwright-core');
const {pathToFileURL}=require('node:url');
const {spawn,execFileSync}=require('node:child_process');
const {once}=require('node:events');
const path=require('node:path');
const ff=process.env.FFMPEG||'ffmpeg';
const base=['-v','error','-y'];
const webp=q=>['-c:v','libwebp_anim','-loop','0','-quality',String(q),'-compression_level','5'];
async function phone(){
  const browser=await chromium.launch({headless:true});
  try{
    const page=await browser.newPage();
    await page.goto(pathToFileURL(path.resolve('explorer.html')).href+'?render');
    for(const f of ['pair.js','single.js'])await page.addScriptTag({path:path.resolve(f)});
    await page.evaluate(()=>{
      window.preview=document.createElement('canvas');
      preview.width=1296;preview.height=1488;
    });
    const worker=spawn(ff,[...base,'-f','image2pipe','-framerate','20','-vcodec','mjpeg','-i','-',
      '-vf','scale=540:620:flags=lanczos',...webp(49),'media/proof-graph-mobile.webp'],
      {windowsHide:true,stdio:['pipe','ignore','inherit']});
    const closed=once(worker,'close');
    try{
      for(let i=0;i<200;i++){
        const jpg=await page.evaluate(t=>{
          single.frame(preview,t,true);
          return preview.toDataURL('image/jpeg',1).split(',')[1]
        },i/200);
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
  await phone();
  console.log('Phone loop complete.');
})().catch(e=>{console.error(e);process.exitCode=1});
