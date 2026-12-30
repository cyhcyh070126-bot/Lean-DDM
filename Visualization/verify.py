"""Check the published graph, its sources and the exported animations."""
import json
import os
import subprocess
from PIL import Image, ImageSequence
from build import HERE, build, sha
from sweeps import history
from single import bundle

def verify():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    graph, meta = build()
    assert json.loads((HERE/'manifest.json').read_bytes()) == meta
    html = (HERE/'explorer.html').read_text(encoding='utf8')
    payload = json.dumps(graph, separators=(',', ':'), ensure_ascii=False).replace('</','<\\/')
    template = (HERE/'viewer.html.in').read_text(encoding='utf8')
    engine = (HERE/'tree.js').read_text(encoding='utf8')
    from scene_math import validate
    validate()
    template = template.replace('/*EQUATIONS*/', (HERE/'scene_math.json').read_text(encoding='utf8'))
    template = template.replace('/*VOLUME*/', (HERE/'volume.js').read_text(encoding='utf8'))
    assert template.replace('/*ENGINE*/', engine).replace('/*DATA*/', payload) == html
    assert (HERE/'proof-graph.html').read_text(encoding='utf8') == bundle(graph)
    print('Graph and source excerpts match the export.', meta['counts'])
    assert [len(history(i)) for i in (16,8)] == [25,13]
    for name, size, count, ms in [('proof-graph.webp', (800,640), 200, 10000),
                                  ('proof-graph-mobile.webp', (540,990), 200, 10000),
                                  ('orbit.gif', (960,480), 200, 10000),
                                  ('orbit.webp', (1120,560), 250, 10000),
                                  ('orbit-mobile.webp', (800,1120), 250, 10000),
                                  ('schwarz.gif', (980,855), 192, 24000),
                                  ('proof.gif', (832,468), 192, 24000),
                                  ('sweeps.gif', (1728,1532), 25, 14310),
                                  ('sweeps-mobile.gif', (864,2156), 25, 14310)]:
        with Image.open(HERE/'media'/name) as gif:
            assert gif.size == size and gif.n_frames == count and gif.info['loop'] == 0
            total = 0
            distinct = set()
            for frame in ImageSequence.Iterator(gif):
                frame.load()
                if name.startswith('proof-graph'):
                    assert frame.info['duration'] == 50
                    distinct.add(hash(frame.tobytes()))
                    assert min(frame.convert('RGB').getpixel((0,0))) >= 245
                if name in ('schwarz.gif','orbit.gif'):
                    assert min(frame.convert('RGB').getpixel((0,0))) >= 250
                if name.startswith('orbit'):
                    rgb = frame.convert('RGB')
                    assert frame.info['duration'] == (40 if name.endswith('.webp') else 50)
                    distinct.add(hash(rgb.tobytes()))
                    # Both desktop columns and both phone rows must contain type.
                    w, h = rgb.size
                    tall = h > w
                    for side in range(2):
                        for row in range(9):
                            cy = h * (((.763 if side else .263) if tall else .5) +
                                      (row-4)*(.0485 if tall else (.091 if side else .102)))
                            edge = round(w*(.30 if tall else .15))
                            x = w-edge if side else 0
                            b = round(w*(.019 if tall else .011))
                            band = rgb.crop((x, round(cy)-b, x+edge, round(cy)+b))
                            assert band.convert('L').getextrema()[0] < 190, (name, row, side)
                    for x in [0, gif.width-1]:
                        assert min(rgb.crop((x, 0, x+1, gif.height)).getextrema()[j][0] for j in range(3)) >= 250
                total += frame.info['duration']
            if name.startswith(('orbit', 'proof-graph')):
                assert len(distinct) == count
            if name.startswith("sweeps"):
                from PIL import ImageChops, ImageStat
                with Image.open(HERE/'media'/name.replace(".gif","-still.webp")) as still:
                    assert still.size == size and still.n_frames == 1
                    gif.seek(24)
                    diff = ImageChops.difference(gif.convert("RGB"), still.convert("RGB"))
                    assert max(ImageStat.Stat(diff).mean) < 3.0
            assert abs(total-ms) <= 20
            print(name, size, count, 'frames', total, 'ms')
    for name, size, count in [('proof-graph.mp4','2160x1728',1200), ('orbit.mp4','2560x1280',1080), ('dendrite-3d.mp4','1440x1800',2160), ('fibers-3d.mp4','2560x1440',2160),
                              ('dendrite.mp4','1960x1710',720),
                              ('vertical.mp4','1080x1350',720), ('horizontal.mp4','1600x900',720),
                              ('detail.mp4','1920x1080',864), ('travel.mp4','1920x1080',864),
                              ('cinema.mp4', '1920x1080', 960), ('portrait.mp4','1120x1440',432)]:
        result = subprocess.run([os.environ.get('FFMPEG','ffmpeg'), '-hide_banner', '-xerror',
            '-nostats', '-progress', 'pipe:1', '-i', str(HERE/'media'/name), '-f', 'null', '-'],
            check=True, capture_output=True, text=True, encoding='utf8', errors='replace')
        stream = next(s for s in result.stderr.splitlines() if 'Video: h264' in s)
        fps = 60 if name in ('proof-graph.mp4', 'orbit.mp4', 'dendrite-3d.mp4', 'fibers-3d.mp4') else 24
        assert size in stream and f'{fps} fps' in stream and any(fmt in stream for fmt in ('yuv420p', 'yuvj420p'))
        progress = dict(l.split('=',1) for l in result.stdout.splitlines() if '=' in l)
        assert progress['progress']=='end' and int(progress['frame']) == count
        assert abs(int(progress['out_time_us'])-count*1000000/fps) < 1000000/fps
        print(name, size, count, 'frames decoded')
    checks = (HERE/'SHA256SUMS').read_text().splitlines()
    assert len(checks) == len({r.split()[1] for r in checks}) == 26
    for row in checks:
        digest, name = row.split()
        assert sha(HERE/name) == digest, name
    print('Checked the recorded P1 sweeps and all file hashes.')

if __name__ == '__main__':
    verify()
