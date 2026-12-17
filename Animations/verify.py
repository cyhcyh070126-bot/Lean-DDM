"""Check the published graph, its sources and the exported animations."""
import json
import os
import subprocess
from PIL import Image, ImageSequence
from build import HERE, build, sha
from sweeps import history

def verify():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    graph, meta = build()
    assert json.loads((HERE/'manifest.json').read_bytes()) == meta
    html = (HERE/'explorer.html').read_text(encoding='utf8')
    payload = json.dumps(graph, separators=(',', ':'), ensure_ascii=False).replace('</','<\\/')
    template = (HERE/'viewer.html.in').read_text(encoding='utf8')
    engine = (HERE/'tree.js').read_text(encoding='utf8')
    template = template.replace('/*VOLUME*/', (HERE/'volume.js').read_text(encoding='utf8'))
    assert template.replace('/*ENGINE*/', engine).replace('/*DATA*/', payload) == html
    print('Graph and source excerpts match the export.', meta['counts'])
    assert [len(history(i)) for i in (16,8)] == [25,13]
    for name, size, count, ms in [('orbit.gif', (960,480), 200, 10000),
                                  ('orbit.webp', (1120,560), 250, 10000),
                                  ('schwarz.gif', (980,855), 192, 24000),
                                  ('proof.gif', (832,468), 192, 24000),
                                  ('sweeps.gif', (1024,720), 25, 14310)]:
        with Image.open(HERE/name) as gif:
            assert gif.size == size and gif.n_frames == count and gif.info['loop'] == 0
            total = 0
            distinct = set()
            for frame in ImageSequence.Iterator(gif):
                frame.load()
                if name in ('schwarz.gif','orbit.gif'):
                    assert min(frame.convert('RGB').getpixel((0,0))) >= 250
                if name in ('orbit.gif', 'orbit.webp'):
                    rgb = frame.convert('RGB')
                    assert frame.info['duration'] == (40 if name.endswith('.webp') else 50)
                    distinct.add(hash(rgb.tobytes()))
                    for x in [0, gif.width*38//100, gif.width-1]:
                        assert min(rgb.crop((x, 0, x+1, gif.height)).getextrema()[j][0] for j in range(3)) >= 250
                total += frame.info['duration']
            if name in ('orbit.gif', 'orbit.webp'):
                assert len(distinct) == count
            assert abs(total-ms) <= 20
            print(name, size, count, 'frames', total, 'ms')
    for name, size, count in [('orbit.mp4','2560x1280',1080), ('dendrite-3d.mp4','1440x1800',2160), ('fibers-3d.mp4','2560x1440',2160),
                              ('dendrite.mp4','1960x1710',720),
                              ('vertical.mp4','1080x1350',720), ('horizontal.mp4','1600x900',720),
                              ('detail.mp4','1920x1080',864), ('travel.mp4','1920x1080',864),
                              ('cinema.mp4', '1920x1080', 960), ('portrait.mp4','1120x1440',432)]:
        result = subprocess.run([os.environ.get('FFMPEG','ffmpeg'), '-hide_banner', '-xerror',
            '-nostats', '-progress', 'pipe:1', '-i', str(HERE/name), '-f', 'null', '-'],
            check=True, capture_output=True, text=True, encoding='utf8', errors='replace')
        stream = next(s for s in result.stderr.splitlines() if 'Video: h264' in s)
        fps = 60 if name in ('orbit.mp4', 'dendrite-3d.mp4', 'fibers-3d.mp4') else 24
        assert size in stream and f'{fps} fps' in stream and any(fmt in stream for fmt in ('yuv420p', 'yuvj420p'))
        progress = dict(l.split('=',1) for l in result.stdout.splitlines() if '=' in l)
        assert progress['progress']=='end' and int(progress['frame']) == count
        assert abs(int(progress['out_time_us'])-count*1000000/fps) < 1000000/fps
        print(name, size, count, 'frames decoded')
    checks = (HERE/'SHA256SUMS').read_text().splitlines()
    assert len(checks) == len({r.split()[1] for r in checks}) == 17
    for row in checks:
        digest, name = row.split()
        assert sha(HERE/name) == digest, name
    print('Checked the recorded P1 sweeps and all file hashes.')

if __name__ == '__main__':
    verify()
