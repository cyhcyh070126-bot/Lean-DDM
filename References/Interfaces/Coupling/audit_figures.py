"""Check the data-to-artifact manifest and both layouts without a font install."""
from argparse import ArgumentParser
from csv import DictReader
from hashlib import sha256
from pathlib import Path
import sys
from xml.etree import ElementTree as ET


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT/'Visualization'))
from axis_labels import check_svg


def hashes():
    entries = {}
    for line in (HERE/'figures.sha256').read_text('ascii').splitlines():
        h, name = line.split('  ')
        assert name not in entries
        path = HERE/name
        assert path.resolve().is_relative_to(HERE)
        assert sha256(path.read_bytes()).hexdigest()==h, name
        entries[name]=h
    all_files = {'figures.py'}
    for directory, ext in [('data',('.csv','.json')),('figures',('.svg','.pdf'))]:
        for f in (HERE/directory).iterdir():
            if f.suffix in ext:
                all_files.add(f.relative_to(HERE).as_posix())
    assert set(entries)==all_files, set(entries)^all_files
    return [HERE/s for s in entries if s.endswith('.svg') and not s.endswith('-mobile.svg')]


def series(path):
    root = ET.parse(path,parser=ET.XMLParser(target=ET.TreeBuilder(insert_comments=True))).getroot()
    assert not list(root.iterfind('.//{*}image')), path
    items = []
    for group in root.iter():
        gid = group.get('id','')
        if gid.startswith(('panel-', 'heading-')):
            assert group[0].tag is ET.Comment
            assert 'scale(0.248 -0.248)' in group[-1].get('transform')
            items.append((gid,group[0].text.strip()))
        if gid.startswith(('panel-', 'heading-', 'text_')):
            assert group[-1].get('style','') in ('','fill: #000000')
            used = group[-1].findall('.//{*}use')
            assert used and all(g.get('{http://www.w3.org/1999/xlink}href').startswith(
                ('#TimesNewRomanPS-BoldMT-', '#TimesNewRomanPSMT-', '#STIXGeneral-BoldItalic-',
                 '#STIXGeneral-Bold-', '#STIXGeneral-Regular-28', '#STIXGeneral-Regular-29')) for g in used), (path,gid)
        if gid.startswith(('xtick_','ytick_')):
            for g in group.findall('.//{*}use'):
                if 'stroke:' in g.get('style',''):
                    assert 'stroke: #000000' in g.get('style')
        if gid.startswith('patch_'):
            for g in group.findall('{*}path'):
                style=g.get('style','')
                if 'stroke-linecap: square' in style and 'fill: none' in style:
                    assert 'stroke: #000000' in style
    assert len(items) in (4,6,8), path
    assert all(q==('panel-'+str(i),'('+chr(97+i)+')') for i,q in enumerate(items[::2]))
    return items,check_svg(path)


def vector(paths):
    import pymupdf
    with pymupdf.open(HERE/'figures/coupling.pdf') as doc:
        assert len(doc)==len(paths)
        for page,path in zip(doc,paths,strict=True):
            assert not page.get_images(full=True) and page.get_drawings()
            fonts=page.get_fonts()
            assert fonts
            for row in fonts:
                font=doc.extract_font(row[0])
                assert row[2]=='Type0' and len(font[-1])>0
            spans = [s for block in page.get_text('dict')['blocks']
                     for line in block['lines'] for s in line['spans']]
            for s in spans:
                assert s['color']==0
                assert (s['font'],round(s['size'],2)) in {
                    ('TimesNewRomanPSMT',18.2), ('TimesNewRomanPSMT',17.7),
                    ('TimesNewRomanPS-BoldMT',24.8), ('STIXGeneral-BoldItalic',24.8),
                    ('STIXGeneral-Regular',24.8), ('STIXGeneral-Bold',17.36)}, (path,s)
                assert page.rect.contains(pymupdf.Rect(s['bbox'])), (path,s['text'])
            text=page.get_text()
            for _,t in series(path)[0]:
                assert t in text, (path,t)


def audit(pdf=False):
    paths=hashes()
    count=0
    for master in paths:
        data,n=series(master)
        assert (data,n)==series(master.with_name(master.stem+'-mobile.svg'))
        count+=len(data)//2
    assert len(paths)==27 and count==57
    with (HERE/'data/timing.csv').open(encoding='ascii') as f:
        rows=list(DictReader(f))
        assert len({q['method'] for q in rows})==25
        for q in rows:
            assert 0<float(q['minimum'])<=float(q['median'])<=float(q['maximum'])
            assert int(q['rounds'])==11
    if pdf:
        vector(paths)
    print(len(paths),'plates,',count,'panels per layout. Verified both SVG layouts'+
          (' and the embedded PDF fonts.' if pdf else '.'))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--pdf',action='store_true')
    audit(cli.parse_args().pdf)
