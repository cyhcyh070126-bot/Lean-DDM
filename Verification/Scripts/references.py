"""Build a minimal Crossref one-hop metadata index. No PDFs or abstracts archived.
Usage: python Verification/Scripts/references.py PATH_TO_LOCAL_CACHE [--refresh]
The bundled JSON is a frozen snapshot. Network refresh is optional.
"""
from pathlib import Path
from bibliography import publication_fields
from urllib import request, parse
import argparse, hashlib, json, time, re, html
ROOT = Path(__file__).resolve().parents[2]
seeds = """10.1137/1034116 10.1137/0723075 10.1090/s0894-0347-02-00398-3
10.1002/nme.1620320604 10.1137/s0036142903425409 10.1016/j.cma.2026.119365
10.1007/s00466-008-0255-5 10.1016/j.compstruc.2009.12.006 10.1016/j.cma.2019.112810
10.1137/070710469 10.1007/b137868 10.1137/s1064827502412887 10.1137/090750354
10.1007/978-3-032-17810-7_5 10.1007/978-3-319-05789-7_46 10.1137/0725069 10.1007/bf02679107
10.1007/bf01397683 10.1137/0725003 10.1137/0913032 10.1007/s002110050115
10.1137/s1064827595286797 10.1137/s0036142902401281 10.1137/0910063
10.1137/16m1065215 10.1137/17m1115885 10.1553/etna_vol49s210
10.1017/s0962492922000034 10.1007/s11075-022-01445-1 10.1007/978-3-031-50769-4_13
10.1002/zamm.19560360711 10.21136/cmj.1958.100308 10.1002/zamm.19570370704 10.1016/j.na.2003.10.010
10.1016/0167-8191(85)90003-1 10.1137/s106482759732678x 10.1137/s0036142994275743
10.1007/bf02551235 10.1051/m2an/1998320101071 10.1007/bf02564273""".split()

def clean(t):
    return ' '.join(html.unescape(re.sub(r'<[^>]+>', '', t)).split())

def summary(r):
    first = lambda k: clean((r.get(k) or [''])[0])
    return dict(doi=r['DOI'].lower(), title=first('title'), venue=first('container-title'),
                authors=[(a.get('given','')+' '+a.get('family',a.get('name',''))).strip()
                         for a in r.get('author') or []],
                year=((r.get('issued') or {}).get('date-parts') or [[None]])[0][0],
                pages=r.get('page') or '', kind=r['type'])

def build(folder,refresh):
    folder.mkdir(exist_ok=True, parents=True)
    raw = {}
    for f in sorted(f for n in ('biblio','titles','metadata') for f in (folder/n).glob('*.json')):
        data = json.loads(f.read_text(encoding='utf8'))
        raw[data['DOI'].lower()] = data
    def load(doi):
        if doi not in raw and refresh:
            time.sleep(1.1)
            uri = 'https://api.crossref.org/works/'+parse.quote(doi,safe='/')
            try:
                with request.urlopen(request.Request(uri,headers={'User-Agent':'Lean-DDM/0.1'}),timeout=20) as resp:
                    data = json.load(resp)['message']
                if data['DOI'].lower() != doi:
                    print('Check DOI alias',doi)
                    return
                raw[doi] = data
                p = folder/'metadata'
                p.mkdir(exist_ok=True)
                (p/(hashlib.sha256(doi.encode()).hexdigest()+'.json')).write_text(json.dumps(data))
            except (OSError,ValueError) as exc:
                print(doi,exc)
                if getattr(exc,'code',None)==429: time.sleep(65)
        return raw.get(doi)
    references = []
    for doi in sorted(seeds):
        doc = load(doi)
        if not doc: raise SystemExit('Missing seed '+doi)
        for j,ref in enumerate(doc.get('reference',[]),1):
            target = (ref.get('DOI') or '').lower()
            record = dict(citing=doi,position=j,cited=target or None,key=ref.get('key',''))
            if not target:
                for k in ('author','year','article-title','volume-title','journal-title'):
                    if ref.get(k): record[k]=clean(ref[k])
            references.append(record)
    targets = sorted({r['cited'] for r in references if r['cited']} | set(seeds))
    entries = [summary(doc) for doi in targets if (doc:=load(doi))]
    for entry in entries:
        entry["title"], entry["year"] = publication_fields(entry["doi"], entry["title"], entry["year"])
        # The author spelling follows the DBLP volume index cited in docs/LiteratureSurvey.md.
        if entry['doi'] == '10.1002/1099-1506(200010/12)7:7/8<505::aid-nla210>3.0.co;2-z':
            entry['authors'] = ['Frédéric Nataf' if s == 'Fr\ufffdd\ufffdric Nataf' else s
                                for s in entry['authors']]
    missing = sorted(set(targets) - {e['doi'] for e in entries})
    result = dict(provider='Crossref REST /works/{doi}',coverage='metadata only',seeds=seeds,
                  entries=entries,citations=references,unresolved=missing)
    dest = ROOT/'References'/'crossref.json'
    dest.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf8',newline='\n')
    print(len(entries),'metadata records,', len(references),'references,',
          sum(bool(r['cited']) for r in references),'DOI links,',len(missing),'unresolved DOIs')

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('folder',type=Path)
    parser.add_argument('--refresh',action='store_true')
    a=parser.parse_args()
    build(a.folder,a.refresh)
