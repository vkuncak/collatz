#!/usr/bin/env python3
"""Preserve all baseline bibliography entries and append the guide's new leads."""
import argparse
import collections
import json
from pathlib import Path
import re
import subprocess
from catalogue import ROOT, OUT, BASELINE, git


def parse(raw):
    return json.loads(subprocess.run(['pandoc','-f','bibtex','-t','csljson'],input=raw,
                                   stdout=subprocess.PIPE,check=True).stdout)


def plain(s):
    s=re.sub(r'<[^>]+>','',s)
    s=s.replace('\\leq',' <= ').replace('\\times',' x ').replace('\\cap',' intersect ')
    return s.replace('\\','').replace('*','').replace('_','').replace('$','')


def build():
    paths=[p for p in git('ls-tree','-r','--name-only',BASELINE).decode().splitlines() if p.endswith('.bib') and not p.startswith('guide/')]
    paths.sort(key=lambda p:(p!='research_report/references.bib',p))
    canonical={}
    variants=collections.defaultdict(list)
    for p in paths:
        for entry in parse(git('show',f'{BASELINE}:{p}')):
            key=entry['id']
            canonical.setdefault(key,entry)
            variants[key].append(dict(source=p,snapshot=BASELINE,entry=entry))
    inherited=set(canonical)
    for entry in parse((OUT/'additional_references.bib').read_bytes()):
        key=entry['id']
        if key in canonical:
            raise ValueError(f'Additional key duplicates inherited entry: {key}')
        canonical[key]=entry
        variants[key].append(dict(source='guide/additional_references.bib',entry=entry))
    csl=[canonical[k] for k in sorted(canonical,key=str.casefold)]
    bib=subprocess.run(['pandoc','-f','csljson','-t','bibtex'],input=json.dumps(csl).encode(),stdout=subprocess.PIPE,check=True).stdout.decode()
    lines=['# Bibliography and external-source provenance\n',
           f'The guide retains all **{len(inherited)} distinct bibliography keys** from the baseline report and its five bibliography fragments. It adds **{len(csl)-len(inherited)} entries**, for **{len(csl)} references**. Original duplicate-entry variants and source paths are preserved in [bibliography_catalogue.json](bibliography_catalogue.json). [references.bib](references.bib) supplies the consolidated machine-readable bibliography.\n',
           'An inherited entry is not a statement that its complete proof was independently checked for this guide. Publication, author-posted preprint, project reconstruction and external research note must be distinguished. Chapter 3 identifies the sources newly checked and the scope actually used. The numbered references below preserve the inherited keys so the frozen sources remain searchable.\n']
    for i,e in enumerate(csl,1):
        key=e['id']
        authors=[]
        for a in e.get('author',[]):
            authors.append(a.get('literal') or ' '.join(x for x in [a.get('given',''),a.get('non-dropping-particle',''),a.get('family','')] if x))
        dates=e.get('issued',{}).get('date-parts',[])
        year=str(dates[0][0]) if dates and dates[0] else 'n.d.'
        title=plain(e.get('title',key))
        # Pandoc retains raw TeX inside this mixed prose and math title.
        if key == 'angeltveit2026':
            title=title.replace('n < 2^N', '$n < 2^N$')
        if key == 'ramzy2026':
            title=e['title']
            for expr in (r'L \in [1,2^k]', r'2^{\lceil\log_2(L)\rceil}/2'):
                title=title.replace(expr,'$'+expr+'$')
        where=plain(e.get('container-title',e.get('publisher','')))
        vol=e.get('volume','')
        if vol: where+=' '+str(vol)
        if e.get('page'): where+=', '+str(e['page'])
        url=e.get('URL') or ('https://doi.org/'+e['DOI'] if e.get('DOI') else '')
        scope='Inherited bibliography' if key in inherited else 'Added in this guide'
        if key.startswith('rstation') or key in {'lyapunov2026','sodelin2026','dejesus2026'}:
            scope+='; external research/software note, not automatically a verified dependency'
        body=f"{'; '.join(authors) or 'Author not specified'}. {str(year).rstrip('.')}. *{title}*."
        if where: body+=' '+where+'.'
        if url: body+=f' [Primary/source record]({url}).'
        lines += [f'## [{i}] {key}\n',body+'\n',scope+'.\n']
        note=e.get('note','')
        if note:
            note=plain(note)
            note=re.sub(r'https?://[^\s]+',lambda m:'<'+m.group(0).rstrip('.,;')+'>'+m.group(0)[len(m.group(0).rstrip('.,;')):],note)
            lines.append('Recorded note: '+note+'\n')
    catalogue=dict(snapshot=BASELINE,inherited_unique=len(inherited),additional=len(csl)-len(inherited),
                   total=len(csl),baseline_bibliography_files=paths,canonical=csl,variants=dict(variants))
    return {'references.bib':bib,'bibliography_catalogue.json':json.dumps(catalogue,indent=2,ensure_ascii=False,sort_keys=True)+'\n',
            'parts/12_bibliography.md':'\n'.join(lines).rstrip()+'\n'},catalogue


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--check',action='store_true');args=ap.parse_args()
    files,cat=build()
    for name,text in files.items():
        p=OUT/name
        if args.check:
            if not p.exists() or p.read_text()!=text: raise SystemExit('Stale bibliography: '+str(p))
        else: p.write_text(text)
    print(json.dumps({k:cat[k] for k in ['inherited_unique','additional','total']},indent=2))
if __name__=='__main__':main()
