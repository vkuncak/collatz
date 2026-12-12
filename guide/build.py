#!/usr/bin/env python3
"""Assemble the complete guide and build its PDF without changing the report."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import catalogue
import bibliography

ROOT, OUT = catalogue.ROOT, catalogue.OUT
BUILD = OUT/'build'
PARTS = ['01_problem_and_reading.md','02_shared_language.md','03_literature.md',
         '04_sufficient_set.md','05_mersenne_endpoint.md','06_density.md',
         '07_symbolic_termination.md','08_project_record.md','09_resuming.md',
         '10_source_index.md','11_report_result_index.md','12_bibliography.md']


def assembled():
    chunks=[];toc=[]
    for number,name in enumerate(PARTS,1):
        raw=(OUT/'parts'/name).read_text()
        subsection=0
        lines=[]
        for line in raw.splitlines():
            if line.startswith('# '):
                title=re.sub(r'^\d+\.\s*','',line[2:])
                title=f'{number}. {title}'
                slug=re.sub(r'[^\w\s-]','',title.lower())
                slug=re.sub(r'\s+','-',slug)
                toc.append(f'{number}. [{title.split(". ",1)[1]}](#{slug})')
                line='# '+title
            elif line.startswith('## '):
                subsection+=1
                title=re.sub(r'^\d+\.(?:\d+|x)\.?\s*','',line[3:])
                line=f'## {number}.{subsection}. {title}'
            lines.append(line)
        chunks.append('\n'.join(lines).strip())
    front='''---
title: "Collatz: A Research Guide and Continuation Handbook"
subtitle: "Foundations, conditional theorems, literature, and the complete project record"
author: "Collatz Research Project"
date: "12 December 2026"
lang: en
---

**Collatz remains unproved.** This guide distinguishes established results, implications with open premises, and finite evidence.

**12 December edition.** Start with Chapters 3 and 4 for the landing map and its sparse first return. Chapter 6 explains the role of modified maps and the new counting argument. For the finite interval proof and the computational cost, see §§3.10 and 4.30. The companion report gives the detailed arguments in Parts VIII–X.[^guide-source-snapshot]

[^guide-source-snapshot]: The guide catalogues the report checkpoint at `b1259e77e5164b436bc9c23fdebc13180fd88f77`.

## Reading map

'''
    return front+'\n'.join(toc)+'\n\n'+'\n\n'.join(chunks)+'\n'


def write_generated():
    for builder in [catalogue.build,bibliography.build]:
        generated,*_=builder()
        for name,text in generated.items():
            p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
    text=assembled()
    (OUT/'collatz_research_guide.md').write_text(text)
    claims=[]
    for m in re.finditer(r'^\*\*((?:Theorem|Corollary|Proposition|Lemma)\s+([A-Z]\d+)[^\n]*?)\*\*',text,re.M):
        claims.append(dict(id=m.group(2),heading=m.group(1),line=text[:m.start()].count('\n')+1))
    ids=[x['id'] for x in claims]
    if len(ids)!=len(set(ids)):raise ValueError('Duplicate guide theorem identifier')
    (OUT/'guide_theorems.json').write_text(json.dumps(dict(snapshot=catalogue.BASELINE,count=len(claims),statements=claims),indent=2,ensure_ascii=False)+'\n')
    return text,claims


def run(cmd,log):
    with log.open('w') as f:
        env=os.environ.copy()
        env['TECTONIC_CACHE_DIR']=str(BUILD/'tectonic-cache')
        p=subprocess.run(cmd,cwd=OUT,env=env,stdout=f,stderr=subprocess.STDOUT)
    if p.returncode:
        print(log.read_text()[-5000:])
        raise SystemExit(f'Build failed ({p.returncode}); see {log}')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--markdown-only',action='store_true')
    args=ap.parse_args()
    BUILD.mkdir(exist_ok=True)
    text,claims=write_generated()
    if not args.markdown_only:
        run(['pandoc','collatz_research_guide.md','--from=markdown+tex_math_single_backslash+raw_tex',
             '--to=latex','--standalone','--toc','--toc-depth=1','--top-level-division=chapter',
             '--metadata=documentclass:report','--variable=fontsize:11pt','--variable=papersize:a4',
             '--variable=geometry:margin=25mm','--variable=colorlinks:true',
             '--variable=linkcolor:MidnightBlue','--variable=urlcolor:MidnightBlue',
             '--include-in-header=header.tex','--lua-filter=pdf_links.lua',
             '--output=build/collatz_research_guide.tex'],BUILD/'pandoc.log')
        if shutil.which('tectonic'):
            run(['tectonic','--keep-logs','--keep-intermediates','--outdir','build',
                 'build/collatz_research_guide.tex'],BUILD/'compiler.log')
        elif shutil.which('latexmk'):
            run(['latexmk','-pdf','-interaction=nonstopmode','-halt-on-error','-outdir=build',
                 'build/collatz_research_guide.tex'],BUILD/'compiler.log')
        else: raise SystemExit('Install Tectonic or a complete LaTeX installation with latexmk.')
        shutil.copyfile(BUILD/'collatz_research_guide.pdf',OUT/'collatz_research_guide.pdf')
        log=(BUILD/'collatz_research_guide.log').read_text(errors='replace')
        hash_file=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
        summary=dict(date=catalogue.STAMP,baseline=catalogue.BASELINE,
            compiler='tectonic' if shutil.which('tectonic') else 'latexmk',
            pandoc_version=subprocess.run(['pandoc','--version'],capture_output=True,text=True,check=True).stdout.splitlines()[0],
            pdf_sha256=hash_file(OUT/'collatz_research_guide.pdf'),
            tex_sha256=hash_file(BUILD/'collatz_research_guide.tex'),
            log_sha256=hash_file(BUILD/'collatz_research_guide.log'),
            render_inputs={name:hash_file(OUT/name) for name in ['collatz_research_guide.md','header.tex','pdf_links.lua']},
            overfull_box_count=log.count('Overfull'),underfull_box_count=log.count('Underfull'),
            missing_character_count=log.count('Missing character:'),
            unresolved_references=('There were undefined references' in log),
            undefined_controls=('Undefined control sequence' in log))
        (OUT/'build_summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    print(json.dumps(dict(markdown_words=len(text.split()),guide_statements=len(claims),
                          markdown_sha256=hashlib.sha256(text.encode()).hexdigest(),
                          pdf_built=not args.markdown_only),indent=2))

if __name__=='__main__':main()
