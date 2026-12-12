#!/usr/bin/env python3
"""Check guide completeness, links, generated files, PDF and preservation scope."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote,urlsplit
import fitz
import catalogue
import bibliography
import build

ROOT,OUT=catalogue.ROOT,catalogue.OUT
ALLOWED={'AGENTS.md','README.md','CONTINUATION.md','research_directions/BRANCHES.md','research_report/README.md'}


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def walk(value):
    if isinstance(value,dict):
        yield value
        for v in value.values():yield from walk(v)
    elif isinstance(value,list):
        for v in value:yield from walk(v)


def main():
    for builder in [catalogue.build,bibliography.build]:
        files,*_=builder()
        for name,text in files.items():
            p=OUT/name
            assert p.exists() and p.read_text()==text, f'Stale generated file: {name}'
    guide=OUT/'collatz_research_guide.md'
    text=guide.read_text()
    assert text==build.assembled(),'Assembled guide differs from its chapter sources'
    ast=json.loads(subprocess.run(['pandoc',str(guide),'-f','markdown+tex_math_single_backslash+raw_tex','-t','json'],capture_output=True,text=True,check=True).stdout)
    links=[v['c'][-1][0] for v in walk(ast) if v.get('t')=='Link']
    local=[];external=[];broken=[]
    for target in links:
        parsed=urlsplit(target)
        if parsed.scheme or parsed.netloc:
            external.append(target);continue
        if not parsed.path:continue
        path=(OUT/unquote(parsed.path)).resolve()
        local.append(target)
        if not path.exists():broken.append(target)
    assert not broken,'Broken relative links: '+repr(sorted(set(broken)))
    claims=json.loads((OUT/'guide_theorems.json').read_text())
    ids={x['id'] for x in claims['statements']}
    assert len(ids)==claims['count']
    refs=set(re.findall(r'(?:Theorem|Corollary|Proposition|Lemma)\s+([A-Z]\d+)\b',text))
    assert refs<=ids,'Undefined local result references: '+repr(refs-ids)
    for name in build.PARTS[:9]:
        s=(OUT/'parts'/name).read_text()
        for line in s.splitlines():
            if not line.startswith(chr(96)*3):
                assert line.count(chr(96)) % 2 == 0, f'Unbalanced inline code in {name}: {line[:90]}'
        assert s.count('$$')%2==0,'Unbalanced display delimiters: '+name
        assert not re.search(r'^#{1,3}.*(?:TODO|TBD|\.x\.)',s,re.M),'Unfinished section: '+name
    manifest=json.loads((OUT/'source_manifest.json').read_text())
    changed=[]
    for r in manifest['files']:
        p=ROOT/r['path']
        assert p.exists(),'Missing inherited file: '+r['path']
        if digest(p)!=r['sha256']:changed.append(r['path'])
    assert set(changed)<=ALLOWED,'Inherited research changed: '+repr(set(changed)-ALLOWED)
    for p in OUT.rglob('*'):
        if not p.is_file() or 'build' in p.relative_to(OUT).parts or '__pycache__' in p.parts:continue
        if p.suffix in {'.md','.tex','.py','.lua','.json','.bib','.txt'}:
            assert not re.search(rb'github_pat_[A-Za-z0-9_]{30,}|ghp_[A-Za-z0-9]{30,}',p.read_bytes()),'Credential-like text in '+str(p)
    pdf=OUT/'collatz_research_guide.pdf'
    doc=fitz.open(pdf)
    content='\n'.join(page.get_text() for page in doc)
    assert len(doc)>20,'Unexpectedly short PDF'
    assert 'Collatz' in content and 'Bibliography' in content
    assert '\ufffd' not in content,'Replacement glyph in PDF text'
    assert not any(s in content for s in ('âĘŠ', 'âĂŞ')), 'Misencoded arrow or dash in PDF'
    summary=json.loads((OUT/'build_summary.json').read_text())
    assert summary['pdf_sha256']==digest(pdf),'PDF differs from its build record'
    for name,expected in summary['render_inputs'].items():
        assert digest(OUT/name)==expected,'Render input changed since PDF build: '+name
    assert summary['overfull_box_count']==0,'Recorded overfull boxes'
    assert summary['missing_character_count']==0,'Recorded missing glyphs'
    assert not summary['unresolved_references'] and not summary['undefined_controls'],'Recorded build error'
    logpath=OUT/'build'/'collatz_research_guide.log'
    if logpath.exists():
        assert digest(logpath)==summary['log_sha256'],'Local log differs from final build record'
        log=logpath.read_text(errors='replace')
        for pattern in ['Undefined control sequence','Missing character:','LaTeX Error:','Package .* Error:',r'There were undefined references']:
            assert not re.search(pattern,log),'PDF build problem: '+pattern
    overfull=[]
    result=json.loads((OUT/'report_results.json').read_text())
    report=dict(date=catalogue.STAMP,baseline=catalogue.BASELINE,
        guide_words=len(text.split()),guide_result_statements=claims['count'],pdf_pages=len(doc),
        baseline_files=manifest['file_count'],components=manifest['component_count'],
        inherited_files_unchanged=manifest['file_count']-len(changed),changed_active_navigation_files=changed,
        report_input_tex_files=len(result['input_order']),report_statement_environments=result['statement_count'],
        report_proof_environments=result['proof_count'],uncompiled_report_sections=result['uncompiled_section_files'],
        relative_link_occurrences_checked=len(local),unique_relative_links=len(set(local)),
        external_link_occurrences=len(external),broken_relative_links=[],overfull_boxes=[],
        guide_markdown_sha256=digest(guide),guide_pdf_sha256=digest(pdf),
        proof_scope='Documentation and catalogue checks. The new Lean project and research controls were tested separately. No historical suite replay.',
        artifact_hashes={str(p.relative_to(OUT)):digest(p) for p in sorted(OUT.rglob('*'))
                        if p.is_file() and 'build' not in p.relative_to(OUT).parts and '__pycache__' not in p.parts
                        and p.name not in {'guide_validation.json','PUBLICATION.md','VERIFICATION.md'}})
    (OUT/'guide_validation.json').write_text(json.dumps(report,indent=2,ensure_ascii=False,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ['guide_words','guide_result_statements','pdf_pages','baseline_files','components',
        'inherited_files_unchanged','changed_active_navigation_files','report_statement_environments','report_proof_environments',
        'relative_link_occurrences_checked','unique_relative_links','overfull_boxes']},indent=2))

if __name__=='__main__':main()
