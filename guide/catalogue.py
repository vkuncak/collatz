#!/usr/bin/env python3
"""Rebuild the guide's exact, versioned source and report-result catalogues.

Reads Git objects at BASELINE, never the evolving working tree. This is an
index and preservation tool, not a mathematical proof checker.
"""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'guide'
BASELINE = 'fd7a73bc099b11c8e57a134a18887daa99a6d1e4'
STAMP = '2026-12-13'
BT = chr(96)


def git(*args, data=None):
    return subprocess.run(['git', '-C', str(ROOT), *args], input=data,
                          check=True, stdout=subprocess.PIPE).stdout


def get_sources():
    records = []
    for item in git('ls-tree', '-r', '-l', '-z', BASELINE).split(b'\0'):
        if not item:
            continue
        meta, name = item.split(b'\t', 1)
        # The guide catalogues its inputs, excluding its own previous outputs.
        if name.startswith(b'guide/'):
            continue
        mode, kind, blob, size = meta.split()
        if kind != b'blob':
            raise ValueError(f'Non-blob tree entry: {name!r}')
        records.append(dict(path=name.decode(), mode=mode.decode(),
                            git_blob=blob.decode(), size=int(size)))
    objects = git('cat-file', '--batch', data=('\n'.join(r['git_blob'] for r in records)+'\n').encode())
    contents = {}
    offset = 0
    for r in records:
        eol = objects.index(b'\n', offset)
        blob, kind, size = objects[offset:eol].split()
        assert blob.decode() == r['git_blob'] and kind == b'blob'
        start, end = eol + 1, eol + 1 + int(size)
        raw = objects[start:end]
        assert objects[end:end+1] == b'\n' and len(raw) == r['size']
        r['sha256'] = hashlib.sha256(raw).hexdigest()
        r['component'] = component(r['path'])
        r['kind'] = file_kind(r['path'])
        contents[r['path']] = raw
        offset = end + 1
    assert offset == len(objects)
    return records, contents


def component(path):
    ps = path.split('/')
    if len(ps) == 1:
        return '(root)'
    if ps[0] in {'research_directions', 'collatz_ordinal'} and len(ps) >= 3:
        return '/'.join(ps[:2])
    if ps[0] == 'historical' and len(ps) >= 3:
        return '/'.join(ps[:2])
    if ps[0] == 'research_report' and len(ps) >= 3:
        return '/'.join(ps[:2])
    return ps[0]


def file_kind(path):
    ext = PurePosixPath(path).suffix.lower()
    return {'.md': 'narrative', '.tex': 'TeX', '.bib': 'bibliography',
            '.lean': 'Lean', '.py': 'Python', '.json': 'data or receipt',
            '.log': 'log', '.txt': 'text', '.pdf': 'PDF',
            '.html': 'HTML'}.get(ext, ext.removeprefix('.') or 'other')


def chapter(comp):
    if comp == 'lean':
        return '2, 4, 6, 7, 9'
    if comp.startswith('research_directions/'):
        name = comp.split('/')[1]
        if name.startswith(('inverse-competition-', 'optimal-prefixes-')):
            return '3, 4, 6, 8, 9'
        if name.startswith(('adjacent-runs-', 'three-halvings-', 'odd-landing-', 'shifted-runs-')):
            return '4, 6, 9'
        if name.startswith('certified-prefix-'):
            return '3, 4, 9'
        if name.startswith(('landing-dynamics-', 'index-restrictions-', 'sparse-formalization-', 'sparse-descent-')):
            return '3, 4, 6, 9'
        if name.startswith(('survivor-constraints-', 'affine-coalescence-')):
            return '4–6, 9'
        if any(w in name for w in ['sufficient-set', 'annulus', 'sequence-existence']):
            return '4; 7'
        if any(w in name for w in ['offset', 'first-passage']):
            return '6'
        if any(w in name for w in ['strategy-assessment', 'report-reassessment', 'session-recovery']):
            return '8; 9'
        if 'related-work' in name:
            return '3; 8'
        if 'tree-approximation' in name or 'orbit-code' in name:
            return '5; 7'
        return '5'
    if comp.startswith('collatz_ordinal/'):
        name = comp.split('/')[1]
        if any(w in name for w in ['density']):
            return '6; 7'
        if any(w in name for w in ['actual_parity', 'arithmetic_reductions', 'arithmetic_rounds', 'parity_gap']):
            return '4; 5; 7'
        return '7; 8'
    return {'complex-explorer': '8', 'research_report': 'all',
            'research_report/sections': 'all', '(root)': '1; 9',
            'tools': '9'}.get(comp, '8; 9')


def strip_comments(s):
    # Replace comments by spaces, preserving every original character offset.
    lines = []
    for line in s.splitlines(keepends=True):
        cut = None
        for m in re.finditer('%', line):
            n = 0
            j = m.start()-1
            while j >= 0 and line[j] == '\\':
                n += 1
                j -= 1
            if n % 2 == 0:
                cut = m.start()
                break
        if cut is not None:
            line = line[:cut] + ''.join('\n' if c == '\n' else ' ' for c in line[cut:])
        lines.append(line)
    return ''.join(lines)


def optional_title(clean, pos):
    i = pos
    while i < len(clean) and clean[i].isspace():
        i += 1
    if i >= len(clean) or clean[i] != '[':
        return None
    depth, j = 1, i+1
    while j < len(clean) and depth:
        if clean[j] == '[':
            depth += 1
        elif clean[j] == ']':
            depth -= 1
        j += 1
    if depth:
        raise ValueError('Unclosed optional theorem title')
    return re.sub(r'\s+', ' ', clean[i+1:j-1]).strip()


def report_catalogue(contents):
    visited, stack, ordering = set(), [], []
    inputs = []
    def visit(path):
        if path in stack:
            raise ValueError(f'Recursive TeX include: {path}')
        if path not in contents:
            raise ValueError(f'Missing TeX input: {path}')
        if path in visited:
            raise ValueError(f'Repeated TeX input needs explicit handling: {path}')
        stack.append(path)
        visited.add(path)
        ordering.append(path)
        s = strip_comments(contents[path].decode())
        for m in re.finditer(r'\\(?:input|include)\{([^{}]+)\}', s):
            q = m.group(1)
            if not q.endswith('.tex'):
                q += '.tex'
            q = str(PurePosixPath('research_report') / q)
            inputs.append(dict(parent=path, child=q))
            visit(q)
        stack.pop()
    visit('research_report/main.tex')
    statements, proofs = [], []
    envs = {'theorem','lemma','proposition','corollary','definition','remark','example','proof'}
    for path in ordering:
        raw = contents[path].decode()
        clean = strip_comments(raw)
        tokens = list(re.finditer(r'\\(begin|end)\{('+'|'.join(sorted(envs))+r')\}', clean))
        opened = []
        matches = []
        for t in tokens:
            action, kind = t.groups()
            if action == 'begin':
                opened.append((kind,t))
            else:
                if not opened or opened[-1][0] != kind:
                    raise ValueError(f'Unbalanced result environment in {path}:{t.start()}')
                _, start = opened.pop()
                matches.append((start,t))
        if opened:
            raise ValueError(f'Unclosed result environment in {path}')
        local = []
        for start,end in sorted(matches,key=lambda pair:pair[0].start()):
            kind = start.group(2)
            body = raw[start.start():end.end()]
            item = dict(id=f'{path}#{kind}-{raw[:start.start()].count(chr(10))+1}',
                        source=path, line=raw[:start.start()].count('\n')+1,
                        environment=kind, title_tex=optional_title(clean,start.end()),
                        labels=re.findall(r'\\label\{([^{}]+)\}',clean[start.start():end.end()]),
                        tex=body, source_sha256=hashlib.sha256(contents[path]).hexdigest(),
                        status='Inherited source statement; hypotheses and proof scope are not reclassified by this index.')
            (proofs if kind == 'proof' else statements).append(item)
            local.append((start.start(),end.end(),item))
        for i,(start,end,item) in enumerate(local[:-1]):
            nxt_start,_,nxt = local[i+1]
            if item['environment'] != 'proof' and nxt['environment'] == 'proof' and not clean[end:nxt_start].strip():
                item['immediately_following_proof_id'] = nxt['id']
    labels = [x for item in statements+proofs for x in item['labels']]
    duplicate_labels = [k for k,v in collections.Counter(labels).items() if v > 1]
    if duplicate_labels:
        raise ValueError(f'Duplicate result labels: {duplicate_labels}')
    all_sections = {p for p in contents if p.startswith('research_report/sections/') and p.endswith('.tex')}
    return dict(snapshot=BASELINE, date=STAMP,
                scope='Literal statement/proof environments in the current compiled report input graph. This is not a new proof audit.',
                input_order=ordering, input_edges=inputs,
                uncompiled_section_files=sorted(all_sections-visited),
                statement_count=len(statements), proof_count=len(proofs),
                environment_counts=dict(sorted(collections.Counter(x['environment'] for x in statements).items())),
                statements=statements, proofs=proofs)


def clean_heading(s):
    s = re.sub(r'\\(?:label|cite\w*)\{[^{}]*\}', '', s)
    return s.replace('|', '/').replace('\n',' ').strip()


def build():
    records, contents = get_sources()
    groups = collections.defaultdict(list)
    for r in records:
        groups[r['component']].append(r)
    components = []
    for group, entries in sorted(groups.items()):
        paths = [r['path'] for r in entries]
        priority = ['README.md','RESULTS.md','THEOREMS.md','OVERVIEW.md','STATUS.md','SPEC.md','VERIFICATION.md']
        candidates = [p for base in priority for p in paths if PurePosixPath(p).name == base]
        if group == '(root)':
            candidates = ['CONTINUATION.md'] + candidates
        entry = candidates[0] if candidates else next((p for p in paths if p.endswith('.md')), paths[0])
        text = contents[entry].decode(errors='replace') if entry.endswith(('.md','.tex','.txt')) else ''
        head = re.search(r'^#\s+(.+)$', text, re.M)
        components.append(dict(component=group, count=len(entries), entrypoint=entry,
                               title=head.group(1) if head else group,
                               guide_chapters=chapter(group)))
    manifest = dict(snapshot=BASELINE, date=STAMP,
                    scope='All tracked baseline files outside guide/, whose own inputs and outputs are indexed separately by guide_validation.json.',
                    file_count=len(records), total_bytes=sum(r['size'] for r in records),
                    component_count=len(components), components=components, files=records)
    results = report_catalogue(contents)
    intro = [f'# Baseline source index\n',f'Snapshot: {BT}{BASELINE}{BT}. Generated for {STAMP}.\n',
             f'This lists all **{len(records):,} tracked baseline files**. Each exact byte count, Git blob and SHA-256 is retained in [source_manifest.json](source_manifest.json). The count excludes the guide directory to avoid indexing the preceding edition of this guide.\n']
    for comp in components:
        intro += [f"## {comp['component']}\n", f"Entry point: [{clean_heading(comp['title'])}](../{comp['entrypoint']}). Guide chapters: {comp['guide_chapters']}.\n"]
        for item in groups[comp['component']]:
            intro.append(f"- [{item['path']}](../{item['path']}) ({item['kind']}; {item['size']:,} bytes).")
        intro.append('')
    compact = ['# Complete component register\n',
               f'This register covers every one of the **{len(records):,} tracked files outside the guide directory** at baseline {BT}{BASELINE}{BT}, grouped into **{len(components)} components**. It includes retained historical and generated artifacts, not just active research. Counts are files, not independent results.\n',
               'The companion [source_index.md](source_index.md) lists every file; [source_manifest.json](source_manifest.json) records its Git blob, byte count and SHA-256. Chapter references are navigation hints, not a claim that the guide reproduces every specialized proof.\n']
    for prefix,title in [('(root)','Root and operational files'),('research_directions','Research directions'),('collatz_ordinal','Original arithmetic and termination program'),('research_report','Report and report history'),('historical','Historical archive'),('other','Additional components')]:
        selected = [c for c in components if (c['component']==prefix or c['component'].startswith(prefix+'/'))] if prefix!='other' else [c for c in components if c['component'].split('/')[0] not in {'(root)','research_directions','collatz_ordinal','research_report','historical'}]
        if not selected:
            continue
        compact += [f'## {title}\n','| Component and entry point | Files | Guide |','|---|---:|---|']
        for c in selected:
            label=c['component'].removeprefix(prefix+'/')
            compact.append(f"| [{label}](../{c['entrypoint']}) | {c['count']} | {c['guide_chapters']} |")
        compact.append('')
    index = ['# Report result register\n',
             f'The input graph of the 13 December report contains **{len(results["input_order"])} TeX files**, **{results["statement_count"]} statement environments** and **{results["proof_count"]} proof environments**. Definitions, examples and remarks are included among statements; these counts are not theorem or verification counts.\n',
             'This index preserves names, labels and source locations. [report_results.json](report_results.json) additionally contains the complete original TeX of every indexed statement and proof, at the baseline commit. It does not promote conditional implications, observations or definitions to unconditional theorems. Read the surrounding source for notation and hypotheses.\n']
    by_source=collections.defaultdict(list)
    for item in results['statements']:
        by_source[item['source']].append(item)
    for path in results['input_order']:
        if path not in by_source:
            continue
        index += [f'## {PurePosixPath(path).stem.replace("_"," ")}\n',f'[Complete source](../{path}).\n']
        for item in by_source[path]:
            label=', '.join(BT+x+BT for x in item['labels']) or 'unlabelled'
            title=clean_heading(item['title_tex'] or '(no optional title)')
            index.append(f"- **{item['environment'].capitalize()}: {title}.** {label}.")
        index.append('')
    if results['uncompiled_section_files']:
        index += ['## TeX sections outside the compiled input graph\n']+[f'- [{p}](../{p}).' for p in results['uncompiled_section_files']]+['']
    def j(obj):
        return json.dumps(obj,ensure_ascii=False,indent=2,sort_keys=True)+'\n'
    return {'source_manifest.json':j(manifest), 'source_index.md':'\n'.join(intro).rstrip()+'\n',
            'report_results.json':j(results), 'report_results.md':'\n'.join(index).rstrip()+'\n',
            'parts/10_source_index.md':'\n'.join(compact).rstrip()+'\n',
            'parts/11_report_result_index.md':'\n'.join(index).rstrip()+'\n'}, manifest, results


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='Check generated files without modifying them.')
    args=parser.parse_args()
    files,manifest,results=build()
    for name,data in files.items():
        target=OUT/name
        if args.check:
            if not target.exists() or target.read_text()!=data:
                raise SystemExit(f'Stale catalogue: {target}')
        else:
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_text(data)
    print(json.dumps(dict(snapshot=BASELINE,files=manifest['file_count'],components=manifest['component_count'],
                          report_input_files=len(results['input_order']),statements=results['statement_count'],
                          proofs=results['proof_count'],environments=results['environment_counts'],
                          uncompiled_sections=results['uncompiled_section_files'],check=args.check),indent=2))

if __name__=='__main__':
    main()
