#!/usr/bin/env python3
"""Replay the new finite controls and check frozen dependencies.

The old report manifest is read from the exact main baseline. Later report
integration therefore cannot redefine the scope of this research round.
Historical Python suites and Lean are not replayed by this driver.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REL = HERE.relative_to(ROOT)
BASELINE = '2276b243f2dfa5555e2abce3d4abfb1e8b108393'
sys.path.insert(0, str(ROOT/'tools'))
from repository_paths import RepositoryPaths


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(relative):
    command = [sys.executable, str(REL/relative)]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(f'{relative} failed:\n{result.stdout}\n{result.stderr}')
    return {'command':['python',str(REL/relative)], 'exit_code':0,
            'stdout':result.stdout.strip(), 'stderr':result.stderr.strip()}


def main():
    drivers = ['cover/verify_cap_covers.py', 'dynamics/verify_order_rigidity.py',
               'source/verify_source_support.py', 'verify_prime_escape.py']
    with ThreadPoolExecutor(max_workers=4) as pool:
        execution = list(pool.map(run, drivers))
    paths = RepositoryPaths(ROOT)
    receipt_names = ['cover/cap_cover_receipt.json','dynamics/order_receipt.json',
                     'source/source_support_receipt.json','prime_escape_receipt.json']
    counts, bindings = {}, []
    for name in receipt_names:
        receipt = json.loads((HERE/name).read_text())
        assert receipt['status'] == 'passed', name
        counts[name] = receipt['assertions']
        for relative, expected in receipt['source_sha256'].items():
            paths.check_sha256(relative, expected)
            bindings.append({'receipt':name,'source':relative,'sha256':expected})
    assert sum(counts.values()) == 1294252, counts

    reviews = {
        'dynamics/ORDER_REVIEW.md':['dynamics/ORDER_RIGIDITY_AND_RETURNS.md'],
        'dynamics/CAP_COVER_REVIEW.md':['cover/CANONICAL_CAP_COVERS.md',
            'cover/verify_cap_covers.py','cover/cap_cover_receipt.json'],
        'review/SOURCE_SUPPORT_REVIEW.md':['source/SHALLOW_PRIME_SUPPORT.md',
            'source/verify_source_support.py','source/source_support_receipt.json'],
        'review/PRIME_ESCAPE_REVIEW.md':['NEAR_TARGET_PRIME_ESCAPE.md','SOURCES.md',
            'verify_prime_escape.py','prime_escape_receipt.json'],
    }
    for review, sources in reviews.items():
        content = (HERE/review).read_text()
        for relative in sources:
            assert digest(HERE/relative) in content, (review,relative)

    old = json.loads(subprocess.check_output(
        ['git','show',BASELINE+':research_report/source_manifest.json'],
        cwd=ROOT,text=True))
    for relative, expected in old['sources_sha256'].items():
        paths.check_sha256(relative, expected)
    formal_count = declarations = 0
    for relative in old['formal_receipts']:
        receipt = json.loads(paths.resolve(relative).read_text())
        assert receipt['status'] == 'passed'
        declarations += receipt['public_declarations_audited']
        for name, expected in receipt['sha256'].items():
            artifact = (PurePosixPath(relative).parent/name).as_posix()
            paths.check_sha256(artifact, expected)
            formal_count += 1
    assert len(old['sources_sha256']) == 745
    assert formal_count == 188 and declarations == 464

    links = []
    for path in sorted(HERE.rglob('*.md')):
        for target in re.findall(r'\[[^\]]*\]\(([^)\s]+)\)',path.read_text()):
            if '://' in target or target.startswith('#'):
                continue
            resolved = (path.parent/target.split('#',1)[0]).resolve()
            if resolved != HERE/'validation.json':
                assert resolved.is_file(), (path,target)
            links.append({'file':path.relative_to(ROOT).as_posix(),'target':target})
    marker = re.compile(rb'(?:github'+rb'_pat_[A-Za-z0-9_]{20,}|gh[pousr]_[A-Za-z0-9]{20,})')
    component_files = [p for p in HERE.rglob('*') if p.is_file()
                       and '__pycache__' not in p.parts
                       and p.name not in ('validation.json','artifact_manifest.json')]
    for path in component_files:
        assert not marker.search(path.read_bytes()), str(path.relative_to(ROOT))
    manifest = {
        'baseline_commit':BASELINE,
        'scope':'Frozen research component; report integration has a separate validation record.',
        'sha256':{p.relative_to(ROOT).as_posix():digest(p) for p in sorted(component_files)},
    }
    (HERE/'artifact_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    validation = {
        'status':'passed','date':'2026-12-08','baseline_commit':BASELINE,
        'commands':execution,'finite_assertions':counts,
        'total_finite_assertions':sum(counts.values()),
        'review_reruns_counted_again':False,
        'receipt_source_bindings':bindings,'review_source_bindings':reviews,
        'frozen_integrity':{
            'manifest_from_commit':BASELINE,'research_snapshot':old['research_snapshot'],
            'source_hashes':len(old['sources_sha256']),
            'formal_artifact_hashes':formal_count,'formal_receipts':len(old['formal_receipts']),
            'historically_audited_lean_declarations':declarations,'integrity_only':True},
        'relative_links':links,'credential_marker_scan_passed':True,
        'component_manifest_sha256':digest(HERE/'artifact_manifest.json'),
        'external_inputs':{
            'new':'Beukers--Schlickewei Theorem 1.1; published bound checked in the primary author manuscript, with explicit coefficient-pair rank cost.',
            'inherited':'Rhin separation as already attributed by the report; original-source access limitation retained.',
            'proved_or_formalized_by_finite_checks':False},
        'limitations':[
            'Uniform conclusions have separate ordinary proofs and explicitly attributed external inputs.',
            'The cover algorithms diagnose a supplied prefix; they do not force a cover for the prescribed source.',
            'Prime support and escape are necessary survivor conditions; no contrary source-specific upper bound is proved.',
            'No nonbase full residual trajectory, historical research suite, or Lean suite was replayed.',
            'Later report integration has its own compilation, source, and visual validation.'],
    }
    (HERE/'validation.json').write_text(json.dumps(validation,indent=2)+'\n')
    print(json.dumps({'status':'passed','exact_assertions':sum(counts.values()),
                      'frozen_source_hashes':len(old['sources_sha256']),
                      'formal_artifact_hashes':formal_count,'relative_links':len(links)}))


if __name__ == '__main__':
    main()
