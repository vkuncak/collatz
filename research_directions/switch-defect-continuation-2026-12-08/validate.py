#!/usr/bin/env python3
"""Replay this research round and verify its frozen source bindings.

Historical research and Lean suites are not replayed. The preceding
report's source manifest is read from its pinned Git snapshot so that
later report editions do not silently redefine this validation's scope.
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
BASELINE = 'b0234f391236798f318f0de75df55c8f0448aee7'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def safe_relative(value):
    path = PurePosixPath(value)
    if path.is_absolute() or '..' in path.parts or path.as_posix() != value:
        raise AssertionError(f'Unsafe logical path: {value}')
    return path


def relocation_map():
    manifest = ROOT / 'historical/relocations.json'
    if not manifest.exists():
        return {}
    data = json.loads(manifest.read_text())['files']
    destinations = set()
    for logical, record in data.items():
        safe_relative(logical)
        destination = safe_relative(record['path']).as_posix()
        if destination in data or destination in destinations:
            raise AssertionError('Chained or duplicate archival destination')
        destinations.add(destination)
    return data


def resolve(logical, relocations):
    safe_relative(logical)
    relative = relocations.get(logical, {}).get('path', logical)
    path = (ROOT / relative).resolve()
    if not path.is_relative_to(ROOT) or not path.is_file():
        raise AssertionError(f'Missing or escaped source: {logical}')
    return path


def run(arguments):
    command = [sys.executable, *arguments]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(f'{arguments[0]} failed:\n{result.stdout}\n{result.stderr}')
    return {'command': ['python', *arguments], 'exit_code': result.returncode,
            'stdout': result.stdout.strip(), 'stderr': result.stderr.strip()}


def main():
    commands = [
        [(REL / 'family/verify_envelope.py').as_posix()],
        [(REL / 'verify_interrupted.py').as_posix(), '--output', (REL / 'interrupted_receipt.json').as_posix()],
        [(REL / 'occupation/verify_occupation_span.py').as_posix()],
        [(REL / 'review/verify_review.py').as_posix()],
    ]
    with ThreadPoolExecutor(max_workers=4) as pool:
        execution = list(pool.map(run, commands))
    relocations = relocation_map()
    receipt_names = ['family/envelope_receipt.json', 'interrupted_receipt.json',
                     'occupation/occupation_span_receipt.json', 'review/review_receipt.json']
    counts, bindings = {}, []
    for name in receipt_names + ['family/interrupted_independent_receipt.json']:
        receipt = json.loads((HERE / name).read_text())
        assert receipt['status'] in ('pass', 'passed'), name
        for logical, expected in receipt.get('sha256', receipt.get('sources', {})).items():
            assert digest(resolve(logical, relocations)) == expected, (name, logical)
            bindings.append({'receipt': name, 'source': logical, 'sha256': expected})
        if name in receipt_names:
            count = receipt.get('assertion_count', receipt.get('assertions'))
            if count is None:
                count = receipt['checks']['total']
            counts[name] = count
    assert sum(counts.values()) == 56877, counts
    review_bindings = {
        'review/ENVELOPE_REVIEW.md': ['family/ENVELOPE_EXCLUSION.md'],
        'review/OCCUPATION_SPAN_REVIEW.md': ['occupation/OCCUPATION_SPAN_VARIATION.md'],
        'family/INTERRUPTED_ENVELOPES_REVIEW.md': [
            'INTERRUPTED_ENVELOPES.md', 'verify_interrupted.py', 'family/interrupted_independent_receipt.json'],
    }
    for review, sources in review_bindings.items():
        content = (HERE / review).read_text()
        for source in sources:
            assert digest(HERE / source) in content, (review, source)

    baseline_manifest = json.loads(subprocess.check_output(
        ['git', 'show', f'{BASELINE}:research_report/source_manifest.json'], cwd=ROOT, text=True))
    for logical, expected in baseline_manifest['sources_sha256'].items():
        assert digest(resolve(logical, relocations)) == expected, logical
    formal_count = declarations = 0
    for logical in baseline_manifest['formal_receipts']:
        receipt = json.loads(resolve(logical, relocations).read_text())
        assert receipt['status'] == 'passed', logical
        declarations += receipt['public_declarations_audited']
        for relative, expected in receipt['sha256'].items():
            artifact = (PurePosixPath(logical).parent / relative).as_posix()
            assert digest(resolve(artifact, relocations)) == expected, artifact
            formal_count += 1
    assert formal_count == 188 and declarations == 464

    links = []
    for path in sorted(HERE.rglob('*.md')):
        for target in re.findall(r'\[[^\]]*\]\(([^)\s]+)\)', path.read_text()):
            if '://' in target or target.startswith('#'):
                continue
            destination = (path.parent / target.split('#', 1)[0]).resolve()
            if destination != HERE / 'validation.json':
                assert destination.is_file(), (path, target)
            links.append({'file': path.relative_to(ROOT).as_posix(), 'target': target})
    marker = re.compile(rb'(?:github' + rb'_pat_[A-Za-z0-9_]{20,}|gh[pousr]_[A-Za-z0-9]{20,})')
    component_files = [p for p in HERE.rglob('*') if p.is_file() and '__pycache__' not in p.parts
                       and p.name not in ('validation.json', 'artifact_manifest.json')]
    for path in component_files:
        assert not marker.search(path.read_bytes()), f'Credential marker in {path.relative_to(ROOT)}'
    manifest = {'baseline_commit': BASELINE, 'scope': 'Original research component; report integration and archive audits are separate.',
                'sha256': {p.relative_to(ROOT).as_posix(): digest(p) for p in sorted(component_files)}}
    (HERE / 'artifact_manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    validation = {
        'status': 'passed', 'date': '2026-12-08', 'baseline_commit': BASELINE,
        'commands': execution, 'finite_assertions': counts, 'total_finite_assertions': sum(counts.values()),
        'independent_rerun_counted_again': False,
        'receipt_source_bindings': bindings, 'review_source_bindings': review_bindings,
        'frozen_integrity': {
            'manifest_from_commit': BASELINE, 'research_snapshot': baseline_manifest['research_snapshot'],
            'source_hashes': len(baseline_manifest['sources_sha256']), 'formal_artifact_hashes': formal_count,
            'formal_receipts': len(baseline_manifest['formal_receipts']), 'historically_audited_lean_declarations': declarations,
            'integrity_only': True,
        },
        'relative_links': links, 'credential_marker_scan_passed': True,
        'component_manifest_sha256': digest(HERE / 'artifact_manifest.json'),
        'limitations': ['Uniform claims have separate ordinary proofs; finite assertions do not prove coverage.',
                        'No historical research or Lean suite was replayed.',
                        'The prescribed-source interval cover, occupation upper bound, and coefficient crossing remain open.',
                        'Later report integration and archival moves have separate validation records.'],
    }
    (HERE / 'validation.json').write_text(json.dumps(validation, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'exact_assertions': sum(counts.values()),
                      'frozen_source_hashes': len(baseline_manifest['sources_sha256']),
                      'formal_artifact_hashes': formal_count, 'relative_links': len(links)}))


if __name__ == '__main__':
    main()
