#!/usr/bin/env python3
"""Fresh reconstruction controls, review bindings and parent preservation."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = 'e731a87a42f0c29361c10958a13299b836807c8e'
DEPTH_SNAPSHOT = 'a0651647de500d94d3e80614b4aecd3d93949fcf'
DEPTH = 'research_directions/renewal-depth-budget-2026-12-08'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    sys.path.insert(0, str(ROOT / 'tools'))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    parent = json.loads(subprocess.check_output(
        ['git', 'show', BASE + ':research_report/source_manifest.json'], cwd=ROOT))
    assert len(parent['sources_sha256']) == 844
    for relative, expected in parent['sources_sha256'].items():
        paths.check_sha256(relative, expected)
    formal = declarations = 0
    for relative in parent['formal_receipts']:
        receipt = json.loads(paths.resolve(relative).read_text())
        assert receipt['status'] == 'passed'
        declarations += receipt['public_declarations_audited']
        for name, expected in receipt['sha256'].items():
            paths.check_sha256((Path(relative).parent / name).as_posix(), expected)
            formal += 1
    assert formal == 188 and declarations == 464
    depth_paths = subprocess.check_output(
        ['git', 'ls-tree', '-r', '--name-only', DEPTH_SNAPSHOT, DEPTH],
        cwd=ROOT, text=True).splitlines()
    assert len(depth_paths) == 7
    depth_hashes = {}
    for relative in depth_paths:
        data = subprocess.check_output(['git', 'show', DEPTH_SNAPSHOT + ':' + relative], cwd=ROOT)
        assert data == (ROOT / relative).read_bytes(), relative
        depth_hashes[relative] = sha(ROOT / relative)

    suites = {}
    for name in ('renewal', 'arithmetic', 'strategy'):
        drivers = list((HERE / name).glob('verify_*.py'))
        assert len(drivers) == 1, (name, drivers)
        run = subprocess.run([sys.executable, str(drivers[0])], cwd=ROOT,
                             capture_output=True, text=True)
        assert run.returncode == 0, (name, run.stdout, run.stderr)
        receipt_path = HERE / name / 'validation.json'
        receipt = json.loads(receipt_path.read_text())
        assert receipt['status'] == 'passed'
        assert receipt['assertions'] == sum(receipt['categories'].values())
        for relative, expected in receipt['sha256'].items():
            assert sha(ROOT / relative) == expected, (name, relative)
        suites[name] = {'driver': str(drivers[0].relative_to(ROOT)),
                        'receipt': str(receipt_path.relative_to(ROOT)),
                        'assertions': receipt['assertions'],
                        'categories': receipt['categories'],
                        'receipt_sha256': sha(receipt_path)}

    reviews = {}
    review_paths = sorted(HERE.rglob('*review.json'))
    assert len(review_paths) == 3
    for path in review_paths:
        record = json.loads(path.read_text())
        assert record['status'] == 'passed'
        bindings = record.get('reviewed_sha256', record.get('source_bindings'))
        assert isinstance(bindings, dict) and bindings
        for relative, expected in bindings.items():
            assert sha(ROOT / relative) == expected, (path, relative)
        reviews[str(path.relative_to(ROOT))] = {
            'sha256': sha(path), 'bound_input_count': len(bindings), 'bindings_verified': True}

    total = sum(record['assertions'] for record in suites.values())
    assert total == 147643
    artifacts = sorted(p for p in HERE.rglob('*') if p.is_file()
                       and p.suffix in ('.md', '.py', '.tex', '.json')
                       and p != HERE / 'validation.json')
    result = {
        'schema_version': 1, 'status': 'passed', 'date': '2026-12-08',
        'branch_base': BASE, 'component': str(HERE.relative_to(ROOT)),
        'recovery': {'fresh_reconstruction': True,
                     'unavailable_local_commit': '61b44857a0f48291e390d610b0877e582c88dbf0',
                     'lost_receipt_counts_reused': False},
        'finite_assertions': {name: record['assertions'] for name, record in suites.items()},
        'total_finite_assertions': total, 'suites': suites, 'reviews': reviews,
        'prior_frozen_source_hashes_verified': 844,
        'published_depth_files_verified': depth_hashes,
        'published_depth_assertions_not_replayed': 23028,
        'historical_formal_artifact_hashes_verified': formal,
        'historical_recorded_public_declarations': declarations,
        'sha256': {str(p.relative_to(ROOT)): sha(p) for p in artifacts},
        'scope': {
            'uniform_ordinary_proofs_separate_from_finite_controls': True,
            'internal_independent_reviews_bound_to_files': True,
            'actual_arbitrary_intercept_mechanical_residence_proved': True,
            'full_formal_switching_tail_real_band_proved': True,
            'full_switching_tail_excluded_as_actual': True,
            'deep_entry_variation_count_proved': True,
            'exact_actual_mersenne_prehistory_proved': True,
            'global_expensive_terminal_dictionary_injection_proved': True,
            'two_sided_generic_word_capacity_proved': True,
            'fixed_prefix_nested_refinements_proved': True,
            'relative_complete_proof_closure_proved': True,
            'formal_small_carry_without_crossing_proved': True,
            'formal_completions_claimed_actual': False,
            'required_source_dictionary_count_proved': False,
            'required_source_weighted_capacity_proved': False,
            'uniform_source_upper_bound_m_over_60_proved': False,
            'unrestricted_central_band_exclusion_proved': False,
            'universal_coefficient_crossing_proved': False,
            'universal_complementary_coverage_proved': False,
            'collatz_conjecture_proved': False,
            'nonbase_full_source_materialized': False,
            'historical_research_suites_replayed': False,
            'lean_replayed': False,
            'external_peer_review_claimed': False,
            'duplicate_reruns_counted_again': False,
        },
        'limitations': [
            'An arbitrary two-level slack alphabet need not have mechanical-factor complexity.',
            'Injectivity does not bound the selected dictionary or supply a small source cover.',
            'Generic two-sided centers are not prescribed-source realizations.',
            'Moving horizon and prehistory lengths are not fixed data across a source cylinder.',
            'Other endpoint bands, totals, parameter classes, crossing and universal coverage remain open.',
            'Lost source bytes, old counts and failed image reads are not current evidence.',
        ],
    }
    (HERE / 'validation.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'finite_assertions': result['finite_assertions'],
                      'total_finite_assertions': total, 'prior_sources': 844,
                      'preserved_depth_files': len(depth_paths),
                      'review_hash_bindings': sum(x['bound_input_count'] for x in reviews.values())}, indent=2))

if __name__ == '__main__':
    main()
