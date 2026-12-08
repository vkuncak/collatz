#!/usr/bin/env python3
"""Verify new bounded-entry controls and their frozen dependencies."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = '29954f07112df5041d64955940ec773968b32b8e'
REPORT_BASE = 'e5fdc6e6b1719fa95c56d07cd08390aa83325a0d'
PARENT_DIR = 'research_directions/changing-slack-renewals-2026-12-08'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    sys.path.insert(0, str(ROOT / 'tools'))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    manifest = json.loads(subprocess.check_output(
        ['git', 'show', REPORT_BASE + ':research_report/source_manifest.json'], cwd=ROOT))
    assert len(manifest['sources_sha256']) == 876
    for name, expected in manifest['sources_sha256'].items():
        paths.check_sha256(name, expected)
    formal = declarations = 0
    for name in manifest['formal_receipts']:
        receipt = json.loads(paths.resolve(name).read_text())
        assert receipt['status'] == 'passed'
        declarations += receipt['public_declarations_audited']
        for relative, expected in receipt['sha256'].items():
            paths.check_sha256((Path(name).parent / relative).as_posix(), expected)
            formal += 1
    assert formal == 188 and declarations == 464
    frozen = subprocess.check_output(
        ['git', 'ls-tree', '-r', '--name-only', PARENT, PARENT_DIR], cwd=ROOT, text=True).splitlines()
    assert len(frozen) == 25
    frozen_hashes = {}
    for name in frozen:
        data = subprocess.check_output(['git', 'show', PARENT + ':' + name], cwd=ROOT)
        assert data == (ROOT / name).read_bytes(), name
        frozen_hashes[name] = sha(ROOT / name)

    suites = {}
    for name in ('arithmetic', 'dynamics', 'strategy'):
        drivers = list((HERE / name).glob('verify_*.py'))
        assert len(drivers) == 1
        receipt_path = HERE / name / 'validation.json'
        reviewed_bytes = receipt_path.read_bytes()
        run = subprocess.run([sys.executable, str(drivers[0])], cwd=ROOT,
                             capture_output=True, text=True)
        assert run.returncode == 0, (name, run.stdout, run.stderr)
        assert receipt_path.read_bytes() == reviewed_bytes, name
        receipt = json.loads(reviewed_bytes)
        assert receipt['status'] == 'passed'
        assert receipt['assertions'] == sum(receipt['categories'].values())
        for relative, expected in receipt['sha256'].items():
            assert sha(ROOT / relative) == expected, relative
        suites[name] = {'driver': str(drivers[0].relative_to(ROOT)),
                        'receipt': str(receipt_path.relative_to(ROOT)),
                        'receipt_sha256': sha(receipt_path),
                        'receipt_unchanged_by_rerun': True,
                        'assertions': receipt['assertions'],
                        'categories': receipt['categories']}

    reviews = {}
    review_paths = sorted(HERE.rglob('*review.json'))
    assert len(review_paths) == 3
    for path in review_paths:
        record = json.loads(path.read_text())
        assert record['status'] == 'passed'
        bindings = record['reviewed_sha256']
        assert bindings
        for relative, expected in bindings.items():
            assert sha(ROOT / relative) == expected, (str(path), relative)
        reviews[str(path.relative_to(ROOT))] = {
            'sha256': sha(path), 'bound_input_count': len(bindings), 'bindings_verified': True}
    total = sum(s['assertions'] for s in suites.values())
    assert total == 228481
    assert sum(r['bound_input_count'] for r in reviews.values()) == 22
    artifacts = sorted(p for p in HERE.rglob('*') if p.is_file()
                       and p.suffix in ('.md', '.py', '.tex', '.json')
                       and p != HERE / 'validation.json')
    result = {
        'schema_version': 1, 'status': 'passed', 'date': '2026-12-08',
        'parent_research_snapshot': PARENT, 'prior_report_integration': REPORT_BASE,
        'component': str(HERE.relative_to(ROOT)),
        'next_source_target': {'path': str((HERE / 'NEXT_SOURCE_TARGET.md').relative_to(ROOT)),
                               'sha256': sha(HERE / 'NEXT_SOURCE_TARGET.md'),
                               'sufficient_reduction_internally_reviewed': True,
                               'forcing_assertion_proved': False},
        'recovery': {'fresh_reconstruction': True, 'unavailable_receipts_reused': False},
        'finite_assertions': {k: v['assertions'] for k, v in suites.items()},
        'total_finite_assertions': total, 'suites': suites, 'reviews': reviews,
        'prior_frozen_source_hashes_verified': 876,
        'frozen_parent_component_sha256': frozen_hashes,
        'historical_formal_artifact_hashes_verified': formal,
        'historical_recorded_public_declarations': declarations,
        'sha256': {str(p.relative_to(ROOT)): sha(p) for p in artifacts},
        'scope': {
            'uniform_ordinary_proofs_separate_from_finite_controls': True,
            'fixed_weight_deep_entry_bound_proved': True,
            'actual_excess_hybrid_carry_ledger_proved': True,
            'conditional_fixed_depth_contradiction_proved': True,
            'moving_inverse_precision_generalization_proved': True,
            'short_cluster_free_phase_grammar_proved': True,
            'specified_full_strip_capacity_scale_proved': True,
            'marked_real_band_formal_family_proved': True,
            'overlapping_long_window_formal_injectivity_proved': True,
            'source_bounded_entry_count_proved': False,
            'formal_family_actual_source_realization_claimed': False,
            'complete_crt_and_location_realization_claimed': False,
            'capacity_lower_bound_on_actual_occupancy_claimed': False,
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
            'The weighted 512m and sufficient unweighted m/196 source bounds remain open.',
            'The complete-word vocabulary requires the following guard, including at a final crossing.',
            'A bounded local vocabulary and long-word injection do not count actual source renewals.',
            'Fixed compatible source cylinders become deep at large parameters.',
            'All other bands, totals, parameter classes, crossing and universal coverage remain open.',
            'No lost file bytes, receipt counts or failed image reads are current evidence.',
        ],
    }
    (HERE / 'validation.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'finite_assertions': result['finite_assertions'],
                      'total_finite_assertions': total, 'prior_sources': 876,
                      'frozen_parent_files': len(frozen), 'review_hash_bindings': 22}, indent=2))


if __name__ == '__main__':
    main()
