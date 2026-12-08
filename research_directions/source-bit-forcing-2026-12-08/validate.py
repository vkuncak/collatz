#!/usr/bin/env python3
"""Reproduce new controls and verify their preserved inputs and internal reviews."""
from pathlib import Path
from hashlib import sha256
import json
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = '64cfc1f84133411262219cd64539f2e278fc51a1'
REPORT_BASE = '6dd2c79f97bd6cc985b8e41a6120b04640120529'
PARENT = 'ce24e17e00c842717728ec060a246727d5655d84'
SPECS = {
    'arithmetic': ('verify_source_lifts.py', 10322),
    'dynamics': ('verify_first_block_credit.py', 19776),
    'strategy': ('verify_early_ramp.py', 67848),
}

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def bind(record):
    hashes = record['sha256']
    for relative, expected in hashes.items():
        assert digest(ROOT / relative) == expected, relative
    return len(hashes)

def replay(driver, receipt):
    before = receipt.read_bytes()
    run = subprocess.run([sys.executable, str(driver)], cwd=ROOT,
                         capture_output=True, text=True)
    assert run.returncode == 0, (driver.name, run.stdout, run.stderr)
    assert receipt.read_bytes() == before, ('non-deterministic receipt', receipt)
    return json.loads(before)

def main():
    sys.path.insert(0, str(ROOT / 'tools'))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    manifest = json.loads(subprocess.check_output(
        ['git', 'show', REPORT_BASE + ':research_report/source_manifest.json'], cwd=ROOT))
    assert len(manifest['sources_sha256']) == 900
    for relative, expected in manifest['sources_sha256'].items():
        paths.check_sha256(relative, expected)
    formal = declarations = 0
    for relative in manifest['formal_receipts']:
        record = json.loads(paths.resolve(relative).read_text())
        assert record['status'] == 'passed'
        declarations += record['public_declarations_audited']
        for name, expected in record['sha256'].items():
            paths.check_sha256((Path(relative).parent / name).as_posix(), expected)
            formal += 1
    assert (formal, declarations) == (188, 464)
    frozen = {}
    for snapshot, component, count in (
        (PARENT, 'bounded-entry-carry-2026-12-08', 24),
        ('29954f07112df5041d64955940ec773968b32b8e', 'changing-slack-renewals-2026-12-08', 25),
    ):
        names = subprocess.check_output(['git', 'ls-tree', '-r', '--name-only', snapshot,
            'research_directions/' + component], cwd=ROOT, text=True).splitlines()
        assert len(names) == count
        for name in names:
            assert (ROOT / name).read_bytes() == subprocess.check_output(
                ['git', 'show', snapshot + ':' + name], cwd=ROOT), name
        frozen[component] = {'snapshot': snapshot, 'files': count,
                            'sha256': {name: digest(ROOT / name) for name in names}}
    suites = {}
    for name, (driver, expected) in SPECS.items():
        receipt = HERE / name / 'validation.json'
        record = replay(HERE / name / driver, receipt)
        assert record['status'] == 'passed'
        categories = record.get('categories', record.get('checks_by_category'))
        total = record.get('assertions', record.get('total_checks'))
        assert total == sum(categories.values()) == expected, name
        bind(record)
        suites[name] = {'driver': str((HERE / name / driver).relative_to(ROOT)),
                        'receipt': str(receipt.relative_to(ROOT)),
                        'receipt_sha256': digest(receipt), 'assertions': total,
                        'categories': categories, 'receipt_unchanged_by_rerun': True}
    reviews = {}
    for directory, filename, driver, expected in (
        ('arithmetic', 'strategy_review.json', 'verify_strategy_review.py', 61),
        ('dynamics', 'arithmetic_review.json', 'verify_arithmetic_review.py', 175),
        ('strategy', 'dynamics_review.json', None, 0),
    ):
        receipt = HERE / directory / filename
        record = replay(HERE / directory / driver, receipt) if driver else json.loads(receipt.read_text())
        assert record['status'] in ('passed', 'accepted_with_stated_hypotheses')
        actual = record.get('assertions', record.get('total_checks', 0))
        assert actual == expected, (filename, actual)
        reviews[str(receipt.relative_to(ROOT))] = {
            'sha256': digest(receipt), 'bound_input_count': bind(record),
            'separate_review_controls': expected,
            'canonical_reruns_counted_again': False,
        }
    links = 0
    for path in HERE.rglob('*.md'):
        content = re.sub(r'(```|~~~).*?\1', '', path.read_text(), flags=re.S)
        for link in re.findall(r'\[[^]]*\]\(([^)]+)\)', content):
            if re.match(r'^[a-zA-Z][a-zA-Z0-9+.-]*:', link) or link.startswith('#'):
                continue
            destination = path.parent.joinpath(link.split('#', 1)[0]).resolve()
            assert destination == HERE / 'validation.json' or destination.exists(), (path.name, link)
            links += 1
    total = sum(x['assertions'] for x in suites.values())
    review_total = sum(x['separate_review_controls'] for x in reviews.values())
    assert (total, review_total) == (97946, 236)
    artifacts = sorted(p for p in HERE.rglob('*') if p.is_file()
                       and p.suffix in ('.md', '.json', '.py', '.tex')
                       and p != HERE / 'validation.json')
    result = {
        'schema_version': 1, 'status': 'passed', 'date': '2026-12-08',
        'branch_base': BASE, 'parent_research_snapshot': PARENT,
        'prior_report_integration': REPORT_BASE,
        'component': str(HERE.relative_to(ROOT)),
        'finite_assertions': {k: v['assertions'] for k, v in suites.items()},
        'total_finite_assertions': total, 'separate_independent_review_controls': review_total,
        'suites': suites, 'reviews': reviews,
        'prior_frozen_source_hashes_verified': 900,
        'frozen_components': frozen,
        'historical_formal_artifact_hashes_verified': formal,
        'historical_recorded_public_declarations': declarations,
        'local_markdown_links_checked': links,
        'sha256': {str(p.relative_to(ROOT)): digest(p) for p in artifacts},
        'scope': {
            'uniform_ordinary_proofs_separate_from_finite_controls': True,
            'formal_first_block_variation_credit_proved': True,
            'conditional_1500m_contradiction_proved': True,
            'source_curvature_and_common_slope_proved': True,
            'source_inverse_doubling_stages_proved': True,
            'marked_family_actual_source_exclusion_proved': True,
            'restricted_high_inverse_bit_proved': True,
            'source_bounded_entry_weight_or_count_proved': False,
            'general_first_overweight_bit_forcing_proved': False,
            'unrestricted_central_band_exclusion_proved': False,
            'universal_coverage_proved': False,
            'collatz_conjecture_proved': False,
            'nonbase_full_source_materialized': False,
            'historical_suites_replayed': False, 'lean_replayed': False,
            'external_peer_review_claimed': False,
            'duplicate_reruns_counted_again': False,
            'new_pdf_compiled_by_this_research_checkpoint': False,
        },
    }
    (HERE / 'validation.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'finite_assertions': result['finite_assertions'],
                      'total_finite_assertions': total,
                      'separate_review_controls': review_total,
                      'review_bindings': sum(x['bound_input_count'] for x in reviews.values()),
                      'prior_sources': 900, 'frozen_parent_files': 49}, indent=2))

if __name__ == '__main__':
    main()
