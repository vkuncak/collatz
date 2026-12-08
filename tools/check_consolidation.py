#!/usr/bin/env python3
"""Verify the pinned December 2026 branch consolidation; no proof replay."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'historical/branch-consolidation-2026-12-08'
GUIDES = {
    'AGENTS.md', 'README.md', 'CONTINUATION.md',
    'research_directions/BRANCHES.md', 'research_report/README.md',
}
PR42 = '77fb8e8bf4b5afd451cbbc730577e7c3199c565e'
PR43 = '36ef13203352be50d39c719149737ad2f9b93442'
PDF_SHA = 'c9904417850ffd57f333c122b1daa0be096f9ddde833e92b034b2af52c46c0ec'


def git(*args: str, data: bytes | None = None) -> bytes:
    return subprocess.run(['git', *args], cwd=ROOT, input=data,
                          check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE).stdout


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def ancestor(a: str, b: str) -> bool:
    result = subprocess.run(['git', 'merge-base', '--is-ancestor', a, b],
                            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode in (0, 1), 'Cannot check commit ancestry')
    return result.returncode == 0


def tree(revision: str, directory: str) -> dict[str, str]:
    result = {}
    for line in git('ls-tree', '-r', revision, '--', directory).decode().splitlines():
        metadata, path = line.split('\t', 1)
        mode, kind, oid = metadata.split()
        require(kind == 'blob', 'Unexpected non-file in preserved component')
        result[path] = oid
    return result


def check_files(revision: str, directory: str, excluded: set[str] | None = None) -> int:
    files = tree(revision, directory)
    for path, oid in files.items():
        if path in (excluded or set()):
            continue
        require((ROOT / path).read_bytes() == git('cat-file', 'blob', oid),
                f'Preserved source changed: {path}')
    return len(set(files) - (excluded or set()))


def main() -> int:
    manifest = json.loads((ARCHIVE / 'MANIFEST.json').read_text())
    baseline = manifest['main_baseline']
    imported = manifest['imported_annulus_head']
    merge = manifest['integration_merge']
    for revision in [baseline, imported, merge, PR42, PR43]:
        require(ancestor(revision, 'HEAD'), f'Missing integration ancestor: {revision}')
    require(ancestor(PR42, baseline) and ancestor(PR43, baseline),
            'Main baseline does not contain both published PR heads')
    require(git('rev-parse', baseline + '^{tree}') == git('rev-parse', PR43 + '^{tree}'),
            'Pinned main and published PR43 tree differ')

    # New work is permitted; every pre-existing non-guide file is preserved.
    changes = []
    for line in git('diff', '--no-renames', '--name-status', imported, '--').decode().splitlines():
        status, path = line.split('\t', 1)
        require(status == 'A' or (status == 'M' and path in GUIDES),
                f'Unexpected change to an imported file: {status} {path}')
        changes.append([status, path])

    component_counts = {}
    for key, directory, revision, exclusions in [
        ('residual', 'research_directions/sufficient-set-residuals-2026-12-08', baseline, set()),
        ('recursive', 'research_directions/recursive-sufficient-set-2026-12-08', PR43, set()),
        ('annulus', 'research_directions/annulus-forward-mergers-2026-12-08', imported, set()),
        ('compiled_report_and_history', 'research_report', baseline, {'research_report/README.md'}),
    ]:
        component_counts[key] = check_files(revision, directory, exclusions)
    require(component_counts == {'residual': 28, 'recursive': 20, 'annulus': 4,
                                 'compiled_report_and_history': 209}, 'Unexpected preserved file count')

    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    relocation = paths.verify_relocations()
    sources = json.loads((ROOT / 'research_report/source_manifest.json').read_text())['sources_sha256']
    for path, expected in sources.items():
        paths.check_sha256(path, expected)
    require(len(sources) == 1107, 'Unexpected source manifest size')
    require(sha((ROOT / 'research_report/collatz_ordinal_report.pdf').read_bytes()) == PDF_SHA,
            'Compiled PDF changed')

    for record in manifest['prior_guidance_archives']:
        content = (ROOT / record['archive_path']).read_bytes()
        require(sha(content) == record['sha256'], 'Archived guidance hash mismatch')
        require(content == git('show', record['source_commit'] + ':' + record['source_path']),
                'Archived guidance differs from its original commit')
    for filename, field in [
        ('OLDER_BRANCH_AUDIT.md', 'older_branch_audit_sha256'),
        ('SOURCE_PRESERVATION_AUDIT.md', 'source_preservation_audit_sha256'),
        ('source_audit.json', 'source_preservation_receipt_sha256'),
    ]:
        require(sha((ARCHIVE / filename).read_bytes()) == manifest[field],
                f'Preserved audit changed: {filename}')

    prior_import = ROOT / 'historical/branch-plans-2026-12-08/IMPORT_MANIFEST.json'
    require(sha(prior_import.read_bytes()) == 'ef491070c8026ecce491b71edcdfde95f14c83fb3279db552835e14a3a4462ae',
            'Prior branch-plan import manifest changed')
    imports = json.loads(prior_import.read_text())['files']
    note_paths = {}
    for record in imports:
        content = (ROOT / record['archived_path']).read_bytes()
        require(sha(content) == record['sha256'], 'Historical planning note hash mismatch')
        require(content == git('show', record['source_commit'] + ':' + record['source_path']),
                'Historical planning note differs from branch')
        note_paths.setdefault(record['source_commit'], set()).add(record['source_path'])
    for revision, expected in note_paths.items():
        actual = set(git('diff-tree', '--no-commit-id', '--name-only', '-r', revision).decode().splitlines())
        require(actual == expected, 'Historical planning branch contains an unaccounted change')
        unique = git('rev-list', baseline + '..' + revision).decode().splitlines()
        require(unique == [revision], 'Historical planning branch has other unaccounted commits')

    equivalent = [
        ('526ad71a935d89fa34966a92b2b82598bfac1aa5', '611907724da3254a81dcdf8cff60b395e276e99d',
         'ec41f7dfaa38b0b664bd355ec355d010f8c5c8b3', 12),
        ('9fc28e24a411a052a33624361e6ddc2ca38aa6be', '4f081e6010b1348ce2a95c03b423429dbc9aa596',
         '7f3b47e2cf810a0ca6178cffedb3b176cd93c8c8', 9),
    ]
    equivalent_files = 0
    for old, integrated, patch_id, count in equivalent:
        require(ancestor(integrated, baseline), 'Equivalent commit is absent from main')
        for revision in (old, integrated):
            patch = git('show', '--pretty=format:', '--no-ext-diff', revision)
            require(git('patch-id', '--stable', data=patch).decode().split()[0] == patch_id,
                    'Stable patch ID mismatch')
        changes_old = git('diff-tree', '--no-commit-id', '--name-status', '-r', old).decode().splitlines()
        require(len(changes_old) == count, 'Equivalent patch file count mismatch')
        for line in changes_old:
            status, path = line.split('\t', 1)
            require(status == 'A', 'Expected an added-file historical patch')
            require(git('show', old + ':' + path) == git('show', baseline + ':' + path)
                    == (ROOT / path).read_bytes(), f'Equivalent patch content mismatch: {path}')
        equivalent_files += count
    for record in manifest['remote_heads_at_audit']:
        require(ancestor(record['sha'], baseline) == record['ancestor_of_main'],
                'Recorded remote-head ancestry mismatch')

    guide_paths = sorted(GUIDES | {'historical/branch-consolidation-2026-12-08/README.md'})
    link_count = 0
    for relative in guide_paths:
        path = ROOT / relative
        for target in re.findall(r'\]\(([^\s)]+)\)', path.read_text()):
            if re.match(r'^[a-z][a-z0-9+.-]*:', target) or target.startswith('#'):
                continue
            target = unquote(target.split('#', 1)[0])
            # The output receipt is generated only after all checks pass.
            if relative.endswith('branch-consolidation-2026-12-08/README.md') and target == 'validation.json':
                continue
            require((path.parent / target).exists(), f'Broken guide link: {relative} -> {target}')
            link_count += 1

    receipt = {
        'status': 'passed', 'date': '2026-12-08',
        'scope': 'Pinned-branch integrity and guide-link checks; no mathematical proof, report build, or Lean replay.',
        'main_baseline': baseline, 'imported_annulus_head': imported,
        'integration_merge': merge, 'both_original_pr_heads_in_main': True,
        'all_imported_non_guide_files_preserved': True,
        'preserved_component_file_counts': component_counts,
        'frozen_source_hashes': len(sources), 'relocation_verification': relocation,
        'exact_historical_planning_notes': len(imports), 'patch_equivalent_files': equivalent_files,
        'archived_guidance_files': len(manifest['prior_guidance_archives']),
        'local_guide_links': link_count, 'report_pdf_sha256': PDF_SHA,
        'compiled_report_rebuilt': False, 'remote_branches_deleted': False,
        'files_sha256': {relative: sha((ROOT / relative).read_bytes()) for relative in
                         guide_paths + ['tools/check_consolidation.py',
                                        'historical/branch-consolidation-2026-12-08/MANIFEST.json']},
    }
    (ARCHIVE / 'validation.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({k: receipt[k] for k in ['status', 'preserved_component_file_counts',
          'frozen_source_hashes', 'exact_historical_planning_notes', 'patch_equivalent_files',
          'local_guide_links']}, indent=2))
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as error:
        print(f'Consolidation check failed: {error}', file=sys.stderr)
        raise SystemExit(1)
