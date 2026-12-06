"""Validate cycle11 compilation, all public-root audits, and prior hashes."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT.parent
MODULES = ('CollatzPhaseMonotonicity', 'CollatzClippedPhase')
PRIOR_MODULES = {'formal': ('CollatzFirstDescent', 'CollatzArithmetic', 'CollatzCalibration'), 'formal_cycle2': ('CollatzBasinRank', 'CollatzCheckpoints'), 'formal_cycle3': ('CollatzAffineSoundness',), 'formal_cycle6': ('CollatzCallRanks', 'CollatzTypedCalls'), 'formal_cycle8': ('CollatzSharpCallRanks', 'CollatzCallRankMinimality', 'CollatzCallHeight', 'CollatzBoundedCallRanks'), 'formal_cycle9': ('CollatzPhaseSquareBound',), 'formal_cycle10': ('CollatzTwoAdicFactors', 'CollatzPhaseRuns', 'CollatzActualPhase')}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


decls = []
theorem_count = 0
definition_count = 0
for module in MODULES:
    source = (ROOT / f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|sorryAx)\b", source)
    assert not re.search(r"^\s*(axiom|unsafe|partial)\b", source, re.M)
    assert "import Mathlib" not in source
    decls.extend(re.findall(r"^(?:noncomputable )?(?:def|theorem) (\w+)", source, re.M))
    theorem_count += len(re.findall(r"^theorem ", source, re.M))
    definition_count += len(re.findall(r"^(?:noncomputable )?def ", source, re.M))
    log = (ROOT / f"{module}.build.log").read_text()
    assert "error:" not in log and "error(" not in log
for modules in PRIOR_MODULES.values():
    for module in modules:
        log = (ROOT / f"dependency.{module}.build.log").read_text()
        assert "error:" not in log and "error(" not in log

audit_source = (ROOT / "CollatzCycle11Audit.lean").read_text()
audit = (ROOT / "axiom_audit.log").read_text()
assert f"Representation audit passed for {len(decls)} roots" in audit
assert "sorryAx" not in audit and "error:" not in audit and "error(" not in audit
found = set(re.findall(r"'CollatzOrdinal\.(\w+)' (?:depends on axioms|does not depend on any axioms)", audit))
assert found == set(decls), (set(decls) - found, found - set(decls))
representation_section = audit_source.split("#audit_set_representations [", 1)[1].split("] excluding", 1)[0]
assert set(re.findall(r"CollatzOrdinal\.(\w+)", representation_section)) == set(decls)
used = set()
for axiom_list in re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit):
    used.update(item.strip() for item in axiom_list.split(",") if item.strip())
assert used <= ALLOWED, used
assert "Build completed successfully" in (ROOT / "upstream_build.log").read_text()

prior_receipts = {}
for directory in ("formal", "formal_cycle2", "formal_cycle3", "formal_cycle4", "formal_cycle5", "formal_cycle6", "formal_cycle7", "formal_cycle8", "formal_cycle9", "formal_cycle10"):
    receipt_path = PROJECT / directory / "verification_receipt.json"
    previous = json.loads(receipt_path.read_text())
    assert previous["status"] == "passed"
    for name, expected in previous["sha256"].items():
        actual = sha256(PROJECT / directory / name)
        assert actual == expected, (directory, name, expected, actual)
    prior_receipts[directory] = {
        "receipt_sha256": sha256(receipt_path),
        "recorded_hashes_preserved": len(previous["sha256"]),
    }

files = [f"{m}.lean" for m in MODULES] + [
    "CollatzCycle11Audit.lean", "build.sh", "receipt.py", "axiom_audit.log", "upstream_build.log"
] + [f"{m}.build.log" for m in MODULES] + [
    f"dependency.{m}.build.log" for modules in PRIOR_MODULES.values() for m in modules
]
receipt = {
    "status": "passed",
    "completed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "upstream_repository": "https://github.com/vkuncak/jech-formal",
    "upstream_revision": "d1e620e5f5ba43c73579f1689542a2fde6886944",
    "lean": (ROOT / "lean_version.txt").read_text().strip(),
    "lake": (ROOT / "lake_version.txt").read_text().strip(),
    "public_declarations_audited": len(decls),
    "theorems": theorem_count,
    "definitions": definition_count,
    "representation_roots_checked": len(decls),
    "representation_exclusions": ["Nat", "Int", "Rat", "List", "Fin", "Quotient", "ConLeche.SetTheory.vnat"],
    "kernel_axioms": sorted(used),
    "ambient_hypothesis": "Explicit [ConLeche.SetTheory V]; inherited upstream bootstrap assumptions remain in force.",
    "commands": [
        "lake build",
        "lake env lean (sixteen prior and two new modules, warnings as errors)",
        "lake env lean CollatzCycle11Audit.lean",
    ],
    "formalized": [
        "Actual odd prefixes increase from the starting value and cannot cross a retained target at most that value",
        "Every positive even-prefix checkpoint is at most the first halving, and the full even endpoint is at most every earlier even checkpoint",
        "The internal bounded set of positive target-crossing times has a least member whenever nonempty",
        "Clipped phase length selects the least positive crossing inside the complete maximal phase, or retains the full length if no crossing exists",
        "Positive finite actual clipped reachability, no earlier target crossing, and no earlier visit to terminal one",
        "For any positive target at most a positive odd input, the selected checkpoint lies in the actual maximal even run while the full maximal-run guards remain valid",
        "The full endpoint is at most the clipped endpoint, which is at most the first even checkpoint and strictly below n*n for odd n greater than one",
        "Clipped success below the retained target is equivalent to the complete phase endpoint crossing that target",
        "An internal clipped-phase function graph on the positive odd inputs greater than one",
        "Original-target clipped setup calls belong to the bounded dependency graph, strictly decrease its natural rank, and yield an internally well-founded four-scheme interface"
    ],
    "not_formalized": [
        "The executable bit-length formula for the first crossing or concrete Python clipping/valuation refinement",
        "Concrete certificate production, serialized residue precision, source provenance, or interpreter returns",
        "The even-connector grammar, its39B input budget, or its coverage and tier statements",
        "Universal first descent, universal selector coverage, or Collatz termination"
    ],
    "sha256": {name: sha256(ROOT / name) for name in files},
    "prior_source_sha256": {
        f"{directory}/{m}.lean": sha256(PROJECT / directory / f"{m}.lean")
        for directory, modules in PRIOR_MODULES.items() for m in modules
    },
    "prior_verification_receipts": prior_receipts,
}
(ROOT / "verification_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({key: receipt[key] for key in [
    "status", "public_declarations_audited", "theorems", "definitions",
    "representation_roots_checked", "kernel_axioms", "prior_verification_receipts",
]}))
