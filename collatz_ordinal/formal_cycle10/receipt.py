"""Validate cycle10 compilation, all public-root audits, and prior hashes."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT.parent
MODULES = ('CollatzTwoAdicFactors', 'CollatzPhaseRuns', 'CollatzActualPhase')
PRIOR_MODULES = {'formal': ('CollatzFirstDescent', 'CollatzArithmetic', 'CollatzCalibration'), 'formal_cycle2': ('CollatzBasinRank', 'CollatzCheckpoints'), 'formal_cycle3': ('CollatzAffineSoundness',), 'formal_cycle6': ('CollatzCallRanks', 'CollatzTypedCalls'), 'formal_cycle8': ('CollatzSharpCallRanks', 'CollatzCallRankMinimality', 'CollatzCallHeight', 'CollatzBoundedCallRanks'), 'formal_cycle9': ('CollatzPhaseSquareBound',)}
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

audit_source = (ROOT / "CollatzCycle10Audit.lean").read_text()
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
for directory in ("formal", "formal_cycle2", "formal_cycle3", "formal_cycle4", "formal_cycle5", "formal_cycle6", "formal_cycle7", "formal_cycle8", "formal_cycle9"):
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
    "CollatzCycle10Audit.lean", "build.sh", "receipt.py", "axiom_audit.log", "upstream_build.log"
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
        "lake env lean (thirteen prior and three new modules, warnings as errors)",
        "lake env lean CollatzCycle10Audit.lean",
    ],
    "formalized": [
        "Every positive internal finite ordinal has a unique power-of-two times odd-cofactor factorization, constructed by decreasing halving",
        "From n+1=2^h*a, derive every actual odd-prefix guard and C^h(n)+1=3^h*a; odd a gives an even endpoint",
        "From x=2^e*b, derive every actual even-prefix guard and C^e(x)=b; odd b gives the maximal even run",
        "Total internal functions for odd/even run lengths, their actual endpoints, and the complete maximal phase",
        "For every positive odd n, the maximal phase has a positive finite length, all actual guards, and a positive odd endpoint",
        "For every positive odd n greater than one, its actual maximal phase endpoint is strictly below n*n",
        "An internal maximal-phase function graph on the positive odd inputs greater than one",
        "Actual maximal-phase setup calls satisfy the bounded dependency relation and strictly decrease the Cycle8 natural rank",
        "The four-scheme call dependency interface with actual phase resets is a subrelation of the bounded graph, has a natural-valued ranking, and is internally well founded"
    ],
    "not_formalized": [
        "A concrete Python valuation/parser/interpreter refinement or executable extraction",
        "Return events, certificate production, or all selector source/continuation decisions",
        "The arbitrary-burst grammar, exact input bit-length budget, minimum tier, or coverage claims",
        "A decrease of the original Collatz input across every maximal phase",
        "Universal selector coverage or Collatz termination"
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
