"""Finite audits of the hierarchy; none assert universal coverage."""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.repeated_transfer.closure import check_witness, resolve


def endpoint(certificate, n):
    value, remainder = divmod(3 ** certificate.odd_steps * n + certificate.offset,
                             1 << certificate.steps)
    assert not remainder
    return value


def main():
    counts = Counter()
    first_gaps = {level: [] for level in range(4)}
    for n in range(2, 100001):
        result = resolve(n, 3)
        minimum = result.level if result.certificate is not None else None
        counts[str(minimum) if minimum is not None else "gap_through_3"] += 1
        for level in range(4):
            if (minimum is None or minimum > level) and len(first_gaps[level]) < 12:
                first_gaps[level].append(n)
    audit = {
        "range_inclusive": [2, 100000], "total_inputs": 99999,
        "minimum_accepting_level_counts": dict(sorted(counts.items())),
        "cumulative_certified": {
            level: sum(counts[str(r)] for r in range(level + 1)) for level in range(4)},
        "first_gaps": first_gaps,
        "scope": "Finite input audit only; no asymptotic density or universal coverage claim.",
    }
    diagnostics = []
    for n, level in ((159, 1), (199, 1), (231, 1), (239, 1), (303, 1),
                     (327, 2), (359, 1), (367, 1), (411, 2), (415, 1),
                     (423, 1), (447, 2), (1819, 3), (2047, 2),
                     (116507, 3), (703, 3), (927, 3)):
        result = resolve(n, level)
        if result.witness:
            assert check_witness(result.witness).accepted
        diagnostics.append(result.as_dict())
    ladders = []
    for h in (2, 4, 8, 16, 59, 60, 64, 80, 128):
        word = "1" * h + "0" + "10" * (2 * h)
        n = affine_word(word).residue
        before, after = resolve(n, 0), resolve(n, 1)
        assert after.certificate is not None
        if h >= 59:
            assert before.certificate is None and after.witness is not None
            assert h < len(after.witness.sources) <= 2 * h
            assert check_witness(after.witness).accepted
        ladders.append({
            "h": h, "least_input": n, "input_bits": n.bit_length(),
            "base_status": before.selection.status,
            "minimum_accepting_level": after.level,
            "tail_calls": len(after.witness.sources) if after.witness else None,
            "steps": after.certificate.steps, "endpoint": endpoint(after.certificate, n),
        })
    nested = []
    for t in range(8):
        h = max(59, t)
        word = "110" * t + "1" * h + "0" + "10" * (2 * h)
        n = affine_word(word).residue
        failed, accepted = resolve(n, t), resolve(n, t + 1)
        assert failed.certificate is None and accepted.certificate is not None
        assert accepted.level == t + 1 and word.startswith(accepted.certificate.word)
        assert check_witness(accepted.witness).accepted
        nested.append({"t": t, "h": h, "least_input": n, "input_bits": n.bit_length(),
                       "rejected_level": t, "minimum_accepting_level": accepted.level,
                       "steps": accepted.certificate.steps,
                       "endpoint": endpoint(accepted.certificate, n)})
    resets = []
    for j in range(1, 21):
        n = ((1 << (6 * j + 2)) - 13) // 9
        result = resolve(n, 4)
        resets.append({
            "j": j, "n": n, "maximum_level_checked": 4,
            "status": result.selection.status,
            "minimum_accepting_level": result.level if result.certificate else None,
            "steps": result.certificate.steps if result.certificate else None,
            "endpoint": endpoint(result.certificate, n) if result.certificate else None,
            "gap_at": result.gap_at,
        })
    result = {
        "source_selector": "Frozen cycle3 selector; no new seed or family was inserted into level zero.",
        "arbitrary_orbit_fuel": None, "audit": audit, "diagnostics": diagnostics,
        "unbounded_tail_family": ladders, "strict_hierarchy_family": nested,
        "reset_family_finite_audit": resets,
        "summary": {"diagnostic_inputs": len(diagnostics), "ladder_inputs": len(ladders),
                    "nested_levels": len(nested), "reset_inputs": len(resets),
                    "reset_certified_through_4": sum(r["status"] == "certified" for r in resets)},
    }
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"audit": audit, "summary": result["summary"], "output": str(path)}, indent=2))


if __name__ == "__main__":
    main()
