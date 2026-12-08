#!/usr/bin/env python3
"""Exact controls for the cut transfer and the full-endpoint upper bound.

Formal profiles test algebra and indexing only. They do not certify an
actual nonbase trajectory or prove the imported rotation estimate.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
BETA = F(36341, 50000)
COUNTS = Counter()


def check(condition, category):
    assert condition, category
    COUNTS[category] += 1


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def band_algebra():
    # Independent rational choices exercise the upper-edge expansion, with
    # the endpoint's first and last carry increments kept separate.
    for denominator in range(2, 18):
        for numerator in range(1, denominator):
            gamma = 1 + F(numerator, denominator)
            gp = 24 + F(denominator, numerator)
            phase_sum = F(1000 + 13 * numerator, 7)
            lam = gamma / gp
            top = lam / 3 + gamma * phase_sum / 3
            a, c = 1 + lam, 62 * gamma / 3
            width = top - c - a
            upper = a + 2 * width / 3
            rhs = 2 * phase_sum / 9 - F(124, 9) + 1 / (3 * gamma) + 2 / (9 * gp)
            check(upper / gamma - 1 / (3 * gp) == rhs, "exact_upper_edge_and_shift")
            check(rhs < 2 * phase_sum / 9 - F(1451, 108), "strict_endpoint_majorant")


def formal_controls():
    for length in (501, 701, 1001, 3501):
        n, p = 17 * length // 8, 16
        m = n - p
        d, q = 3 * m // 4, p + 3 * m // 4
        # Exact powers provide floors and phases without floating logarithms.
        powers = [3 ** (length + 2)]
        for _ in range(n):
            powers.append(3 * powers[-1])
        barriers = [x.bit_length() - 1 - length - 7 for x in powers]
        phases = [F(1 << (x.bit_length() - 1), x) for x in powers]
        totals = [0]
        for a in P:
            totals.append(totals[-1] + a)
        # This is a FORMAL real-source slack-one profile, not a source claim.
        totals.extend(barriers[i] - 1 for i in range(p + 1, n))
        totals.append(barriers[n])
        check(all(totals[i] > totals[i - 1] for i in range(1, n + 1)), "formal_positive_valuations")
        check(all(totals[i] <= barriers[i] for i in range(n + 1)), "formal_barriers")
        inverse = [F(1 << (length + 7 + totals[i]), powers[i]) for i in range(n + 1)]
        gp, gamma = 1 / inverse[p], 1 / inverse[n]
        lam = gamma / gp
        phase_sum = sum(phases[p + 1:n], F(0))
        full_carry = sum(inverse[p:n], F(0)) / 3
        cut_carry = sum(inverse[p + 1:q + 1], F(0)) / 3
        rem = sum(inverse[q + 1:n], F(0))
        check(full_carry == 1 / (3 * gp) + cut_carry + rem / 3, "exact_cut_indexing")
        offset = gamma * full_carry
        top = lam / 3 + gamma * phase_sum / 3
        a, c = 1 + lam, 62 * gamma / 3
        width = top - c - a
        lower, upper = a + width / 3, a + 2 * width / 3
        check(width > 0 and lower < offset < upper, "formal_real_central_band")
        rhs = 2 * phase_sum / 9 - F(124, 9) + 1 / (3 * gamma) + 2 / (9 * gp) - rem / 3
        check(cut_carry <= rhs, "full_band_cut_upper")
        check(cut_carry < F(36341, 225000) * (m - 1) - F(7183, 540), "full_band_rational_upper")
        for h in (0, 1, 7, d // 2, d - 1):
            known = sum(inverse[p + 1:p + h + 1], F(0)) / 3
            exact_tail = sum(phases[p + h + 1:q + 1], F(0)) / 3
            check(cut_carry <= known + exact_tail, "prefix_tail_termwise_upper")
            check(cut_carry <= known + BETA * (d - h) / 3 + F(1, 5), "prefix_tail_rotation_control")
        # The exact band relation is checked independently from the sum by
        # applying every real affine update to the declared source.
        state = F(powers[0] + 13, 128)
        xp = None
        for i in range(1, n + 1):
            state = (3 * state + 1) / (1 << (totals[i] - totals[i - 1]))
            if i == p:
                xp = state
        check(state - lam * xp == offset, "independent_real_affine_endpoint")


def constants():
    check(F(2, 15) - F(1451, 108) == -F(7183, 540), "rational_constants")
    check(BETA / 4 == F(36341, 200000), "rational_constants")
    check(2 * BETA / 9 == F(36341, 225000), "rational_constants")
    check(F(1, 60) < F(34703, 1800000) < 2 * BETA / 9 < BETA / 4, "remaining_slope_gap")
    check(4703 * 2593 - 12194703 == 176, "strict_threshold")
    check(4703 * 2592 - 12194703 < 0, "strict_threshold")
    # The weak endpoint estimate itself cannot contradict the necessary
    # lower bound for any m>=64: check its positive affine slope and base.
    check(2 * BETA / 9 > F(34703, 1800000), "noncontradiction_margin")
    m = 64
    upper = F(36341, 225000) * (m - 1) - F(7183, 540)
    lower = F(34703 * m - 12194703, 1800000)
    check(upper > lower, "noncontradiction_margin")
    for r in range(4, 120):
        length = 2 * 3 ** r + 1
        m = 17 * length // 8 - 16
        check(r < 3 * m // 4, "window_fits_cut_control")


def main():
    band_algebra()
    formal_controls()
    constants()
    dependencies = [
        HERE / "TRANSFER_AND_GAP.md", Path(__file__),
        HERE / "transfer_report_fragment.tex",
        ROOT / "research_directions/source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md",
        ROOT / "research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md",
    ]
    receipt = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "assertions": sum(COUNTS.values()), "categories": dict(COUNTS),
        "sha256": {str(path.relative_to(ROOT)): sha(path) for path in dependencies},
        "scope": {
            "exact_rational_algebra_and_indexing_controls": True,
            "formal_real_central_band_controls": True,
            "formal_controls_claimed_actual": False,
            "imported_rotation_theorem_reproved": False,
            "nonbase_actual_full_trajectory_materialized": False,
            "uniform_target_m_over_60_proved": False,
        },
    }
    (HERE / "transfer_validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"],
                      "categories": dict(COUNTS)}, indent=2))


if __name__ == "__main__":
    main()
