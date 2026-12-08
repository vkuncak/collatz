#!/usr/bin/env python3
"""Exact controls for a new exposure; not a proof of a source weight bound."""

from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "AGENTS.md").is_file())
COUNTS = Counter()
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
LAMBDA = F(211, 19440)
ALPHA = F(7159, 10000)
RHO9 = F(111637, 11197440)
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)


def check(value, category, label):
    if not value:
        raise AssertionError(f"{category}: {label}")
    COUNTS[category] += 1


def v2(value):
    assert value > 0
    return (value & -value).bit_length() - 1


def phi(ell):
    return F(1, 2**ell) - F(2, 3 ** (ell + 1))


def terminal_price(ell, sigma):
    psi = F(3, 2) ** ell - F(2, 3)
    return psi / max(2**sigma, 3**ell)


def constant_controls():
    category = "rational_envelopes"
    check(LAMBDA == F(3376, 311040), category, "baseline denominator")
    offset = F(603159, 90000)
    check(offset == F(201053, 30000), category, "lower intercept")
    check(ALPHA / 9 + F(298, 45) == offset, category, "rotation rounding")
    check(311040 * (ALPHA / 9 - LAMBDA) == F(2670688, 125),
          category, "full allowance")
    records = []
    for name, budget, expected_slope, expected_threshold, expected_margin in (
        ("all_weight", F(21000), F(5711, 4860000), 5704, F(2479, 2430000)),
        ("all_count", F(100304, 5), F(10193, 2430000), 1598, F(3121, 2430000)),
    ):
        slope = ALPHA / 9 - LAMBDA - budget / 311040
        threshold = int(offset // slope) + 1
        check(slope == expected_slope, category, name + " slope")
        check(threshold == expected_threshold, category, name + " threshold")
        check(slope * threshold - offset == expected_margin,
              category, name + " margin")
        check(slope * (threshold - 1) - offset < 0,
              category, name + " preceding integer")
        records.append({"name": name, "slope": str(slope),
                        "intercept": str(offset), "first_positive_integer": threshold,
                        "margin": str(expected_margin)})
    check(F(100304, 5) < 21000, category, "count implication")
    check(2 * 3**8 + 1 == 13123, category, "comparison size L")
    check(17 * (2 * 3**8 + 1) // 8 - 16 == 27870,
          category, "comparison size m")
    check(27870 > 5704 > 1598, category, "nonbase comparison")
    check(3**41 < 2**65, category, "upper kappa rational")
    check(3**2 > 2**3, category, "lower kappa rational")

    category = "separate_cutoff9_envelopes"
    mu = LAMBDA + RHO9 * F(24, 41)
    boundary = F(1, 9) + RHO9 - LAMBDA
    check(mu == F(319261, 19128960), category, "slope")
    check(boundary == F(1234261, 11197440), category, "boundary")
    check(311040 * (ALPHA / 9 - mu) == F(300585374, 15375),
          category, "allowance")
    cutoff_offset = offset + boundary - mu
    check(cutoff_offset == F(389961284113, 57386880000),
          category, "intercept")
    for name, budget, expected_slope, expected_threshold, expected_margin in (
        ("cutoff9_weight", F(19500), F(386437, 2391120000),
         42047, F(3112823, 57386880000)),
        ("cutoff9_count", F(100304, 6), F(21778187, 2391120000),
         747, F(478052423, 57386880000)),
    ):
        slope = ALPHA / 9 - mu - budget / 311040
        threshold = int(cutoff_offset // slope) + 1
        check(slope == expected_slope, category, name + " slope")
        check(threshold == expected_threshold, category, name + " threshold")
        check(slope * threshold - cutoff_offset == expected_margin,
              category, name + " margin")
        check(slope * (threshold - 1) - cutoff_offset < 0,
              category, name + " preceding integer")
        records.append({"name": name, "slope": str(slope),
                        "intercept": str(cutoff_offset),
                        "first_positive_integer": threshold,
                        "margin": str(expected_margin)})
    check(17 * (2 * 3**9 + 1) // 8 - 16 == 83638,
          category, "nonbase size comparison")
    return records


def price_controls():
    category = "inherited_local_prices"
    maximizers = (0, 1, 1, 2, 2, 3)
    for sigma, weight in enumerate(WEIGHTS):
        candidates = []
        for ell in range(4):
            if sigma >= (3**ell).bit_length() - 1:
                excess = max(F(0), terminal_price(ell, sigma) - LAMBDA * (ell + 1))
                candidates.append((excess, ell))
                check(excess <= F(weight, 311040), category,
                      f"sigma={sigma},ell={ell}")
        maximum, argmax = max(candidates)
        check(maximum == F(weight, 311040), category, f"exact weight {sigma}")
        check(argmax == maximizers[sigma], category, f"maximizer {sigma}")
    for ell in range(4):
        check(terminal_price(ell, 6) / (ell + 1) <= F(65, 6144),
              category, f"terminal six {ell}")
    check(LAMBDA - F(65, 6144) == F(683, 2488320),
          category, "terminal six strict gap")
    check(phi(4) / 5 == LAMBDA, category, "long block boundary")
    for ell in range(4, 17):
        check(F(0) < phi(ell + 1) < phi(ell), category,
              f"positive decreasing phi {ell}")
        check(phi(ell) / (ell + 1) <= LAMBDA, category,
              f"long block sample {ell}")
    for ell in range(4):
        u = 5 - ell
        rate = phi(ell) / (2**u * (ell + 1))
        check(rate <= F(1, 96) < LAMBDA, category,
              f"large undershoot boundary {ell}")


def partition(S, U, Q, p=16):
    """Reads only cumulative values at visits through Q."""
    blocks = []
    a = p
    while a <= Q:
        b = a + 1
        while b <= Q and S[b] <= U[a]:
            b += 1
        c = b - 1
        ell, u, sigma = c - a, U[a] - S[c], U[c] - S[c]
        charged = ell <= 3 and u + ell <= 4 and 0 <= sigma <= 5
        weight = WEIGHTS[sigma] if charged else 0
        blocks.append({"a": a, "b": b, "c": c, "ell": ell,
                       "u": u, "sigma": sigma, "entry": U[a] - S[a],
                       "weight": weight})
        a = b
    return blocks


def profile_state(S, L):
    n = len(S) - 1
    powers = [3 ** (L + i + 2) for i in range(n + 1)]
    U = [v.bit_length() - 1 - L - 7 for v in powers]
    phase = [F(2 ** (L + 7 + U[i]), powers[i]) for i in range(n + 1)]
    gamma = [F(powers[i], 2 ** (L + 7 + S[i])) for i in range(n + 1)]
    C = [13]
    for i in range(n):
        C.append(3 * C[-1] + 2 ** (S[i] + 7))
    e = [F(2**L * C[i], powers[i]) for i in range(n + 1)]
    return U, phase, gamma, C, e


def make_profile(U, spec):
    n = len(U) - 1
    S = [0]
    for valuation in P:
        S.append(S[-1] + valuation)
    for i in range(17, n):
        if spec == "maximum" or (isinstance(spec, tuple) and spec[0] <= i < spec[0] + spec[1]):
            S.append(U[i])
        else:
            S.append(S[-1] + 1)
    S.append(U[n])
    return S


def actual_base_controls():
    category = "actual_base_and_clock"
    L, p = 163, 16
    n = 17 * L // 8
    z = (3 ** (L + 2) + 13) // 128
    N = 2**L - 1
    check(128 * z == 3 ** (L + 2) + 13, category, "source integer")
    y, S, vals = [z], [0], []
    for _ in range(n):
        raw = 3 * y[-1] + 1
        valuation = v2(raw)
        vals.append(valuation)
        S.append(S[-1] + valuation)
        y.append(raw >> valuation)
    U = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(n + 1)]
    check(tuple(vals[:p]) == P, category, "actual retained prefix")
    check(S[p] == 51, category, "retained prefix total")
    first_barrier = next(i for i in range(n + 1) if S[i] > U[i])
    first_checkpoint = next(i for i in range(n + 1) if y[i] < N)
    check(first_barrier == first_checkpoint == 216, category, "first odd descent")
    check(S[216] == 435 and U[216] == 433, category, "crossing data")
    check(1 + S[216] == 436, category, "checkpoint shortcut time")
    value, first_shortcut = 2 * z, None
    for clock in range(1, 437):
        value = value // 2 if value % 2 == 0 else (3 * value + 1) // 2
        if value < N and first_shortcut is None:
            first_shortcut = clock
        if clock == 435:
            check(value == 2 * y[216], category, "precheckpoint shortcut")
    check(first_shortcut == 435, category, "first shortcut descent")
    check(S[n] == 683 != U[n] == 639, category, "not a critical endpoint")
    check(n - p == 330 < 1598, category, "not in threshold range")
    check(n <= 3 * L - 2, category, "guard-equivalence range")
    return {"r": 4, "L": L, "n": n, "m": n - p,
            "first_odd_checkpoint_descent": 216,
            "first_checkpoint_shortcut_time": 436,
            "first_shortcut_descent": first_shortcut,
            "full_survivor_or_critical_endpoint_claim": False}


def full_profile_controls():
    category = "formal_full_profiles"
    L, p = 163, 16
    n = 17 * L // 8
    m, q, Q = n - p, p + 3 * (n - p) // 4, n - 1
    U = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(n + 1)]
    z = (3 ** (L + 2) + 13) // 128
    specs = ["minimum", "maximum", (60, 20), (100, 50), (140, 80),
             (164, 100), (200, 60), (240, 80), (300, 45)]
    summaries = []
    central_count = 0
    for spec in specs:
        S = make_profile(U, spec)
        U2, phase, gamma, C, e = profile_state(S, L)
        check(U2 == U, category, f"barrier {spec}")
        check(all(S[i] > S[i - 1] for i in range(1, n + 1)),
              category, f"positive parts {spec}")
        check(all(S[i] <= U[i] for i in range(n + 1)),
              category, f"full guards {spec}")
        check(S[n] == U[n], category, f"critical total {spec}")
        check(gamma[0] > 1 and gamma[p] > 24 and F(1) < gamma[n] < 2,
              category, f"coefficient contract {spec}")
        check(m >= 64 and U[n] - S[p] - m >= 36,
              category, f"feasibility sizes {spec}")
        blocks = partition(S[:Q + 1], U[:Q + 1], Q)
        check(blocks[-1]["b"] == n, category, f"terminal truncation {spec}")
        check(sum(block["ell"] + 1 for block in blocks) == m,
              category, f"visit count {spec}")
        check([i for block in blocks for i in range(block["a"], block["b"])] == list(range(p, n)),
              category, f"exact visit coverage {spec}")
        total_cost = F(0)
        for block in blocks:
            a, b, ell, u, sigma = (block[key] for key in ("a", "b", "ell", "u", "sigma"))
            cost = e[b] - e[a]
            direct = sum((F(1, 3) / gamma[i] for i in range(a, b)), F(0))
            check(cost == direct, category, f"full-cofactor block {spec},{a}")
            check(cost <= phase[a] * phi(ell) / 2**u,
                  category, f"forward local envelope {spec},{a}")
            check(cost <= LAMBDA * (ell + 1) + F(block["weight"], 311040),
                  category, f"terminal local ledger {spec},{a}")
            if ell <= 3:
                check(cost <= terminal_price(ell, sigma), category,
                      f"backward local envelope {spec},{a}")
            total_cost += cost
        weight = sum(block["weight"] for block in blocks)
        count = sum(block["weight"] > 0 for block in blocks)
        cutoff_weight = sum(block["weight"] for block in blocks if block["entry"] <= 9)
        check(total_cost == e[n] - e[p], category, f"full telescope {spec}")
        check(total_cost <= LAMBDA * m + F(weight, 311040),
              category, f"all-charge ledger {spec}")
        check(weight <= 100304 * count, category, f"count envelope {spec}")
        check(cutoff_weight <= weight, category, f"distinct cutoff subset {spec}")
        mu = F(319261, 19128960)
        beta9 = F(1234261, 11197440)
        check(e[n] - e[p + 1] <= mu * (m - 1) + F(cutoff_weight, 311040) + beta9,
              category, f"cutoff full ledger {spec}")

        affine = 0
        for i in range(n):
            affine = 3 * affine + 2**S[i]
        Y = F(3**n * z + affine, 2**S[n])
        check(C[n] == 13 * 3**n + 128 * affine,
              category, f"incoming cofactor retained {spec}")
        check(Y == gamma[n] * (2**L + e[n]), category,
              f"complete affine endpoint {spec}")
        source_actual = Y.denominator == 1 and Y.numerator % 2 == 1
        check(not source_actual, category, f"no formal actualness claim {spec}")
        lam = F(3**m, 2 ** (U[n] - S[p]))
        H = sum(phase[p + 1:n], F(0))
        sharp_A = lam / 3 + gamma[n] * H / 3
        band_a = 1 + lam
        band_width = sharp_A - F(62, 3) * gamma[n] - band_a
        Bminus, Bplus = band_a + band_width / 3, band_a + 2 * band_width / 3
        bminus = (H - 62) / 9 + F(2, 3) / gamma[n] + F(7, 9) / gamma[p]
        bplus = (2 * H - 124) / 9 + F(1, 3) / gamma[n] + F(5, 9) / gamma[p]
        check(band_width > 0, category, f"positive central width {spec}")
        check(Bminus / gamma[n] == bminus and Bplus / gamma[n] == bplus,
              category, f"band normalization {spec}")
        check(Y - lam * (gamma[p] * (2**L + e[p])) == gamma[n] * total_cost,
              category, f"actual carry identity on formal affine data {spec}")
        check(H >= ALPHA * (m - 1) - F(3, 5), category,
              f"rotation lower bound sample {spec}")
        coarse_lower = F(7159 * m - 603159, 90000)
        check(bminus > coarse_lower, category, f"strict coarse lower {spec}")
        check(bminus - F(1, 3) / gamma[p] > coarse_lower,
              category, f"positive initial-visit remainder {spec}")
        central = bminus <= total_cost <= bplus
        if central:
            central_count += 1
            check(total_cost > coarse_lower, category, f"central lower comparison {spec}")
        if spec == (164, 100):
            check(central, category, "named formal central control")
            check(weight == 10233344, category, "named full weight")
            check(weight > 21000 * m, category, "formal control exceeds new target")
            check(Y.denominator != 1, category, "named formal endpoint nonintegral")
            check(S[17] - S[16] == 1, category, "named formal first wrong valuation")
        # Changing the total beyond the last visit cannot change e_n or the partition.
        altered = list(S)
        altered[n] += 1
        _, _, altered_gamma, _, altered_e = profile_state(altered, L)
        check(altered_e[n] == e[n], "terminal_indexing", f"last valuation absent from carry {spec}")
        check(altered_gamma[n] < 1, "terminal_indexing", f"but endpoint contract changes {spec}")
        check(e[n] - e[p] - (e[n - 1] - e[p]) == F(1, 3) / gamma[n - 1] > 0,
              "terminal_indexing", f"last visit retained {spec}")
        check(e[n] - e[p] - (e[n] - e[p + 1]) == F(1, 3) / gamma[p] > 0,
              "terminal_indexing", f"first visit retained {spec}")
        old_blocks = partition(S[:q + 1], U[:q + 1], q)
        summaries.append({"profile": str(spec), "all_weight": weight,
                          "all_charged_blocks": count, "cutoff9_weight": cutoff_weight,
                          "old_all_weight": sum(b["weight"] for b in old_blocks),
                          "full_central_real_band": central,
                          "prescribed_source_actual": False,
                          "terminal_odd_actual": False,
                          "last_block": blocks[-1]})
    check(central_count > 0, category, "nonempty formal central controls")

    # A smaller original-phase formal prefix explicitly defeats monotonicity.
    S = [0]
    for valuation in P:
        S.append(S[-1] + valuation)
    for i in range(17, 20):
        S.append(S[-1] + 1)
    S.append(U[20] - 4)
    for i in range(21, 25):
        S.append(S[-1] + 1)
    short = partition(S[:21], U[:21], 20)
    long = partition(S, U[:25], 24)
    check(all(S[i] <= U[i] for i in range(25)), "changed_truncation_scope", "formal guards")
    check(sum(b["weight"] for b in short) == 20652,
          "changed_truncation_scope", "old charged truncation")
    check(sum(b["weight"] for b in long) == 0,
          "changed_truncation_scope", "extended block uncharged")
    check(short[-1]["a"] == long[-1]["a"] == 20,
          "changed_truncation_scope", "same static anchor")
    return summaries


def incoming_state_controls():
    category = "incoming_state_future_identity"
    for incoming in range(1, 80, 2):
        h = v2(incoming + 1)
        vals, odd = [], incoming
        for _ in range(9):
            raw = 3 * odd + 1
            a = v2(raw)
            vals.append(a)
            odd = raw >> a
        check(vals[:h - 1] == [1] * (h - 1), category, f"forced ones {incoming}")
        check(vals[h - 1] >= 2, category, f"forced non-one {incoming}")
        for t in (2, 4, 7):
            # Homogeneous local control at Gamma_anchor=1, not a prescribed-source claim.
            inverse_gamma = [F(1)]
            for a in vals[:t]:
                inverse_gamma.append(F(2**a, 3) * inverse_gamma[-1])
            future = sum(inverse_gamma[1:t], F(0)) / 3
            base = F(2, 3) - F(2, 3)**t
            J = [inverse_gamma[i] - F(2, 3) * inverse_gamma[i - 1] for i in range(1, t)]
            correction = sum((J[i - 1] * (1 - F(2, 3)**(t - i))
                              for i in range(1, t)), F(0))
            check(future == base + correction, category, f"exact positive jumps {incoming},{t}")
            check(all(j >= 0 for j in J), category, f"nonnegative jumps {incoming},{t}")
            if h < t:
                forced = F(2, 3)**h - F(2, 3)**t
                check(future >= base + forced, category, f"forced correction {incoming},{t}")
                check(F(0) < forced < F(2, 3), category, f"boundary size {incoming},{t}")
            elif h == t:
                check(future == base, category, f"h=t exact minimum {incoming},{t}")
            else:
                check(sum(vals[:t]) == t, category, f"h>t total obstruction {incoming},{t}")
    for t in (2, 3, 5, 7):
        for v in (1, 3, 5):
            incoming = 2**t * v - 1
            y, total = incoming, 0
            for _ in range(t):
                raw = 3 * y + 1
                a = v2(raw)
                total += a
                y = raw >> a
            check(v2(incoming + 1) == t, category, f"boundary state {t},{v}")
            check(F(3**t * v - 1, 2**(total - t)) == y,
                  category, f"boundary full cofactor {t},{v}")
            check(v2(3**t * v - 1) == total - t,
                  category, f"boundary exact terminal oddness {t},{v}")


def main():
    gaps = constant_controls()
    price_controls()
    base = actual_base_controls()
    profiles = full_profile_controls()
    incoming_state_controls()
    paths = [
        HERE / "FULL_EXPOSURE_BUDGET.md",
        HERE / "INCOMING_STATE_COMPLETION.md",
        HERE / "report_fragment.tex",
        Path(__file__).resolve(),
        ROOT / "research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md",
        ROOT / "research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md",
        ROOT / "research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md",
        ROOT / "research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md",
        ROOT / "research_directions/source-bit-forcing-2026-12-08/dynamics/FIRST_BLOCK_VARIATION_CREDIT.md",
        ROOT / "research_directions/entry-cutoff-envelope-2026-12-08/CUTOFF_ENVELOPE.md",
        ROOT / "research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md",
    ]
    hashes = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
              for path in paths}
    result = {
        "status": "passed",
        "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "gaps": gaps,
        "actual_base": base,
        "formal_full_profiles": profiles,
        "scope": {
            "new_cut": "Q=n-1",
            "new_visits": "p,...,n-1; exactly m",
            "old_q_and_old_weights_redefined": False,
            "entry_cutoff_in_main_charge": False,
            "final_truncated_charge_retained": True,
            "guard_at_n_plus_one_used": False,
            "incoming_C0": 13,
            "actual_source_weight_bound_proved": False,
            "formal_central_controls_assert_terminal_odd_actualness": False,
            "local_incoming_state_controls_are_prescribed_source_trajectories": False,
            "historical_suite_or_Lean_replay": False,
            "nonbase_full_trajectory_checked": False,
            "external_peer_review_claimed": False,
        },
        "sha256": hashes,
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "bindings": len(hashes)}, sort_keys=True))


if __name__ == "__main__":
    main()
