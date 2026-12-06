#!/usr/bin/env python3
"""Independently replay stored proof dependencies and symbolic certificates.

No component implementation is imported. Universal statements are proved
in the notes and cross-reviewed separately; this script checks their exact
finite dependencies and representative arithmetic assertions.
"""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE / name).read_text())


def fraction(obj):
    return Fraction(obj["numerator"], obj["denominator"])


def step(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def replay(n, word, first_hit=False):
    for bit in word:
        if first_hit:
            assert n != 1
        assert n % 2 == int(bit)
        n = step(n)
    return n


def odd_step(n):
    n = 3 * n + 1
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return n, e


def main():
    ancestry = read("ancestry/receipt.json")
    paths = ancestry["first_hit_certificates"]
    assert [p["source"] for p in paths] == list(range(1, 657))
    total_steps = total_odds = 0
    weights = []
    for p in paths:
        word = p["first_hit_word"]
        assert len(word) == p["shortcut_steps"]
        assert word.count("1") == p["odd_steps"]
        assert replay(p["source"], word, first_hit=True) == 1
        total_steps += len(word)
        total_odds += word.count("1")
        weights.append(Fraction(2) ** (len(word) - 2 * word.count("1")))
    assert (total_steps, total_odds) == (24137, 11863)
    for row in ancestry["thresholds"]:
        R, K, S = row["R"], row["K"], row["least_passing_S_at_least_R"]
        c = Fraction(3, 2) ** R
        assert K == c.numerator // c.denominator
        mu = min(weights[:K])
        assert mu == fraction(row["mu"])
        assert mu * 4**S > c * 3**S + max(c - 2, 0) / 2
        if S > R:
            assert mu * 4**(S-1) <= c * 3**(S-1) + max(c - 2, 0) / 2

    classes = read("generator/class_certificate.json")
    retained = []
    density = Fraction(0)
    for row in classes["classes"]:
        a, b, modulus, residue = (row[k] for k in ["a", "b", "modulus", "residue"])
        assert modulus == 3**a
        assert 3**a > 2**(a+b)
        assert 3**(a-1) < 2**(a-1+b)
        assert (2**b * residue + 1) % modulus == 0
        containers = [r for r in retained if residue % r["modulus"] == r["residue"]]
        if containers:
            assert row["contained_in_b"] == containers[0]["b"]
        else:
            assert row["contained_in_b"] is None
            retained.append(row)
            density += Fraction(1, 2 * modulus)
    assert density == fraction(classes["target_density_lower"])
    b = classes["maximum_b"] + 2
    a = 1
    while 3**a <= 2**(a+b):
        a += 1
    tail = Fraction(27, 52 * 3**a)
    assert tail == fraction(classes["uncomputed_tail_upper"])
    assert density + tail == fraction(classes["target_density_upper"])
    for row in classes["mersenne_classes"]:
        a, b, ell, period = (row[k] for k in ["a", "b", "L_residue", "L_modulus"])
        assert period == 2 * 3**(a-1)
        assert ell % 2 == 1
        assert pow(2, ell+b, 3**a) == (2**b-1) % 3**a

    centers = read("centers/receipt.json")
    symbolic_phase_steps = 0
    # The large exponent is verified only modulo a small exact modulus.
    # A small guard lift independently checks the full claimed phase.
    ell, a, b = 20795329, 16, 9
    assert pow(2, ell+b, 3**a) == 511
    n = (pow(2, ell, 2 * 3**a) - 1) % (2 * 3**a)
    m = Fraction(33554432*n - 42981185, 43046721)
    assert m.denominator == 1 and 0 < m < n
    assert replay(int(m), "1"*a + "0"*b, first_hit=True) == n
    symbolic_phase_steps += a+b
    for row in centers["new_defect_rules"]:
        ell, c = row["exponent_residue"], row["defect"]
        a, b = row["source_odd_run"], row["source_even_run"]
        assert pow(2, ell+b-1, 3**(a-1)) == row["K"]
        coefficient = Fraction(3 * 2**(a+b-1), 3**a)
        constant = Fraction(2**(a+b-1) + 2**a - 3**a, 3**a)
        assert coefficient == fraction(row["smaller_source_coefficient"])
        assert constant == fraction(row["smaller_source_constant"])
        n = (pow(2, ell, 4 * 3**a) - c) % (4 * 3**a)
        m = coefficient*n + constant
        assert n % 4 == 3 and m.denominator == 1 and 0 < m < n
        assert replay(int(m), "1"*a + "0"*b, first_hit=True) == step(n)
        symbolic_phase_steps += a+b
    reset = centers["new_reset_rule"]
    j, a, b = reset["parameter_residue"], 13, 7
    assert pow(2, 6*j-1+b, 3**a) == 2**b - 1
    modulus = 16 * 9 * 3**a
    numerator = (pow(2, 6*j+2, modulus) - 13) % modulus
    assert numerator % 9 == 0
    n = numerator // 9
    m = Fraction(131072*n - 103419, 177147)
    assert m.denominator == 1 and 0 < m < n
    checkpoint = replay(n, "110", first_hit=True)
    assert replay(int(m), "1"*a + "0"*b, first_hit=True) == checkpoint
    symbolic_phase_steps += a+b+3
    for row in reset["old_residual_intersections"]:
        assert row["intersection_residue"] % reset["parameter_modulus"] == j
        assert row["intersection_residue"] % row["old_modulus"] == row["old_residue"]
        assert row["intersection_modulus"] == reset["parameter_modulus"] * row["old_modulus"]
    for row in centers["all_old_mersenne_residues_finer_lifts"]:
        r, b = row["old_residue"], row["canonical_even_run_b"]
        assert b % 2 and 1 <= b < 1458
        assert (pow(2, b, 2187) * (pow(2, r, 2187)-1) + 1) % 2187 == 0

    window = read("generator/window_receipt.json")
    window_pairs = 0
    for row in window["residual_records"]:
        r, ell = row["r"], row["L"]
        assert ell == 2 * 3**r + 1
        n = 2**ell - 1
        assert [x["P"] for x in row["surviving_checkpoints"]] == list(range(1, r+1))
        candidates, witnesses = 0, []
        for point in row["surviving_checkpoints"]:
            p, cap = point["P"], point["b_cap"]
            d, q = 2 * 3**(p-1), ell-1-p
            assert point["b_multiple"] == d
            # Check the exact cutoff by powers, independently of bit_length.
            assert 2**(q+cap) < 3**q < 2**(q+cap+1)
            assert point["candidate_b_count"] == cap // d
            y = 3**p * 2**(ell-p) - 1
            for b in range(d, cap+1, d):
                t, a = 2**b * y + 1, 0
                while t % 3 == 0:
                    t //= 3
                    a += 1
                m = 2**a * t - 1
                # Decide by the original source comparison, not the
                # implementation's residual expanding-slope criterion.
                if a >= 1 and 0 < m < n:
                    witnesses.append((p, a, b))
                candidates += 1
        assert not witnesses and row["witness_count"] == 0
        assert candidates == row["candidate_pairs_exhausted"]
        assert 20*candidates < 9*ell
        window_pairs += candidates
    assert window_pairs == window["total_residual_candidate_pairs"] == 8606
    positive_window_steps = 0
    for row in window["positive_control_witnesses"]:
        ell, p, a, b = (row[k] for k in ["L", "P", "a", "b"])
        n = 2**ell - 1
        y = replay(n, "1"*p)
        numerator = 2**a * (2**b*y+1)
        assert numerator % 3**a == 0
        m = numerator // 3**a - 1
        assert 0 < m < n
        assert replay(m, "1"*a + "0"*b, first_hit=True) == y
        assert sha256(m.to_bytes((m.bit_length()+7)//8, "big")).hexdigest() == row["m_sha256_big_endian"]
        positive_window_steps += p+a+b

    bands = read("bands/receipt.json")
    band_cases = band_steps = 0
    for row in bands["unconditional_band_checks"] + bands["retained_target_band_checks"]:
        n = row["start"]
        lower, upper = Fraction(row["lower"]), Fraction(row["upper"])
        bounds = row["bounds"]
        T, B, q, J = (bounds[k] for k in ["T", "B", "q", "J"])
        if not row["retained_target"]:
            radicand = (upper*n)**6 / 64
            assert (T-1)**5 <= radicand < T**5
            radicand = (upper*n)**6 * T
        else:
            y = n + 2*(T-1)
            assert (n-1)*y**6 > (upper*n)**6*(y-1)
            radicand = (upper*n)**6 * Fraction(n+2*T-3, n-1)
        assert B**6 <= radicand < (B+1)**6
        value = 3*B*(upper/lower-1)
        assert q-1 <= value < q and J == T+q
        x, multiplier = n, Fraction(1)
        for index in range(row["index"]):
            assert lower <= multiplier <= upper
            if row["retained_target"]:
                assert x >= n
            x, e = odd_step(x)
            multiplier *= Fraction(3, 2**e)
            band_steps += 1
        assert x == row["state"] and multiplier == Fraction(row["multiplier"])
        assert row["index"] < J
        assert multiplier < lower or multiplier > upper or (row["retained_target"] and x < n)
        band_cases += 1

    filtered_controls = 0
    for n in [7, 9, 27, 31, 703, 1023]:
        x, a, maximum = n, Fraction(1), Fraction(1)
        seen = {n}
        no_descent = True
        for _ in range(512):
            x, e = odd_step(x)
            a *= Fraction(3, 2**e)
            if x == 1:
                break
            assert x not in seen
            seen.add(x)
            maximum = max(maximum, a)
            t = len(seen)
            assert 5*3**9*(3*t-2)**9 <= (3*n+1)**9*(6*t-7)*maximum**9
            no_descent = no_descent and x >= n
            if no_descent:
                r = {1: 0, 3: 2, 5: 1}[n % 6]
                d, y = 2*(n-r)-3, n-r+3*(t-1)
                assert d*y**9 < n**9*maximum**9*(d+6*(t-1))
            filtered_controls += 1
        else:
            raise AssertionError("finite control failed to finish")

    result = {
        "status": "passed",
        "imports_component_implementations": False,
        "first_hit_certificates_replayed": len(paths),
        "first_hit_shortcut_steps": total_steps,
        "first_hit_odd_steps": total_odds,
        "ancestry_thresholds_recomputed": len(ancestry["thresholds"]),
        "inverse_residue_classes_reconstructed": len(classes["classes"]),
        "mersenne_discrete_log_guards_checked": len(classes["mersenne_classes"]),
        "new_large_pattern_rules_checked": 4,
        "small_guard_lift_phase_steps": symbolic_phase_steps,
        "old_residual_finer_lifts_checked": len(centers["all_old_mersenne_residues_finer_lifts"]),
        "forward_window_inputs_checked": len(window["residual_records"]),
        "forward_window_candidate_pairs_recomputed": window_pairs,
        "forward_window_positive_control_steps": positive_window_steps,
        "band_cases_replayed": band_cases,
        "band_odd_steps_replayed": band_steps,
        "filtered_running_maximum_controls": filtered_controls,
        "scope": "independent exact reconstruction of finite proof dependencies and stored arithmetic certificates; no universal coverage or new Lean replay",
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (HERE / "independent_verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
