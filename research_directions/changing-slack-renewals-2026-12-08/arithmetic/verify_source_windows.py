#!/usr/bin/env python3
"""Fresh exact controls for the reconstructed source-window argument.

Only the r=4 prescribed source is materialized. Nonbase examples evaluate
fixed modular precision; generic two-sided centers are labeled as such.
No historical research suite is executed or receipt overwritten.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(x):
    if not x:
        raise ValueError("v2 requires a nonzero integer")
    return (abs(x) & -abs(x)).bit_length() - 1


def ceiling(x):
    return -((-x.numerator) // x.denominator)


def compositions(total):
    if total == 0:
        yield ()
    else:
        for first in range(1, total + 1):
            for rest in compositions(total - first):
                yield (first,) + rest


def words_at_most(total):
    return [w for n in range(total + 1) for w in compositions(n)]


def ordered(word):
    total = numerator = 0
    for valuation in word:
        numerator = 3 * numerator + (1 << total)
        total += valuation
    return total, numerator


def source_residue(word):
    total, numerator = ordered(word)
    modulus = 1 << (total + 1)
    return ((1 << total) - numerator) * pow(3 ** len(word), -1, modulus) % modulus


def exact_word(seed, word, category):
    states = [seed]
    for valuation in word:
        raw = 3 * states[-1] + 1
        check(v2(raw) == valuation, category)
        states.append(raw >> valuation)
        check(states[-1] > 0 and states[-1] & 1 == 1, category)
    return states


@lru_cache(maxsize=None)
def source_mod(parameter, bits):
    """Frozen nested-power formula; output is only z_j modulo 2^bits."""
    r = 4 + (1 << 54) * parameter
    exponent = (2 * pow(3, r, 1 << (bits + 4)) + 3) % (1 << (bits + 5))
    numerator = (pow(3, exponent, 1 << (bits + 7)) + 13) % (1 << (bits + 7))
    if numerator % 128:
        raise AssertionError("prescribed modular source is not integral")
    return numerator // 128


@lru_cache(maxsize=None)
def inverse_parameter(word):
    total, _ = ordered(word)
    depth = total - 51
    target = source_residue(word)
    parameter = 0
    for bit in range(depth):
        bits = 53 + bit
        candidates = (parameter, parameter + (1 << bit))
        matches = [j for j in candidates if source_mod(j, bits) == target % (1 << bits)]
        check(len(matches) == 1, "inverse_source_lifting")
        parameter = matches[0]
    check(source_mod(parameter, total + 1) == target, "inverse_source_lifting")
    return parameter


def endpoint_mod(parameter, word, bits):
    total, numerator = ordered(word)
    raw = (3 ** len(word) * source_mod(parameter, total + bits) + numerator) % (1 << (total + bits))
    check(raw % (1 << total) == 0, "fixed_prefix_modular_division")
    return raw >> total


def prehistory_controls():
    L = 163
    N = (1 << L) - 1
    Q = (1,) * (L - 1) + (2, 3, 3)
    expected = [3 ** h * (1 << (L - h)) - 1 for h in range(L)]
    expected += [(3 ** L - 1) // 2, (3 ** (L + 1) - 1) // 16,
                 (3 ** (L + 2) + 13) // 128]
    actual = exact_word(N, Q, "actual_base_prehistory_valuations")
    check(actual == expected, "actual_base_prehistory_states")
    check(len(Q) == L + 2 and sum(Q) == L + 7, "prehistory_clock")
    for b in range(256):
        r = 4 + 32 * b
        check(pow(3, r, 8) == 1, "prehistory_modular_congruences")
        check(pow(3, r, 32) == 17, "prehistory_modular_congruences")
        exponent = (2 * pow(3, r, 32) + 3) % 64
        check(exponent == 37, "prehistory_modular_congruences")
        check((pow(3, exponent, 256) + 13) % 256 == 128,
              "prehistory_modular_congruences")
    check(pow(3, 64, 256) == 1, "prehistory_modular_congruences")
    DETAILS["actual_prehistory"] = {"r": 4, "L": L, "length": len(Q), "total": sum(Q)}
    return Q, actual[-1]


def strip_controls():
    check(3 ** 12 > 2 ** 19, "strip_exact_power_input")
    for ell in range(4):
        ceiling_barrier = 0 if ell == 0 else (3 ** ell).bit_length()
        check(ceiling_barrier + 4 - ell <= 6, "expensive_terminal_levels")
    for L in list(range(163, 513)) + [900, 3500, 6000]:
        n = 17 * L // 8
        E = 1 + F(n, 3)
        check(E < L + 1, "guarded_carry_height")
        for depth in (5, 6):
            width = ((1 << (depth + 1)) - 1) * (1 << L) + (1 << (depth + 1)) * E
            k = (12 * (L + depth) + 18) // 19
            check((1 << (depth + 1)) * (L + 1) < 1 << L, "union_strip_width")
            check(width < 1 << (L + depth + 1), "union_strip_width")
            check(2 * 3 ** k > width, "long_past_separation")
            check(k <= L + 2, "prehistory_window_fitting")
    DETAILS["strip_control_L"] = [163, 512, 900, 3500, 6000]


def crt_cell(past, future):
    u, ba = ordered(past)
    v, bf = ordered(future)
    ternary = 3 ** len(past)
    dyadic = 1 << (v + 1)
    left = ba * pow(1 << u, -1, ternary) % ternary if ternary > 1 else 0
    right = ((1 << v) - bf) * pow(3 ** len(future), -1, dyadic) % dyadic
    # Invert an odd ternary modulus modulo the dyadic modulus; works for k=0.
    residue = left + ternary * ((right - left) * pow(ternary, -1, dyadic) % dyadic)
    return residue, ternary * dyadic


def two_sided_controls():
    words = words_at_most(5)
    cells = 0
    for past in words:
        u, ba = ordered(past)
        for future in words:
            v, bf = ordered(future)
            residue, modulus = crt_cell(past, future)
            check(0 <= residue < modulus and residue & 1 == 1, "two_sided_crt_class")
            centers = []
            for lift in (1, 2, 5):
                y = residue + lift * modulus
                # Lift far enough for a positive predecessor, when needed.
                while (1 << u) * y <= ba:
                    y += modulus
                x = ((1 << u) * y - ba) // (3 ** len(past))
                check((1 << u) * y == 3 ** len(past) * x + ba,
                      "two_sided_past_identity")
                check(x > 0 and x & 1 == 1, "two_sided_positive_predecessor")
                history = exact_word(x, past, "generic_actual_past_words")
                check(history[-1] == y, "generic_actual_past_words")
                forward = exact_word(y, future, "generic_actual_future_words")
                check((1 << v) * forward[-1] == 3 ** len(future) * y + bf,
                      "two_sided_future_identity")
                centers.append(y)
            check(all((y - centers[0]) % modulus == 0 for y in centers),
                  "two_sided_class_spacing")
            cells += 1
    # Dropping terminal oddness merges distinct last valuations.
    check(v2(3 * 1 + 1) == 2 and v2(3 * 5 + 1) == 4 and 1 % 4 == 5 % 4,
          "terminal_bit_negative_control")
    DETAILS["generic_two_sided_cells"] = cells
    DETAILS["generic_word_maximum_total"] = 5


def capacity_controls():
    for modulus in range(1, 33):
        for residue in range(modulus):
            for denominator in (1, 2, 3):
                for width_numerator in range(1, 10):
                    left = F(-2 * modulus + residue, denominator)
                    width = F(width_numerator * modulus, denominator)
                    right = left + width
                    first = (left.numerator // (left.denominator * modulus)) - 3
                    last = ceiling(right / modulus) + 3
                    count = sum(left < residue + t * modulus < right
                                for t in range(first, last + 1))
                    check(count <= ceiling(width / modulus), "open_interval_crt_capacity")
    # Exact integer-width boundary: a closed interval could contain one more.
    for modulus in range(1, 17):
        check(sum(0 < t * modulus < 3 * modulus for t in range(4)) == 2,
              "open_interval_boundary")
        check(sum(0 <= t * modulus <= 3 * modulus for t in range(4)) == 4,
              "closed_interval_negative_control")


def fixed_cylinder_controls():
    base_source = (3 ** 165 + 13) // 128
    for bits in range(1, 89):
        check(source_mod(0, bits) == base_source % (1 << bits), "base_modular_source")
    extension_words = words_at_most(5)
    future_words = words_at_most(4)
    for extension in extension_words:
        word = P + extension
        total, numerator = ordered(word)
        depth = total - 51
        inverse = inverse_parameter(word)
        bits = 5
        outputs = [endpoint_mod(inverse + (1 << depth) * t, word, bits + 1)
                   for t in range(1 << bits)]
        check(sorted(outputs) == list(range(1, 1 << (bits + 1), 2)),
              "fixed_cylinder_odd_permutation")
        for t, s in combinations(range(1 << bits), 2):
            check(v2(outputs[t] - outputs[s]) == 1 + v2(t - s),
                  "fixed_cylinder_isometry")
        for future in future_words:
            v, _ = ordered(future)
            refined = inverse_parameter(word + future)
            check(refined % (1 << depth) == inverse, "nested_source_refinement")
            desired = source_residue(future)
            matches = [t for t in range(1 << v)
                       if endpoint_mod(inverse + (1 << depth) * t, word, v + 1) == desired]
            check(matches == [(refined - inverse) // (1 << depth)],
                  "unique_future_refinement")
        # Ternary suffixes are automatic algebraic consequences of fixed W.
        generic_source = source_residue(word) + (1 << (total + 1))
        generic_y = (3 ** len(word) * generic_source + numerator) >> total
        for length in range(1, min(8, len(word)) + 1):
            suffix = word[-length:]
            u, b = ordered(suffix)
            check((1 << u) * generic_y % (3 ** length) == b % (3 ** length),
                  "fixed_suffix_ternary_redundancy")
    # All completed prefixes of one word have nested exact parameter classes.
    for extension in words_at_most(6):
        word = P + extension
        full_depth = sum(extension)
        full_inverse = inverse_parameter(word)
        prefixes = [P + extension[:i] for i in range(len(extension) + 1)]
        conditions = [(sum(w) - 51, inverse_parameter(w)) for w in prefixes]
        survivors = [j for j in range(1 << full_depth)
                     if all(j % (1 << k) == residue for k, residue in conditions)]
        check(survivors == [full_inverse], "joint_nested_prefix_count")
    DETAILS["fixed_prefix_extensions"] = len(extension_words)
    DETAILS["nonbase_precision_scope"] = "Only fixed finite modular source residues; no full nonbase source or moving horizon."


def base_renewal_controls(Q, source):
    L = 163
    n = 17 * L // 8
    N = (1 << L) - 1
    states = [source]
    vals = []
    totals = [0]
    while states[-1] >= N:
        raw = 3 * states[-1] + 1
        a = v2(raw)
        vals.append(a)
        states.append(raw >> a)
        totals.append(totals[-1] + a)
    check(tuple(vals[:16]) == P, "actual_base_prefix")
    first_descent = len(states) - 1
    check(first_descent == 216, "actual_base_guard_boundary")
    barriers = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(len(states))]
    E = 1 + F(n, 3)
    k = {depth: (12 * (L + depth) + 18) // 19 for depth in (5, 6)}
    complete_history = Q + tuple(vals)
    cuts = 0
    for cut in range(16, first_descent):
        anchor = 16
        selected = []
        weighted = []
        while anchor <= cut:
            end = anchor + 1
            while end <= cut and totals[end] <= barriers[anchor]:
                end += 1
            terminal = end - 1
            ell = terminal - anchor
            undershoot = barriers[anchor] - totals[terminal]
            if ell <= 3 and undershoot + ell <= 4:
                slack = barriers[terminal] - totals[terminal]
                check(0 <= slack <= 6, "actual_expensive_terminal_level")
                selected.append((terminal, slack))
                if slack <= 5:
                    weighted.append((terminal, slack))
            anchor = end
        for depth, endpoints in ((6, selected), (5, weighted)):
            dictionary = []
            for terminal, slack in endpoints:
                end_position = len(Q) + terminal
                word = complete_history[end_position - k[depth]:end_position]
                check(len(word) == k[depth], "actual_base_past_window_fitting")
                check((1 << L) < states[terminal] < (1 << (depth + 1)) * ((1 << L) + E),
                      "actual_base_union_strip")
                dictionary.append(word)
            check(len(dictionary) == len(set(dictionary)), "actual_base_global_injection")
        level_counts = Counter(slack for _, slack in weighted)
        charge = sum(WEIGHTS[slack] for _, slack in weighted)
        check(charge == sum(WEIGHTS[level] * level_counts[level] for level in range(6)),
              "actual_weighted_dictionary_identity")
        cuts += 1
    DETAILS["actual_base_guarded_prefix_cuts"] = cuts
    DETAILS["actual_base_cut_range"] = [16, first_descent - 1]
    DETAILS["base_final_cut"] = {"cut": first_descent - 1, "B_star": len(selected),
                                 "weighted_charge": charge, "charged_terminals": weighted}


def main():
    Q, source = prehistory_controls()
    strip_controls()
    two_sided_controls()
    capacity_controls()
    fixed_cylinder_controls()
    base_renewal_controls(Q, source)
    dependencies = [
        HERE / "SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md",
        HERE / "verify_source_windows.py",
        HERE / "report_fragment.tex",
        ROOT / "research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md",
        ROOT / "research_directions/post-stopping-carry-2026-12-08/arithmetic/CONSTANT_SLACK_RESIDENCE.md",
        ROOT / "research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md",
        ROOT / "research_directions/source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md",
        ROOT / "research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md",
    ]
    receipt = {
        "status": "passed",
        "baseline": "e731a87a42f0c29361c10958a13299b836807c8e",
        "provenance": "Fresh reconstruction and execution after workspace rollback; not byte-identical recovery of lost snapshot61b44857 and not reuse of its counts.",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in dependencies},
        "scope": [
            "Written ordinary proofs establish uniform statements; finite controls do not prove a source-count bound.",
            "Generic two-sided centers are not prescribed-source trajectories.",
            "Only r=4 is materialized; nonbase examples use fixed finite modular precision.",
            "The200base controls end at guarded cuts16..215; they are not the full declared cutq.",
            "Inherited distinctness, guard equivalence and source isometry retain their published scope.",
            "No historical suite, Lean replay, new external theorem or external peer review."
        ]
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"], "categories": receipt["categories"], "details": DETAILS}, indent=2))


if __name__ == "__main__":
    main()
