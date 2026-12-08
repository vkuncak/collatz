#!/usr/bin/env python3
"""Exact finite controls for the actual-source early carry upper theorem."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
DETAILS = {}
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)


def check(value, category):
    if not value:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    return (value & -value).bit_length() - 1


def compositions(total, length):
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - length + 2):
        for rest in compositions(total - first, length - 1):
            yield (first,) + rest


def word_carry(word, gamma):
    result = Q(0)
    total = 0
    for i, valuation in enumerate(word, 1):
        total += valuation
        result += Q(2 ** total, 3 ** i) / (3 * gamma)
    return result


def budget_controls():
    profiles = 0
    for budget in range(1, 14):
        for length in range(1, budget + 1):
            gamma = Q(7, 3)
            expected = Q(2 ** (budget - length + 1), 3) / gamma * (1 - Q(2, 3) ** length)
            values = []
            for total in range(length, budget + 1):
                for word in compositions(total, length):
                    value = word_carry(word, gamma)
                    check(value <= expected, "exhaustive_positive_budget")
                    values.append(value)
                    profiles += 1
            check(max(values) == expected, "attained_budget_maximum")
            check(word_carry((budget - length + 1,) + (1,) * (length - 1), gamma)
                  == expected, "attained_budget_maximum")
    DETAILS["positive_budget_words"] = profiles


def integer_window(r):
    bits = (6 * 10 ** 16 * (r + 1)).bit_length()
    return ((84 * r) // 53 - 6) // bits


def integer_certificate_controls():
    check(3 ** 12 > 2 ** 19, "integer_power_inputs")
    check(3 ** 53 > 2 ** 84, "integer_power_inputs")
    check(3 ** 2 > 2 ** 3, "integer_power_inputs")
    check(54 < 2 ** 6, "integer_power_inputs")
    for r in range(4, 1025):
        A = 3 ** r + 21
        L = 2 * 3 ** r + 1
        upper_D = 6 * 10 ** 16 * (r + 1)
        J = integer_window(r)
        check(J >= 0, "integer_window_certificates")
        check(54 * upper_D ** J < 3 ** r < A, "integer_window_certificates")
        check(J < r, "integer_window_certificates")
        # A deliberately looser integer scalar path: this checks the
        # envelope arithmetic, not the actual canonical trajectory.
        V = 54
        scalar = []
        for k in range(1, J + 1):
            previous = V
            V = upper_D * V - 5
            check(V + 4 < upper_D * previous, "strict_integer_envelope")
            check(V + 4 < A, "strict_integer_envelope")
            scalar.append(V - 3)
        for k, cumulative in enumerate(scalar, 1):
            check(cumulative <= A - 8 - J + k, "terminal_budget_positivity")
            lower_barrier = (19 * (L + 18 + k)) // 12 - L - 7
            check(lower_barrier - cumulative >= (L + 108 + 12 * J + 7 * k) // 12,
                  "symbolic_slack_margin")
        check(12 * (L + A - J) - 19 * (L + 19) == -L - 115 - 12 * J,
              "exponential_bound_exponents")
        check(12 * (L + A - 2) - 19 * (L + 19) == -L - 139,
              "exponential_bound_exponents")
    first = 4 + 2 ** 54
    bits = (6 * 10 ** 16 * (first + 1)).bit_length()
    J = integer_window(first)
    old = (3 * first - 12) // (112 + 2 * first.bit_length())
    check(bits == 110, "first_nonbase_integer_certificate")
    check(J == 259555656054285, "first_nonbase_integer_certificate")
    check(old == 243437817695702 and J > old, "first_nonbase_integer_certificate")
    DETAILS["first_nonbase"] = {"r": first, "integer_window": J,
                               "previous_integer_window": old,
                               "no_source_or_3_to_r_materialized": True}


def algebraic_window_controls():
    cases = 0
    for L in range(163, 514, 10):
        A = (L + 41) // 2
        gamma_p = Q(3 ** (L + 18), 2 ** (L + 58))
        for J in range(1, 7):
            budget = A - 59
            word = (budget - J + 1,) + (1,) * (J - 1)
            value = word_carry(word, gamma_p)
            epsilon = Q(2 ** (L + A - J), 3 ** (L + 19)) * (1 - Q(2, 3) ** J)
            prior = Q(2 ** (L + A - 2), 3 ** (L + 19)) * (1 - Q(1, 3) ** J)
            check(value == epsilon, "source_window_budget_specialization")
            check(epsilon <= prior, "positive_budget_improvement")
            check(epsilon == prior if J == 1 else epsilon < prior,
                  "positive_budget_improvement")
            check(epsilon ** 12 * 2 ** (L + 139) < 1, "exact_exponential_upper_bounds")
            check(epsilon ** 12 * 2 ** (L + 115 + 12 * J) < 1,
                  "exact_exponential_upper_bounds")
            QJ = Q(2 ** (L + A - J - 1), 3 ** (L + 18))
            total = 51
            reciprocals = []
            for k, valuation in enumerate(word, 1):
                total += valuation
                inverse = Q(2 ** (L + 7 + total), 3 ** (L + 18 + k))
                check(inverse == QJ * Q(2, 3) ** k, "termwise_budget_profile")
                actual_barrier = (3 ** (L + 18 + k)).bit_length() - 1 - L - 7
                check(actual_barrier - total >= (L + 108 + 12 * J + 7 * k) // 12,
                      "exact_slack_margin")
                reciprocals.append(inverse)
            for exponent in (1, 2, 3):
                upper = QJ ** exponent * Q(2 ** exponent, 3 ** exponent - 2 ** exponent)
                upper *= 1 - Q(2, 3) ** (exponent * J)
                check(sum(x ** exponent for x in reciprocals) == upper,
                      "reciprocal_moment_identity")
            cases += 1
    DETAILS["algebraic_window_profiles"] = cases
    DETAILS["algebraic_window_scope"] = "Budget extremizers at auxiliary odd L; not actual nonbase source trajectories."


def mechanical_control(L):
    h = L // 4
    powers = [3 ** i for i in range(h + 1)]
    sums = [power.bit_length() - 1 for power in powers]
    valuations = [sums[i] - sums[i - 1] for i in range(1, h + 1)]
    check(valuations[:3] == [1, 2, 1], "mechanical_source_cylinders")
    check(sums[-1] <= 2 * h - 2, "mechanical_source_cylinders")
    numerator = sum(3 ** (h - 1 - i) * 2 ** sums[i] for i in range(h))
    modulus = 1 << (sums[-1] + 1)
    residue = ((1 << sums[-1]) - numerator) * pow(3 ** h, -1, modulus) % modulus
    x = (1 << L) + residue
    y = x
    target = (1 << L) - 1
    initial_gamma = Q(x, 1 << L)
    states = [x]
    carry = Q(0)
    for i in range(h + 1):
        gamma = initial_gamma * Q(powers[i], 1 << sums[i])
        check(1 < gamma < 2, "actual_small_initial_carry_coefficients")
        check(Q(y, 1) / gamma - (1 << L) == carry, "actual_normalized_carry_replay")
        check(target < y < 3 * target, "actual_mechanical_target_guards")
        if i < h:
            carry += 1 / (3 * gamma)
            a = valuations[i]
            odd_numerator = 3 * y + 1
            check(v2(odd_numerator) == a, "actual_mechanical_valuations")
            intermediate = odd_numerator // 2
            check(intermediate > target, "actual_mechanical_target_guards")
            for _ in range(a - 1):
                intermediate //= 2
                check(intermediate > target, "actual_mechanical_target_guards")
            y = intermediate
            states.append(y)
    check(len(states) == len(set(states)), "actual_mechanical_distinctness")
    check(Q(x, 1) / initial_gamma - (1 << L) == 0, "zero_initial_normalized_carry")
    m = 17 * L // 8 - 16
    check(carry > Q(h, 6) > Q(m, 60), "generic_local_target_failure")
    check(Q(h, 6) - Q(m, 60) >= Q(3 * L + 68, 480), "generic_local_target_failure")
    return {"L": L, "h": h, "distinct_states": len(states),
            "carry_numerator_bits": carry.numerator.bit_length(),
            "scope": "Actual substitute source; changed normalization; no guards after h asserted."}


def base_source_control():
    r, L = 4, 163
    source = (3 ** 165 + 13) // 128
    state = source
    for valuation in P:
        check(v2(3 * state + 1) == valuation, "actual_base_prefix")
        state = (3 * state + 1) >> valuation
    check(integer_window(r) == 0, "actual_base_empty_window")
    # D>C(r+1)>A/54, so the logarithmic window is empty as well.
    check(2 * 10 ** 16 * (r + 1) * 54 > 3 ** r + 21,
          "actual_base_empty_window")
    check(v2(3 * state + 1) == 2, "actual_base_prefix")
    DETAILS["base_source"] = {"r": r, "L": L, "certified_window": 0,
                              "next_valuation": 2,
                              "scope": "No nonempty base window inferred from the uniform formula."}


def main():
    budget_controls()
    integer_certificate_controls()
    algebraic_window_controls()
    base_source_control()
    DETAILS["actual_generic_controls"] = [mechanical_control(L) for L in
                                          list(range(12, 101)) + [128, 163, 256, 512, 1024]]
    paths = [HERE / "ACTUAL_EARLY_CARRY_UPPER_BOUND.md", Path(__file__).resolve()]
    fragment = HERE / "report_fragment.tex"
    if fragment.exists():
        paths.append(fragment)
    paths += [ROOT / p for p in (
        "research_directions/source-occupation-2026-12-08/source/SOURCE_TIME_AND_SHALLOW_ENTRY.md",
        "research_directions/source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md",
        "research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md",
        "research_directions/occupation-and-switch-extensions-2026-12-08/GENERIC_OCCUPATION_OBSTRUCTION.md")]
    receipt = {"status": "passed", "assertions": sum(COUNTS.values()),
               "categories": dict(sorted(COUNTS.items())),
               "baseline": "d0f5c28f4d1c4d38492347faa4603fc5eb983255",
               "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                          for path in paths},
               "details": DETAILS,
               "limitations": ["No nonbase prescribed full source trajectory was materialized.",
                               "No imported Yu theorem, Lean proof, or historical suite was replayed.",
                               "Generic actual controls change source and normalization; they do not contradict the canonical target."]}
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "assertions": receipt["assertions"],
                      "categories": receipt["categories"]}, sort_keys=True))


if __name__ == "__main__":
    main()
