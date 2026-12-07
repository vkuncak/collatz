#!/usr/bin/env python3
"""Exact finite controls for the all-prefix effective odd-run corollary.

The universal inequality uses the separately inspected Yu theorem.
This script checks only finite algebra, branch/run identities, and the
integer majorants.  It uses no floats and imports no repository helper.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import groupby, product
from math import factorial
from pathlib import Path
import json


C = 2 * 10**16
K0 = 22000 * 41**6 * 8


def v2(value):
    assert value > 0
    return (value & -value).bit_length() - 1


def offset(word):
    beta = ones = 0
    for t, bit in enumerate(word):
        if bit:
            beta = 3 * beta + (1 << t)
            ones += 1
    return ones, beta


def run_counts(word):
    groups = [(bit, len(list(items))) for bit, items in groupby(word)]
    return len(groups), sum(bit for bit, _ in groups), groups


def check_formal_cofactors():
    words_checked = cofactor_cases = 0
    for length in range(11):
        for word in product((0, 1), repeat=length):
            ones, beta = offset(word)
            assert 0 <= beta <= 3**length - 2**length
            runs, odd_runs, _ = run_counts(word)
            assert runs <= 2 * odd_runs + 1
            for c in (13, 29):
                base = c * 3**ones + 64 * beta
                shifted = base + 2 ** (length + 6)
                assert base > 0 and base & 1 and shifted & 1
                assert base <= shifted <= (c + 64) * 3**length <= 93 * 3**length
                cofactor_cases += 1
            words_checked += 1
    return {"max_word_length": 10, "binary_words": words_checked, "cofactor_cases": cofactor_cases}


def check_maximal_runs():
    even = odd = longest = 0
    for original in range(1, 4097):
        bit = original & 1
        expected = v2(original + bit)
        state = original
        for _ in range(expected):
            assert state & 1 == bit
            state = (3 * state + 1) // 2 if bit else state // 2
        assert state & 1 != bit
        closed = 3**expected * ((original + 1) >> expected) - 1 if bit else original >> expected
        assert state == closed
        odd += bit
        even += 1 - bit
        longest = max(longest, expected)
    return {"positive_starts": 4096, "even_starts": even, "odd_starts": odd, "longest_run": longest}


def check_actual_prefixes():
    rows = []
    identities = boundary_cases = 0
    for r in range(1, 7):
        length = 2 * 3**r + 1
        c = 29 if r & 1 else 13
        power = 3 ** (length + 2)
        assert (power + c) % 64 == 0
        state = (power + c) // 64
        beta = ones = 0
        word = []
        longest = 0
        for t in range(257):
            base = c * 3**ones + 64 * beta
            exponent = length + 2 + ones
            assert power * 3**ones + base == 2 ** (t + 6) * state
            bit = state & 1
            cofactor = base + bit * 2 ** (t + 6)
            run = v2(state + bit)
            assert v2(3**exponent + cofactor) == t + 6 + run
            assert exponent <= 3 ** (r + 1) * (t + 1)
            assert cofactor & 1
            assert cofactor <= 93 * 3**t
            # A safe integer majorant of the natural logarithm in (4).
            natural_log_upper = (t + 1).bit_length()
            assert t + run + 6 < C * (t + 1) * (r + 1 + natural_log_upper)
            identities += 1
            longest = max(longest, run)
            if t == 256:
                break
            word.append(bit)
            if bit:
                beta = 3 * beta + (1 << t)
                ones += 1
                state = (3 * state + 1) // 2
            else:
                state //= 2
        samples = []
        for horizon in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256):
            runs, odd_runs, groups = run_counts(word[:horizon])
            # ln(T+1) < bit_length(T), including powers-of-two boundaries.
            multiplier = C * (r + 1 + horizon.bit_length())
            time = 0
            for _, size in groups:
                following = time + size
                assert following + 1 < multiplier * (time + 1)
                time = following
                boundary_cases += 1
            assert time == horizon
            assert horizon + 1 < multiplier**runs <= multiplier ** (2 * odd_runs + 1)
            samples.append({"T": horizon, "constant_runs": runs, "odd_runs": odd_runs})
        rows.append({"r": r, "L": length, "prefix_bits": 256, "longest_remaining_run_checked": longest, "counts": samples})
    return {"moving_cofactor_identities": identities, "clipped_run_boundaries": boundary_cases, "rows": rows}


def check_constants_and_deadlines():
    assert K0 == 836018346416000
    assert 20 * K0 == 16720366928320000 < C
    assert Fraction(57, 2) ** 2 * 2 < 41**2
    exp4_lower = sum((Fraction(4**j, factorial(j)) for j in range(6)), Fraction(0))
    exp5_lower = sum((Fraction(5**j, factorial(j)) for j in range(7)), Fraction(0))
    assert exp4_lower > 40
    assert exp5_lower > 93
    assert 6 * 10**16 < 3**36
    assert 51 < 3**4
    propagation = 0
    direct = []
    for m in range(1, 65):
        r0, exponent = 50 * m * m, 2 * m - 1
        difference = r0 - exponent * (2 * m + 38)
        assert difference == 46 * (m - 1) ** 2 + 18 * (m - 1) + 10 > 0
        assert m <= 3 ** (m - 1)
        for r in range(r0, r0 + 17):
            assert exponent <= r + 1
            assert (r + 2) ** exponent < 3 * (r + 1) ** exponent
            propagation += 1
        if m <= 8:
            deadline = (6 * 10**16 * (r0 + 1)) ** exponent
            assert deadline < 3**r0 < 2 * 3**r0 + 1
            direct.append({"R": m - 1, "r0": r0, "deadline_bit_length": deadline.bit_length()})
    return {
        "K0": K0, "20K0": 20 * K0, "C": C,
        "rational_lower_bound_exp4": str(exp4_lower),
        "rational_lower_bound_exp5": str(exp5_lower),
        "deadline_identity_m_through": 64,
        "propagation_controls": propagation,
        "direct_deadline_checks": direct,
    }


def main():
    result = {
        "schema": 1,
        "status": "passed_exact_finite_controls",
        "scope": "No empirical verification of Yu or an all-index parity balance claim. Only small exact algebra and boundary controls.",
        "external_input": {"url": "https://www.numdam.org/article/CM_1994__91_3_241_0.pdf", "printed_pages_inspected_separately": [241, 242]},
        "formal_cofactors": check_formal_cofactors(),
        "maximal_run_formulas": check_maximal_runs(),
        "short_actual_prefixes": check_actual_prefixes(),
        "constants_and_deadlines": check_constants_and_deadlines(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
