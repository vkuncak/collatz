#!/usr/bin/env python3
"""Independent finite checks for the post-Mersenne one-run exclusion.

Only stdout is written. The uniform statement is proved in
RATIONAL_FAMILIES.md; these are finite arithmetic checks of it.
"""

from __future__ import annotations

import argparse
import json
from itertools import product


def shortcut(n: int) -> int:
    return (3 * n + 1) // 2 if n & 1 else n // 2


def valuation(n: int, prime: int) -> int:
    if n == 0:
        raise ValueError("valuation of zero is not finite")
    n = abs(n)
    result = 0
    while n % prime == 0:
        n //= prime
        result += 1
    return result


def exact_window(L: int) -> int:
    """Largest t>=1 with 3**L-1 >= 2**(L+1)*3**(t-1)."""
    if L < 2:
        raise ValueError("L must be at least two")
    available = 3**L - 1
    required = 2 ** (L + 1)
    t = 0
    while available >= required:
        t += 1
        required *= 3
    return t


def smaller_one_run_sources(Y: int, L: int) -> tuple[list[dict], int]:
    """Complete one-odd-run inversion with source below 2**L-1.

    A candidate satisfies a<=L-1 and
    2**b * Y <= 2*3**(L-1)-2. For each b the largest admissible a
    gives the least source; all smaller a give larger sources.
    """
    if Y <= 0 or L < 2:
        raise ValueError("positive Y and L>=2 are required")
    N = 2**L - 1
    quotient = (2 * 3 ** (L - 1) - 2) // Y
    if quotient < 1:
        return [], 0
    max_b = quotient.bit_length() - 1
    witnesses = []
    for b in range(max_b + 1):
        numerator = (Y << b) + 1
        a = min(valuation(numerator, 3), L - 1)
        if a == 0:
            continue
        m = (1 << a) * (numerator // 3**a) - 1
        if 0 < m < N:
            state = m
            for _ in range(a):
                assert state & 1
                state = shortcut(state)
            for _ in range(b):
                assert not state & 1
                state = shortcut(state)
            assert state == Y
            witnesses.append({"a": a, "b": b, "source": m})
    return witnesses, max_b + 1


def offset_inventory(max_t: int) -> dict:
    words = 0
    for t in range(1, max_t + 1):
        for tail in product((0, 1), repeat=t - 1):
            B = -1
            for current_t, bit in enumerate(tail, 1):
                if bit:
                    B = 3 * B + 2**current_t
            assert B & 1
            assert -1 <= B <= 3 ** (t - 1) - 2**t
            for b in range(t):
                cofactor = B + 2 ** (t - b)
                assert 1 <= cofactor <= 3 ** (t - 1)
            words += 1
    return {"maximum_suffix_length": max_t, "words_checked": words}


def inverse_run(Y: int, a: int, b: int) -> int | None:
    numerator = (Y << b) + 1
    denominator = 3**a
    if numerator % denominator:
        return None
    result = (1 << a) * (numerator // denominator) - 1
    assert result >= 1
    return result


def two_phase_templates() -> dict:
    """Exercise the explicit cutoffs using composed integer inverses.

    In the resonant d=D branch K=1-u, the exclusion is a<=K+r+1.
    A possible smaller source must therefore have total odd count
    a+c>=L+r+3, where c=L+1-K.
    """
    checked = nonempty = exact_returns = 0
    for r in range(1, 7):
        L = 2 * 3**r + 1
        N = 2**L - 1
        D = 5 if r & 1 else 4
        W = (3 ** (L + 1) - 1) // 2**D
        for u, a, b, d in product(range(-4, 3), range(1, 7),
                                  range(1, 7), range(1, 8)):
            assert L + u >= 1
            C = 2 ** (a + b) * (2**D - 2**d) + 2**D * 3**a * (1 - 2**b)
            long_first_excluded = not C or L > valuation(C, 3) - min(u + a, 1)
            if long_first_excluded:
                checked += 1
                intermediate = inverse_run(W, a, d)
                source = None if intermediate is None else inverse_run(intermediate, L + u, b)
                if C:
                    assert source is None
                else:
                    assert (a, b, d) == (1, 1, D - 2)
                    if source is not None:
                        assert source >= N
                        nonempty += 1
                        exact_returns += source == N

            long_last_excluded = (
                L > valuation(2**D - 2**d, 3) - min(u, 1)
                if d != D else u > 1 or a <= (1 - u) + r + 1
            )
            if long_last_excluded:
                checked += 1
                intermediate = inverse_run(W, L + u, d)
                source = None if intermediate is None else inverse_run(intermediate, a, b)
                if d != D or u > 1:
                    assert intermediate is None
                elif source is not None:
                    assert source >= N
                    nonempty += 1
    assert exact_returns == 6
    return {
        "r_min": 1, "r_max": 6,
        "u_min": -4, "u_max": 2,
        "short_odd_length_max": 6,
        "first_even_length_max": 6,
        "last_even_length_max": 7,
        "template_instances_beyond_proved_cutoffs": checked,
        "integral_sources_at_least_original_target": nonempty,
        "exact_reconstructions_of_original_target": exact_returns,
        "smaller_sources": 0,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-L", type=int, default=128, dest="max_L")
    parser.add_argument("--offset-depth", type=int, default=12)
    parser.add_argument("--max-r", type=int, default=8, dest="max_r")
    args = parser.parse_args()
    if args.max_L < 2 or args.offset_depth < 1 or args.max_r < 1:
        parser.error("all ranges must be nonempty")

    inventory = offset_inventory(args.offset_depth)
    checkpoint_count = candidate_count = 0
    for L in range(2, args.max_L + 1):
        N = 2**L - 1
        state = N
        for _ in range(L):
            assert state & 1
            state = shortcut(state)
        assert state == 3**L - 1
        window = exact_window(L)
        assert window >= (L + 1) // 3
        s, B = 0, -1
        for t in range(window + 1):
            if t:
                previous = state
                bit = previous & 1
                state = shortcut(previous)
                if bit:
                    B = 3 * B + 2 ** (t - 1)
                    s += 1
                assert state * 2**t == 3 ** (L + s) + B
                assert -1 <= B <= 3 ** (t - 1) - 2**t
                assert state > N
            witnesses, tested = smaller_one_run_sources(state, L)
            assert not witnesses, (L, t, witnesses)
            checkpoint_count += 1
            candidate_count += tested

    residual_checks = []
    for r in range(1, args.max_r + 1):
        L = 2 * 3**r + 1
        N = 2**L - 1
        state = N
        phase_steps = 0
        for _ in range(2):
            assert state & 1
            while state & 1:
                state = shortcut(state)
                phase_steps += 1
            while not state & 1:
                state = shortcut(state)
                phase_steps += 1
        d = 5 if r & 1 else 4
        assert state == (3 ** (L + 1) - 1) // 2**d
        assert valuation(3 ** (L + 1) - 1, 2) == d
        witnesses, tested = smaller_one_run_sources(state, L)
        assert not witnesses, (r, witnesses)
        residual_checks.append({
            "r": r, "L": L, "d": d,
            "steps_after_initial_odd_run": phase_steps - L,
            "one_run_b_candidates": tested,
            "covered_by_general_window": phase_steps - L <= exact_window(L),
        })

    # A required positive control: 15 -> ... -> 20 after its four odd
    # steps and two even steps, while 13 -> 20 by one odd step.
    L, t, Y = 4, 2, 20
    assert t > exact_window(L)
    control, _ = smaller_one_run_sources(Y, L)
    assert {"a": 1, "b": 0, "source": 13} in control

    print(json.dumps({
        "status": "passed",
        "scope": "Finite independent checks; the uniform proofs are in RATIONAL_FAMILIES.md.",
        "suffix_offset_inventory": inventory,
        "mersenne_window_checks": {
            "L_min": 2, "L_max": args.max_L,
            "checkpoints": checkpoint_count,
            "one_run_b_candidates": candidate_count,
            "smaller_sources": 0,
        },
        "first_two_phase_residual_checks": residual_checks,
        "two_phase_template_checks": two_phase_templates(),
        "nonempty_control": {"L": L, "t": t, "checkpoint": Y,
                             "witnesses": control},
    }, indent=2))


if __name__ == "__main__":
    main()
