#!/usr/bin/env python3
"""Exact finite controls for canonical capped covers; no orbit theorem."""
from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMPONENT = Path(__file__).resolve().parent
ASSERTIONS = 0
COUNTS = Counter()


def check(condition: bool, message: object = '') -> None:
    global ASSERTIONS
    ASSERTIONS += 1
    if not condition:
        raise AssertionError(message)


def barrier(exponent: int, length: int) -> list[int]:
    base = (3 ** exponent).bit_length() - 1
    return [(3 ** (exponent + i)).bit_length() - 1 - base
            for i in range(length + 1)]


def valid(B: list[int], T: list[int], a: int, b: int) -> bool:
    return (b > a and (b - a) % 2 == 0
            and all(T[a + h] <= B[a] - 1 + (3 * h + 1) // 2
                    for h in range(1, b - a + 1)))


def farthest_reference(B: list[int], T: list[int]) -> list[int]:
    d = len(B) - 1
    return [max([a] + [b for b in range(a + 2, d + 1, 2)
                       if valid(B, T, a, b)])
            for a in range(d + 1)]


def farthest_linear(B: list[int], T: list[int]) -> list[int]:
    d = len(B) - 1
    F = list(range(d + 1))
    for parity in (0, 1):
        b = parity
        for a in range(parity, d + 1, 2):
            b = max(a, b)
            while b + 2 <= d:
                if (T[b + 1] <= B[a] - 1 + (3 * (b + 1 - a) + 1) // 2
                        and T[b + 2] <= B[a] - 1 + 3 * (b + 2 - a) // 2):
                    b += 2
                else:
                    break
            F[a] = b
    return F


def maximum_matching_coverage(B: list[int], T: list[int]) -> int:
    d = len(B) - 1
    i = 1
    covered = 0
    while i < d:
        if T[i] <= B[i - 1] + 1 and T[i + 1] <= B[i - 1] + 2:
            covered += 2
            i += 2
        else:
            i += 1
    return covered


def coverage_reference(B: list[int], T: list[int]) -> int:
    d = len(B) - 1

    @lru_cache(None)
    def recur(i: int) -> int:
        if i > d:
            return 0
        return max([recur(i + 1)]
                   + [b - i + 1 + recur(b + 1)
                      for b in range(i + 1, d + 1, 2)
                      if valid(B, T, i - 1, b)])
    return recur(1)


def best(*values: int | None) -> int | None:
    available = [v for v in values if v is not None]
    return max(available) if available else None


def score_linear(B: list[int], T: list[int], w: int, c: int, g: int) -> int:
    d = len(B) - 1
    F = farthest_linear(B, T)
    C: list[int | None] = [None] * (d + 1)
    D: list[int | None] = [None] * (d + 1)
    C[0] = 0
    windows: list[deque[tuple[int, int]]] = [deque(), deque()]
    for i in range(1, d + 1):
        D[i] = best(D[i - 1], C[i - 1] - g if C[i - 1] is not None else None)
        a = i - 2
        window = windows[i % 2]
        if a >= 0:
            previous = best(C[a], D[a])
            if previous is not None:
                value = previous - w * a
                while window and window[-1][1] <= value:
                    window.pop()
                window.append((a, value))
        while window and F[window[0][0]] < i:
            window.popleft()
        if window:
            C[i] = w * i - c + window[0][1]
    result = best(D[d], C[d] - g if C[d] is not None else None)
    assert result is not None
    return result


def score_reference(B: list[int], T: list[int], w: int, c: int, g: int) -> int:
    """Enumerate every admissible next interval/gap; no sliding window."""
    d = len(B) - 1

    @lru_cache(None)
    def recur(i: int, in_gap: bool) -> int:
        if i > d:
            return 0 if in_gap else -g  # compulsory unexposed final gap
        choices = [recur(i + 1, True) - (0 if in_gap else g)]
        for b in range(i + 1, d + 1, 2):
            if valid(B, T, i - 1, b):
                choices.append(w * (b - i + 1) - c + recur(b + 1, False))
        return max(choices)
    return recur(1, False)


def greedy_full(B: list[int], T: list[int]) -> int | None:
    M = (len(B) - 1) // 2
    A = [B[2 * b] - 3 * b - 1 for b in range(M + 1)]
    W = [0] + [max(T[2 * k - 1] - (3 * k - 1), T[2 * k] - 3 * k)
                 for k in range(1, M + 1)]
    b = blocks = 0
    while b < M:
        c = b
        while c < M and W[c + 1] <= A[b]:
            c += 1
        if c == b:
            return None
        blocks += 1
        b = c
    return blocks


def full_reference(B: list[int], T: list[int]) -> int | None:
    end = 2 * ((len(B) - 1) // 2)

    @lru_cache(None)
    def recur(a: int) -> int | None:
        if a == end:
            return 0
        options = []
        for b in range(a + 2, end + 1, 2):
            if valid(B, T, a, b):
                remainder = recur(b)
                if remainder is not None:
                    options.append(1 + remainder)
        return min(options) if options else None
    return recur(0)


def prefixes(B: list[int], initial: int):
    d = len(B) - 1
    T = [initial]

    def recur(i: int):
        if i > d:
            yield T.copy()
            return
        for value in range(T[-1] + 1, B[i] + 1):
            T.append(value)
            yield from recur(i + 1)
            T.pop()
    yield from recur(1)


def verify_prefix(B: list[int], T: list[int], costs: list[tuple[int, int, int]]) -> None:
    F = farthest_linear(B, T)
    check(F == farthest_reference(B, T), ('farthest', B, T, F))
    check(all(F[a] <= F[a + 2] for a in range(len(B) - 2)), ('monotonicity', B, T))
    capacity = maximum_matching_coverage(B, T)
    check(capacity == coverage_reference(B, T), ('matching', B, T))
    d = len(B) - 1
    eligible = [T[i] <= B[i - 1] + 1 and T[i + 1] <= B[i - 1] + 2
                for i in range(1, d)]
    components = [1]
    for edge in eligible:
        if edge:
            components[-1] += 1
        else:
            components.append(1)
    bad = sum(not edge for edge in eligible)
    E0 = sum(B[i] - T[i] == 0 for i in range(1, d + 1))
    E1 = sum(B[i] - T[i] <= 1 for i in range(1, d + 1))
    check(capacity == d - sum(length % 2 for length in components), ('odd components', B, T))
    check(bad <= E0 + E1, ('bad-edge charge', B, T))
    check(capacity >= max(0, d - E0 - E1 - 1), ('shallow capacity', B, T))
    COUNTS['capacity_shallow_bridge_controls'] += 1
    check(greedy_full(B, T) == full_reference(B, T), ('greedy', B, T))
    all_pairs = all(T[i] <= B[i - 1] + 1 and T[i + 1] <= B[i - 1] + 2
                    for i in range(1, len(B) - 1, 2))
    check((greedy_full(B, T) is not None) == all_pairs, ('full existence', B, T))
    for cost in costs:
        check(score_linear(B, T, *cost) == score_reference(B, T, *cost),
              ('score', B, T, cost))
        COUNTS['score_comparisons'] += 1


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=COMPONENT / 'cap_cover_receipt.json')
    args = parser.parse_args()
    costs = [(1, 1, 0), (7, 9, 2), (3, 15, 5), (108477, 1530000, 60000)]
    check(3 ** 2 > 2 ** 3)
    check(3 ** 3 < 2 ** 5)
    check(3 ** 12 > 2 ** 19)
    check(Fraction(72682) - Fraction(5 * 108477, 8) == Fraction(39071, 8))
    check(-72682 + 2950000 - 2 * 108477 == 2660364)
    check(10 * 108477 - 1530000 == -445230)

    for exponent in range(1, 9):
        for d in range(2, 8):
            B = barrier(exponent, d)
            for slack in range(3):
                for T in prefixes(B, -slack):
                    verify_prefix(B, T, costs)
                    COUNTS['exhaustive_feasible_prefixes'] += 1

    # Larger deterministic controls permit beneficial blocks and nontrivial
    # gap/restart choices at the published costs, beyond the small exhaustive range.
    for exponent in (1, 5, 12, 19, 31):
        for d in (12, 20, 35, 60):
            B = barrier(exponent, d)
            controls = [[-4 + i for i in range(d + 1)]]
            controls.extend([[v - slack for v in B] for slack in range(7)])
            for seed in range(5):
                T = [-4]
                for i in range(1, d + 1):
                    T.append(min(B[i], T[-1] + 1 + ((i * 17 + seed * 11) % 5)))
                controls.append(T)
            for T in controls:
                verify_prefix(B, T, costs)
                COUNTS['larger_deterministic_prefixes'] += 1

    # Exact capacity and maximal-block consequences for the formal slack-one
    # control, with phases generated by exact powers rather than float logs.
    for exponent in range(1, 65):
        for d in range(12, 161):
            B = barrier(exponent, d)
            T = [v - 1 for v in B]
            capacity = maximum_matching_coverage(B, T)
            check(capacity == 4 * d - 2 * (B[d] - B[0]), ('slack-one capacity', exponent, d))
            check(Fraction(capacity) < Fraction(5 * d, 6) + 2)
            F = farthest_linear(B, T)
            check(max(F[a] - a for a in range(d + 1)) <= 10)
            check(score_linear(B, T, 108477, 1530000, 60000) == -60000)
            COUNTS['slack_one_phase_length_controls'] += 1

    # Single aligned bad pair with positive increments and no other bad pair.
    for exponent in range(1, 65):
        d = 20
        B = barrier(exponent, d)
        increments = [B[i] - B[i - 1] for i in range(1, d + 1)]
        end = next(i for i in range(2, 13, 2)
                   if increments[i - 2:i] == [2, 2])
        check(increments[end:end + 2] == [1, 2])
        slack = [2] * (d + 1)
        slack[end] = slack[end + 1] = 1
        T = [B[i] - slack[i] for i in range(d + 1)]
        check(all(T[i] > T[i - 1] for i in range(1, d + 1)))
        invalid = [i for i in range(1, d, 2)
                   if not (T[i] <= B[i - 1] + 1 and T[i + 1] <= B[i - 1] + 2)]
        check(invalid == [end - 1], ('isolated obstruction', exponent, invalid, end))
        check(greedy_full(B, T) is None)
        COUNTS['single_obstruction_controls'] += 1

    dependencies = [
        Path(__file__).relative_to(ROOT).as_posix(),
        (COMPONENT / 'CANONICAL_CAP_COVERS.md').relative_to(ROOT).as_posix(),
        'research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md',
        'research_directions/switch-defect-continuation-2026-12-08/review/SCATTERED_SWITCH_LIMITATION.md',
    ]
    receipt = {
        'status': 'passed',
        'date': '2026-12-08',
        'baseline_commit': '2276b243f2dfa5555e2abce3d4abfb1e8b108393',
        'assertions': ASSERTIONS,
        'counts': dict(COUNTS),
        'cost_controls': costs,
        'source_sha256': {rel: hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
                          for rel in dependencies},
        'scope': [
            'Exact integer-power barrier phases and finite feasible cumulative prefixes.',
            'Compare linear cover algorithms with exhaustive interval/schedule recurrences.',
            'Matching capacity allows gaps, either start parity, and unlimited blocks.',
            'Full-prefix greedy result applies only to adjacent even blocks covering the whole even prefix.',
            'Slack-one and isolated-pair controls are formal; no prescribed-source compatibility or actual survivor is asserted.',
            'Uniform results rely on the written proofs; no actual-source cover theorem, historical replay, or Lean build.',
        ],
    }
    args.output.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': ASSERTIONS, 'counts': dict(COUNTS),
                      'receipt': args.output.relative_to(ROOT).as_posix()
                      if args.output.is_relative_to(ROOT) else str(args.output)}))


if __name__ == '__main__':
    main()
