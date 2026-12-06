#!/usr/bin/env python3
"""Exact fixed-prefix arithmetic for Mersenne anchors.

The uniform results are proved in PREFIXES.md.  This program checks
finite controls, classifies a supplied word, or performs an explicitly
bounded backward search.  It never interprets an unsuccessful bounded
search as a universal absence theorem.
"""

from __future__ import annotations

import argparse
import json


KNOWN_WORD = "1111011100101111110100"


def affine_data(word: str) -> tuple[int, int, int]:
    s = beta = 0
    for j, bit in enumerate(word):
        if bit == "1":
            s += 1
            beta = 3 * beta + (1 << j)
        elif bit != "0":
            raise ValueError("a parity word contains only 0 and 1")
    return len(word), s, beta


def valuation3(n: int) -> int:
    if n == 0:
        raise ValueError("zero has no finite ternary valuation")
    n = abs(n)
    result = 0
    while n % 3 == 0:
        n //= 3
        result += 1
    return result


def replay(start: int, word: str) -> int:
    n = start
    for bit in word:
        if n % 2 != int(bit):
            raise AssertionError("incorrect parity")
        n = (3 * n + 1) // 2 if bit == "1" else n // 2
    return n


def power_two_gt(exponent: int, bound: int) -> bool:
    """Compare 2**exponent > bound without constructing that power."""
    return bound < 0 or exponent >= bound.bit_length()


def source_conditions(h: int, s: int, beta: int, k: int, L: int) -> dict:
    """Exact positivity and m < 2**L-1, without allocating 2**L."""
    A, D, T = (1 << h) * 3**k, 3**s, (1 << h) + beta
    positive = power_two_gt(L, T // A)
    if D > A:
        smaller = power_two_gt(L, (D - T) // (D - A))
    elif A > D:
        upper = (T - D - 1) // (A - D)
        smaller = upper >= 1 and L < upper.bit_length()
    else:
        smaller = T > D
    return {"positive": positive, "smaller": smaller,
            "slope_numerator": A, "slope_denominator": D,
            "margin_coefficient": D - A, "margin_constant": T - D}


def classify(word: str, k: int = 1) -> dict:
    """Return the only possible residual index, then check it exactly.

    The depth theorem makes this a decision procedure for *all* r >= 1
    for this fixed word and anchor index.  It is not a decision procedure
    over an unbounded family of words or anchor indices.
    """
    if k < 1:
        raise ValueError("k must be positive")
    h, s, beta = affine_data(word)
    T, d = (1 << h) + beta, s - k
    result = {"word": word, "length": h, "odd_count": s,
              "beta": beta, "anchor_index": k, "odd_excess": d,
              "residual_hit": None}
    if d < 3:
        result["reason"] = "anchor depth excludes every r >= 1"
        return result
    if valuation3(T) != k:
        result["reason"] = "wrong ternary valuation of 2**h + beta"
        return result
    t = T // 3**k
    difference = t - (1 << (h + 1))
    result.update({"cancelled_offset": t, "limiting_difference": difference})
    if difference == 0:
        result["reason"] = "zero limiting difference cannot have valuation r+1"
        return result
    r = valuation3(difference) - 1
    result["valuation_candidate"] = r
    if not 1 <= r <= d - 2:
        result["reason"] = "valuation candidate violates anchor depth"
        return result
    L = 2 * 3**r + 1
    modulus = 3**d
    guard = pow(2, h + L, modulus) == t % modulus
    conditions = source_conditions(h, s, beta, k, L)
    result.update({"exponent": L, "full_congruence_passes": guard,
                   "exponent_period": 2 * 3**(d - 1),
                   "source_conditions": conditions})
    if guard and conditions["positive"] and conditions["smaller"]:
        result["residual_hit"] = r
        result["reason"] = "unique residual hit, proved over every r >= 1"
        # A concrete witness is useful when its construction is modest.
        if L <= 10000:
            numerator = (1 << (h + L)) * 3**k - T
            m = numerator // 3**s
            N, endpoint = (1 << L) - 1, 3**k * (1 << L) - 1
            assert numerator % 3**s == 0 and 0 < m < N
            assert replay(m, word) == endpoint
            result.update({"source": m, "original": N, "endpoint": endpoint})
    else:
        result["reason"] = "only valuation candidate fails the full guard or source comparison"
    return result


def bounded_search(r: int, k: int, depth: int, node_cap: int) -> dict:
    """Breadth-first backward search for some m < N at A_(L_r,k).

    Global state deduplication is safe because an earlier visit has at
    least as much remaining depth.  A branch is pruned only when even an
    all-odd inverse continuation cannot reach m < N within the depth cap.
    The lower envelope is m+1 >= (2/3)**j * (y+1).
    """
    if r < 1 or k < 1 or depth < 0 or node_cap < 1:
        raise ValueError("invalid search parameters")
    L = 2 * 3**r + 1
    N, endpoint = (1 << L) - 1, 3**k * (1 << L) - 1
    powers_two = [1 << j for j in range(depth + 1)]
    powers_three = [3**j for j in range(depth + 1)]
    frontier = {endpoint: 0}
    seen = {endpoint}
    layers = []
    visited = pruned = duplicate = 0
    result = {"residual_index": r, "anchor_index": k, "exponent": L,
              "depth_cap": depth, "node_cap": node_cap,
              "original": N, "endpoint": endpoint,
              "word_scope": "all finite parity words, not only complete-phase words",
              "witness": None}
    for current_depth in range(depth + 1):
        layers.append(len(frontier))
        next_frontier = {}
        for y, code in frontier.items():
            visited += 1
            if y < N:
                word = format(code, f"0{current_depth}b") if current_depth else ""
                witness = classify(word, k)
                assert witness["residual_hit"] == r
                assert replay(y, word) == endpoint
                result.update({"witness": witness, "status": "witness found",
                               "no_source_through_depth": current_depth - 1,
                               "shortest_witness_length": current_depth,
                               "completed_cap": False})
                result.update({"layers": layers, "visited": visited,
                               "pruned": pruned, "duplicates": duplicate})
                return result
            if visited >= node_cap:
                result.update({"status": "node cap reached",
                               "no_source_through_depth": current_depth - 1,
                               "completed_cap": False,
                               "layers": layers, "visited": visited,
                               "pruned": pruned, "duplicates": duplicate})
                return result
            if current_depth == depth:
                continue
            predecessors = [(2 * y, code)]
            if y % 3 == 2:
                predecessors.append(((2 * y - 1) // 3, (1 << current_depth) | code))
            remaining = depth - current_depth - 1
            for predecessor, predecessor_code in predecessors:
                if predecessor in seen:
                    duplicate += 1
                    continue
                if powers_two[remaining] * (predecessor + 1) > N * powers_three[remaining]:
                    pruned += 1
                    continue
                seen.add(predecessor)
                next_frontier[predecessor] = predecessor_code
        frontier = next_frontier
        if not frontier:
            result.update({"status": "depth cap exhausted",
                           "no_source_through_depth": depth,
                           "completed_cap": True,
                           "layers": layers, "visited": visited,
                           "pruned": pruned, "duplicates": duplicate})
            return result
    raise AssertionError("all non-witness depth-cap states must be pruned")


def controls(max_word_length: int = 12) -> dict:
    known = classify(KNOWN_WORD)
    assert known["residual_hit"] == 2
    assert known["valuation_candidate"] == 2
    assert (known["source"], known["original"], known["endpoint"]) == (
        459759, 524287, 1572863)
    search_control = bounded_search(r=2, k=1, depth=22, node_cap=2000000)
    assert search_control["witness"]["word"] == KNOWN_WORD
    assert search_control["shortest_witness_length"] == 22
    checked = 0
    for length in range(max_word_length + 1):
        for bits in range(1 << length):
            word = format(bits, f"0{length}b") if length else ""
            h, s, beta = affine_data(word)
            assert beta <= (1 << (h - s)) * (3**s - 2**s)
            for k in (1, 2, 3):
                predicted = classify(word, k)["residual_hit"]
                for r in (1, 2, 3):
                    L = 2 * 3**r + 1
                    N, endpoint = (1 << L) - 1, 3**k * (1 << L) - 1
                    numerator, denominator = (1 << h) * endpoint - beta, 3**s
                    m, remainder = divmod(numerator, denominator)
                    direct = remainder == 0 and 0 < m < N
                    assert direct == (predicted == r)
                    if direct:
                        assert replay(m, word) == endpoint
                        assert s >= k + r + 2
                    conditions = source_conditions(h, s, beta, k, L)
                    assert conditions["positive"] == (numerator > 0)
                    assert conditions["smaller"] == (numerator < denominator * N)
                    checked += 1
    return {"status": "passed", "uniform_claims_source": "PREFIXES.md",
            "known_positive_control": known,
            "bounded_search_positive_control": search_control,
            "exhaustive_word_length_range": [0, max_word_length],
            "anchor_indices": [1, 2, 3], "residual_indices": [1, 2, 3],
            "direct_inverse_comparisons": checked,
            "coverage_is_finite_control_not_proof": True}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    check_parser = sub.add_parser("check")
    check_parser.add_argument("--max-word-length", type=int, default=12)
    word_parser = sub.add_parser("classify")
    word_parser.add_argument("word")
    word_parser.add_argument("--k", type=int, default=1)
    search_parser = sub.add_parser("search")
    search_parser.add_argument("--r", type=int, default=3)
    search_parser.add_argument("--k", type=int, default=1)
    search_parser.add_argument("--depth", type=int, default=44)
    search_parser.add_argument("--node-cap", type=int, default=2000000)
    args = parser.parse_args()
    if args.command == "check":
        result = controls(args.max_word_length)
    elif args.command == "classify":
        result = classify(args.word, args.k)
    else:
        result = bounded_search(args.r, args.k, args.depth, args.node_cap)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
