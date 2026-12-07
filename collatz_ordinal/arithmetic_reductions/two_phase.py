#!/usr/bin/env python3
"""Exact bounded-source inversion through two complete odd/even phases.

Only integer arithmetic is used.  The intermediate odd checkpoint may be
larger than the original source bound.  A gap excludes this two-phase
language at the supplied endpoint, not other checkpoints or inverse words.

Run ``python3 two_phase.py --self-check`` for independent small forward
enumeration.  Import ``search_two_phase(N, Y)`` for targeted searches.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from functools import lru_cache
from hashlib import sha256
import argparse
import json


@dataclass(frozen=True)
class PhaseSource:
    source: int
    odd: int
    even: int


@dataclass(frozen=True)
class TwoPhaseWitness:
    source: int
    intermediate: int
    first_odd: int
    first_even: int
    second_odd: int
    second_even: int


def v2(value: int) -> int:
    if value <= 0:
        raise ValueError("valuation requires a positive integer")
    return (value & -value).bit_length() - 1


def v3(value: int) -> int:
    if value <= 0:
        raise ValueError("valuation requires a positive integer")
    result = 0
    while value % 3 == 0:
        value //= 3
        result += 1
    return result


@lru_cache(maxsize=256)
def _bound_data(bound: int) -> tuple[int, int]:
    """Odd-depth cap A and cap on 2**b * endpoint for sources < bound."""
    if bound <= 1:
        return 0, 0
    a_max = bound.bit_length() - 1
    power_cap = (bound * 3**a_max >> a_max) - 1
    return a_max, power_cap


def phase_limits(bound: int, endpoint: int) -> tuple[int, int]:
    """Proved caps on positive odd/even lengths of one inverse phase."""
    if endpoint <= 0:
        raise ValueError("endpoint must be positive")
    a_max, power_cap = _bound_data(bound)
    b_max = (power_cap // endpoint).bit_length() - 1
    return a_max, max(0, b_max)


def _least_required_depth(endpoint: int, bound: int, a_max: int) -> int:
    """Least a whose b=1 inverse could be below bound; all comparisons exact."""
    numerator = 2 * endpoint + 1
    lo, hi = 1, a_max
    while lo < hi:
        mid = (lo + hi) // 2
        if numerator << mid <= bound * 3**mid:
            hi = mid
        else:
            lo = mid + 1
    return lo


def _exponents_with_required_valuation(
    endpoint: int, depth: int, b_max: int, stats: Counter
):
    """Yield (b, known valuation or None) with 3**depth | 2**b*Y+1.

    Two generates the units modulo every power of three.  Exponent classes
    lift uniquely with periods 2*3**(depth-1).  Once only one bounded exponent
    remains, its exact valuation replaces all further lifting.
    """
    residue = 1 if endpoint % 3 == 1 else 0
    period, modulus, level = 2, 3, 1
    while True:
        first = residue if residue > 0 else period
        if first > b_max:
            stats["empty_exponent_classes"] += 1
            return
        if level >= depth:
            for exponent in range(first, b_max + 1, period):
                yield exponent, None
            return
        if first + period > b_max:
            stats["single_exponent_valuation_checks"] += 1
            valuation = v3((endpoint << first) + 1)
            if valuation >= depth:
                yield first, valuation
            else:
                stats["empty_exponent_classes"] += 1
            return
        new_modulus = modulus * 3
        target = endpoint % new_modulus
        lifts = [
            residue + digit * period
            for digit in range(3)
            if (pow(2, residue + digit * period, new_modulus) * target + 1)
            % new_modulus == 0
        ]
        if len(lifts) != 1:
            raise AssertionError("unique exponent lift failed")
        residue = lifts[0]
        period *= 3
        modulus = new_modulus
        level += 1
        stats["congruence_lift_levels"] += 1


def _phase_sources(
    endpoint: int, bound: int, *, all_depths: bool, stats: Counter
):
    """All bounded phase sources, or just the least source for each even run."""
    stats["bounded_phase_calls"] += 1
    if bound <= 1 or endpoint % 3 == 0:
        stats["immediate_phase_exclusions"] += 1
        return
    a_max, b_max = phase_limits(bound, endpoint)
    if a_max < 1 or b_max < 1:
        stats["immediate_phase_exclusions"] += 1
        return
    a_min = _least_required_depth(endpoint, bound, a_max)
    for even, known_valuation in _exponents_with_required_valuation(
        endpoint, a_min, b_max, stats
    ):
        stats["even_exponents_tested"] += 1
        numerator = (endpoint << even) + 1
        valuation = v3(numerator) if known_valuation is None else known_valuation
        odd = min(valuation, a_max)
        if odd < a_min:
            continue
        source = (numerator // 3**odd << odd) - 1
        if not 0 < source < bound:
            continue
        yield PhaseSource(source, odd, even)
        if all_depths:
            # Decreasing the odd length increases source+1 by 3/2.
            while odd > 1:
                source = 3 * (source + 1) // 2 - 1
                odd -= 1
                if source >= bound:
                    break
                yield PhaseSource(source, odd, even)


def first_checkpoint_bound(N: int) -> int:
    """Inclusive upper bound for the first full-phase endpoint of any m<N."""
    if N <= 1:
        raise ValueError("the original target must exceed one")
    a_max = N.bit_length() - 1
    return (N * 3**a_max - (1 << a_max)) >> (a_max + 1)


def replay_phase(source: int, odd: int, even: int) -> int:
    """Check both maximal-run guards and evaluate the exact phase."""
    if source <= 0 or not source & 1 or odd < 1 or even < 1:
        raise ValueError("invalid full-phase data")
    if v2(source + 1) != odd:
        raise ValueError("odd run is not maximal")
    peak = 3**odd * ((source + 1) >> odd) - 1
    if v2(peak) != even:
        raise ValueError("even run is not maximal")
    return peak >> even


def verify_witness(N: int, Y: int, witness: TwoPhaseWitness) -> bool:
    """Verify strict original-target comparison and both full phases."""
    if not 0 < witness.source < N:
        return False
    try:
        intermediate = replay_phase(
            witness.source, witness.first_odd, witness.first_even
        )
        endpoint = replay_phase(
            intermediate, witness.second_odd, witness.second_even
        )
    except ValueError:
        return False
    return intermediate == witness.intermediate and endpoint == Y


def search_two_phase(N: int, Y: int, *, first: bool = False) -> dict:
    """Find a source m<N reaching odd Y>1 through exactly two full phases.

    By default the minimum source is proved.  With first=True a found
    witness ends the search immediately; an empty result is still a complete
    exclusion in the specified two-phase language.  No claim is made here
    that Y is a forward checkpoint of N: callers must establish that path.
    """
    if N <= 1 or Y <= 1 or not Y & 1:
        raise ValueError("require N>1 and odd Y>1")
    stats = Counter()
    intermediate_max = first_checkpoint_bound(N)
    outer_bound = intermediate_max + 1
    second_odd_max, second_even_max = phase_limits(outer_bound, Y)
    best = None
    completed = True
    for second in _phase_sources(Y, outer_bound, all_depths=True, stats=stats):
        stats["intermediate_candidates"] += 1
        # A smaller incumbent safely tightens the strict source bound.
        source_bound = N if best is None else best.source
        for initial in _phase_sources(
            second.source, source_bound, all_depths=False, stats=stats
        ):
            stats["source_candidates"] += 1
            witness = TwoPhaseWitness(
                initial.source, second.source,
                initial.odd, initial.even, second.odd, second.even,
            )
            if not verify_witness(N, Y, witness):
                raise AssertionError("inverse candidate failed exact guard replay")
            if best is None or witness.source < best.source:
                best = witness
            if first:
                completed = False
                break
        if first and best is not None:
            break
    return {
        "status": "found" if best is not None else "gap",
        "witness": best,
        "search_complete": completed,
        "minimum_proved": completed,
        "cutoffs": {
            "first_odd_max": N.bit_length() - 1,
            "intermediate_max": intermediate_max,
            "second_odd_max": second_odd_max,
            "second_even_max": second_even_max,
        },
        "stats": dict(sorted(stats.items())),
        "scope": "exactly two complete odd/even phases; source below N; endpoint Y supplied separately",
    }


def _forward_phase_by_steps(source: int) -> tuple[int, int, int]:
    """Independent small-case evaluator: actual shortcut steps only."""
    value, odd, even = source, 0, 0
    while value & 1:
        value = (3 * value + 1) // 2
        odd += 1
    while not value & 1:
        value //= 2
        even += 1
    return value, odd, even


def self_check(limit: int = 128) -> dict:
    """Compare all tested decisions to exhaustive smaller-source enumeration."""
    forward = defaultdict(list)
    for source in range(1, limit, 2):
        intermediate, a, b = _forward_phase_by_steps(source)
        endpoint, c, d = _forward_phase_by_steps(intermediate)
        if endpoint > 1:
            forward[endpoint].append(TwoPhaseWitness(source, intermediate, a, b, c, d))
    endpoints = sorted(set(range(3, 2 * limit + 1, 2)) | set(forward))
    decisions = []
    for N in range(2, limit + 1):
        for Y in endpoints:
            choices = [w for w in forward[Y] if w.source < N]
            expected = min(choices, key=lambda w: w.source) if choices else None
            result = search_two_phase(N, Y)
            actual = result["witness"]
            if actual != expected or not result["minimum_proved"]:
                raise AssertionError((N, Y, actual, expected))
            decisions.append([N, Y, asdict(actual) if actual else None])
    # A full first phase can leave the original bound and return at phase two.
    control = search_two_phase(32, 91)["witness"]
    if control != TwoPhaseWitness(31, 121, 5, 1, 1, 1):
        raise AssertionError(control)
    # Keeping only the greatest final odd depth would retain 27 and discard
    # 41 here.  The retained 27 has no odd predecessor, while 109 -> 41 -> 31.
    depth_control = search_two_phase(110, 31)["witness"]
    if depth_control != TwoPhaseWitness(109, 41, 1, 2, 1, 1):
        raise AssertionError(depth_control)
    # Classify every smaller full-phase predecessor of the first Mersenne
    # checkpoint, including every odd depth rather than just the largest one.
    mersenne_cases = []
    for L in range(3, 40, 2):
        Y = (3**L - 1) // 2
        actual = sorted(
            (w.source, w.odd, w.even)
            for w in _phase_sources(Y, Y, all_depths=True, stats=Counter())
        )
        expected = sorted(((1 << c) * 3**(L-c) - 1, c, 1) for c in range(2, L+1))
        if actual != expected:
            raise AssertionError((L, actual, expected))
        mersenne_cases.append(L)
    return {
        "status": "passed",
        "source_limit_exclusive": limit,
        "original_targets_tested": limit - 1,
        "endpoints_tested_per_target": len(endpoints),
        "complete_decisions_compared": len(decisions),
        "decision_sha256": sha256(json.dumps(decisions, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
        "intermediate_above_original_target_control": asdict(control),
        "nonmaximal_final_odd_depth_control": asdict(depth_control),
        "first_mersenne_checkpoint_classification_exponents": mersenne_cases,
        "scope": "independent finite forward enumeration plus exact family controls; no universal coverage assertion",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-check", action="store_true")
    parser.add_argument("--limit", type=int, default=128)
    parser.add_argument("--target", type=lambda x: int(x, 0))
    parser.add_argument("--endpoint", type=lambda x: int(x, 0))
    parser.add_argument("--first", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        result = self_check(args.limit)
    elif args.target is not None and args.endpoint is not None:
        result = search_two_phase(args.target, args.endpoint, first=args.first)
        if result["witness"] is not None:
            result["witness"] = asdict(result["witness"])
    else:
        parser.error("supply --self-check or both --target and --endpoint")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
