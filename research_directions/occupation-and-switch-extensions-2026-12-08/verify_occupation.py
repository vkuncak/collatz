#!/usr/bin/env python3
"""Exact controls for the generic actual near-target occupation obstruction.

The sources constructed here are not the prescribed residual sources.  The
driver preserves the Mersenne target and verifies the stated finite actual
segments, not the original full-horizon research contract.  No large source
is factored: smoothness checks divide only by the explicitly fixed primes.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
CHECKS: Counter[str] = Counter()


def check(condition: bool, name: str) -> None:
    if not condition:
        raise AssertionError(name)
    CHECKS[name] += 1


def ceil_log2(value: int) -> int:
    if value < 1:
        raise ValueError("a positive integer is required")
    return (value - 1).bit_length()


def v2(value: int) -> int:
    if value < 1:
        raise ValueError("v2 requires a positive integer")
    return (value & -value).bit_length() - 1


def mechanical_word(h: int) -> dict:
    if h < 1:
        raise ValueError("the odd horizon must be positive")
    powers, cumulative, numerators = [1], [0], [0]
    word = []
    for _ in range(h):
        numerators.append(3 * numerators[-1] + (1 << cumulative[-1]))
        powers.append(3 * powers[-1])
        cumulative.append(powers[-1].bit_length() - 1)
        word.append(cumulative[-1] - cumulative[-2])
    total = cumulative[-1]
    modulus = 1 << (total + 1)
    residue = ((1 << total) - numerators[-1]) * pow(powers[-1], -1, modulus) % modulus
    check(all(a in (1, 2) for a in word), "mechanical_valuations_are_one_or_two")
    check(residue % 2 == 1, "terminal_odd_source_residue_is_odd")
    check((powers[-1]*residue + numerators[-1]) % modulus == (1 << total),
          "full_terminal_odd_source_filter")
    return {"word": word, "cumulative": cumulative, "powers": powers,
            "numerators": numerators, "total": total,
            "modulus": modulus, "residue": residue, "h": h}


def validate_dictionary(centers: tuple[tuple[int, int], ...], primes: tuple[int, ...]) -> None:
    if not centers or len(set(centers)) != len(centers):
        raise ValueError("the center dictionary must be nonempty with distinct entries")
    if not primes or 2 not in primes or len(set(primes)) != len(primes):
        raise ValueError("the fixed prime set must be nonempty and contain two")
    for u, d in centers:
        if d < 1 or u < d or u % 2 != 1 or d % 2 != 1 or gcd(u, d) != 1:
            raise ValueError("centers must be reduced positive odd rationals at least one")
    for prime in primes:
        if prime < 2 or any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
            raise ValueError("the stated prime set contains a nonprime")


def fixed_prime_remainder(value: int, primes: tuple[int, ...]) -> int:
    if value < 1:
        raise ValueError("a positive shifted integer is required")
    for prime in primes:
        while value % prime == 0:
            value //= prime
    return value


def dictionary_data(centers: tuple[tuple[int, int], ...], primes: tuple[int, ...]) -> dict:
    validate_dictionary(centers, primes)
    M, s, U = len(centers), len(primes), max(u for u, _ in centers)
    c = ceil_log2(6*U) + 1
    B = ceil_log2(M) + s + 1
    cutoff = max(c, 64*(s+1)**2, 8*B)
    return {"M": M, "s": s, "U": U, "c": c, "B": B, "L0": cutoff}


def candidate_data(L: int, h: int, centers: tuple[tuple[int, int], ...],
                   primes: tuple[int, ...]) -> dict:
    if L < 8:
        raise ValueError("L must be at least eight")
    word = mechanical_word(h)
    if word["total"] + 1 > L:
        raise ValueError("source modulus exceeds the declared interval length")
    dictionary = dictionary_data(centers, primes)
    Q = 1 << (L-word["total"]-1)
    forbidden = dictionary["M"] * (h+1) * (L+dictionary["c"])**dictionary["s"]
    first = (1 << L) + word["residue"]
    check((first-word["residue"]) % word["modulus"] == 0,
          "first_source_is_in_cylinder")
    check((1 << L) <= first and first+(Q-1)*word["modulus"] < (1 << (L+1)),
          "exact_source_interval_endpoints")
    check(first+Q*word["modulus"] >= (1 << (L+1)), "exact_source_candidate_count")
    return {"L": L, "word": word, "dictionary": dictionary,
            "Q": Q, "forbidden": forbidden, "first": first}


def actual_states(source: int, word: dict, target: int, *, audit: bool = True) -> list[int]:
    states = [source]
    if audit:
        check(source > target, "source_above_unchanged_target")
    for index, exponent in enumerate(word["word"], 1):
        value = 3*states[-1]+1
        if audit:
            check(v2(value) == exponent, "exact_actual_valuation")
        elif v2(value) != exponent:
            raise AssertionError("source did not realize the stated word")
        shortcut = value // 2
        if audit:
            check(shortcut > target, "all_intermediate_shortcut_guards")
        for _ in range(exponent-1):
            shortcut //= 2
            if audit:
                check(shortcut > target, "all_intermediate_shortcut_guards")
        states.append(shortcut)
        if audit:
            check(shortcut % 2 == 1 and target <= shortcut < 5*target,
                  "actual_odd_checkpoint_in_near_target_interval")
            S = word["cumulative"][index]
            power, offset = word["powers"][index], word["numerators"][index]
            check((shortcut << S) == power*source+offset, "exact_actual_affine_identity")
            check((1 << S) < power < (1 << (S+1)), "mechanical_coefficient_strict_range")
            check(3*offset < (2*index << S), "mechanical_offset_bound")
    return states


def all_uncovered(states: list[int], centers: tuple[tuple[int, int], ...],
                  primes: tuple[int, ...], *, audit: bool = False) -> bool:
    good = True
    for state in states:
        for u, d in centers:
            remainder = fixed_prime_remainder(d*state+u, primes)
            if audit:
                check(remainder > 1, "every_shift_has_prime_outside_fixed_set")
            good = good and remainder > 1
    return good


def integer_sequence_hash(sequence: list[int]) -> str:
    digest = sha256()
    for value in sequence:
        encoded = value.to_bytes(max(1, (value.bit_length()+7)//8), "big")
        digest.update(len(encoded).to_bytes(4, "big"))
        digest.update(encoded)
    return digest.hexdigest()


def small_exhaustive_controls() -> dict:
    centers, primes = ((1, 1), (5, 1), (7, 1)), (2, 3)
    cases = [(L, L//4) for L in range(8, 17)] + [(8, 1), (8, 3), (8, 4), (8, 5)]
    rows = []
    for L, h in cases:
        data = candidate_data(L, h, centers, primes)
        word, target = data["word"], (1 << L)-1
        actual_sources, covered = 0, 0
        shifted_values = {(i, center): set() for i in range(h+1) for center in centers}
        for source in range(1 << L, 1 << (L+1)):
            full_filter = (word["powers"][-1]*source+word["numerators"][-1]) % word["modulus"] == (1 << word["total"])
            in_cylinder = (source-word["residue"]) % word["modulus"] == 0
            check(full_filter == in_cylinder, "small_interval_source_filter_equivalence")
            if not in_cylinder:
                continue
            actual_sources += 1
            states = actual_states(source, word, target)
            check(len(states) == len(set(states)), "small_control_distinct_states")
            covered += not all_uncovered(states, centers, primes)
            for i, state in enumerate(states):
                for center in centers:
                    u, d = center
                    shifted = d*state+u
                    check(shifted < 6*data["dictionary"]["U"]*(1 << L),
                          "shift_height_bound")
                    shifted_values[i, center].add(shifted)
        check(actual_sources == data["Q"], "exhaustive_exact_cylinder_count")
        check(covered <= data["forbidden"], "exhaustive_covered_source_count_bound")
        check(all(len(values) == actual_sources for values in shifted_values.values()),
              "shift_maps_are_injective_on_sources")
        # Dropping the terminal oddness bit would accept this different cylinder.
        wrong = (word["residue"]+(1 << word["total"])) % word["modulus"]
        numerator = word["powers"][-1]*wrong+word["numerators"][-1]
        check(numerator % (1 << word["total"]) == 0 and
              (numerator >> word["total"]) % 2 == 0,
              "missing_terminal_bit_creates_even_endpoint")
        rows.append({"L": L, "h": h, "total": word["total"],
                     "candidate_count": actual_sources, "covered_sources": covered,
                     "entirely_uncovered_sources": actual_sources-covered,
                     "theorem_forbidden_upper_bound": data["forbidden"]})
    return {"centers_u_d": centers, "fixed_primes": primes, "cases": rows,
            "total_sources_examined_in_cylinders": sum(row["candidate_count"] for row in rows)}


def cutoff_controls() -> dict:
    rows = []
    dictionaries = (
        (((1, 1),), (2,)),
        (((1, 1), (5, 1), (7, 1)), (2, 3)),
        (((1, 1), (5, 1), (7, 1), (17, 9)), (2, 3, 5, 7, 11, 13, 17, 19)),
    )
    for centers, primes in dictionaries:
        constants = dictionary_data(centers, primes)
        for L in (constants["L0"], constants["L0"]+1, constants["L0"]+17):
            data = candidate_data(L, L//4, centers, primes)
            Q, forbidden, word = data["Q"], data["forbidden"], data["word"]
            check(Q*Q >= (1 << L), "cutoff_candidate_lower_bound")
            check(forbidden**4 <= (1 << L), "cutoff_forbidden_upper_bound")
            check(Q > forbidden, "cutoff_implies_strict_existence")
            check(3*(1 << (L-word["total"])) > 2*word["h"],
                  "counting_hypothesis_implies_distinctness")
            # The numerical comparison does not assert the prescribed full source.
            m = 17*L//8 - 16
            threshold = Fraction(180677, 9000000)*m - Fraction(66073559, 3000000)
            check(word["h"]-16 > threshold, "generic_visit_count_exceeds_contract_demand")
            check(word["h"] < 16+3*m//4, "constructed_horizon_precedes_original_cut")
            rows.append({"L": L, "h": word["h"], "dictionary_size": constants["M"],
                         "prime_count": constants["s"], "cutoff": constants["L0"],
                         "counting_condition_passed": True})
    check((1 << 8) > Fraction(2*8, 3)+5, "near_target_bound_induction_base")
    check((1 << 8) > Fraction(2, 3), "near_target_bound_induction_increment")
    check(Fraction(1, 4) - Fraction(17, 8)*Fraction(180677, 9000000) > 0 and
          Fraction(66073559, 3000000) - 17 > 0,
          "generic_occupation_slope_and_constant_comparison")
    return {"cutoff_cases": rows,
            "elementary_log_bound_used": "log2(L)<=sqrt(L) for L>=16, proved in note"}


def construct_example(L: int, centers: tuple[tuple[int, int], ...],
                      primes: tuple[int, ...], residual_r: int | None = None) -> dict:
    h = L//4
    data = candidate_data(L, h, centers, primes)
    check(data["Q"] > data["forbidden"], "example_satisfies_uniform_counting_hypothesis")
    if residual_r is not None:
        check(L == 2*3**residual_r+1, "same_residual_family_mersenne_target")
    word, target = data["word"], (1 << L)-1
    source = data["first"]
    attempts = 0
    # This cap bounds only the practical example search.  The existence theorem
    # above uses the full finite count and does not depend on this search cap.
    while attempts < min(data["Q"], 10000):
        attempts += 1
        states = actual_states(source, word, target, audit=False)
        if all_uncovered(states, centers, primes):
            break
        source += word["modulus"]
    else:
        raise AssertionError("finite example-search cap reached; uniform theorem unaffected")
    states = actual_states(source, word, target)
    check(len(states) == len(set(states)), "constructed_example_all_states_distinct")
    check(all(target <= value < 5*target for value in states),
          "constructed_example_all_odd_visits_near_target")
    all_uncovered(states, centers, primes, audit=True)
    check((1 << L) <= source < (1 << (L+1)), "constructed_example_source_interval")
    normalization_b = None
    if residual_r is not None:
        # Outside the certified progression, b need not be one.  Compute it
        # exactly for these finite demonstrations before identifying z_r.
        correction = 29 if residual_r % 2 else 13
        checkpoint_numerator = 3**(L+2)+correction
        check(checkpoint_numerator % 64 == 0, "finite_residual_checkpoint_integrality")
        H = checkpoint_numerator // 64
        normalization_b = v2(H)
        normalized_residual_source = H >> normalization_b
        check(source != normalized_residual_source,
              "constructed_source_differs_from_actual_normalized_residual_source")
    return {
        "L": L, "same_mersenne_exponent_residual_r": residual_r,
        "actual_residual_normalization_b": normalization_b,
        "target": "2^L-1", "h": h, "total_valuation": word["total"],
        "centers_u_d": centers, "fixed_primes": primes,
        "dictionary_cutoff": data["dictionary"]["L0"],
        "candidate_count_power_of_two": L-word["total"]-1,
        "covered_source_count_upper_bound": str(data["forbidden"]),
        "counting_hypothesis_passed": True,
        "attempts_to_find_example": attempts,
        "source_hex": hex(source), "last_odd_endpoint_hex": hex(states[-1]),
        "actual_odd_checkpoint_count": len(states),
        "actual_valuations_sha256": sha256(bytes(word["word"])).hexdigest(),
        "actual_states_sha256": integer_sequence_hash(states),
        "all_intermediate_shortcut_states_above_target": True,
        "all_odd_states_distinct": True,
        "all_odd_states_in_N_to_5N": True,
        "all_shifted_numerators_have_prime_outside_fixed_set": True,
        "prescribed_residual_source_used": False,
        "certified_sixteen_prefix_claimed": False,
        "original_full_cut_or_terminal_cell_claimed": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE/"occupation_receipt.json")
    args = parser.parse_args()
    CHECKS.clear()
    small = small_exhaustive_controls()
    cutoff = cutoff_controls()
    simple_centers, simple_primes = ((1, 1), (5, 1), (7, 1)), (2, 3)
    broad_centers = ((1, 1), (5, 1), (7, 1), (17, 9))
    broad_primes = (2, 3, 5, 7, 11, 13, 17, 19)
    examples = [
        construct_example(32, simple_centers, simple_primes),
        construct_example(64, simple_centers, simple_primes),
        construct_example(163, broad_centers, broad_primes, residual_r=4),
        construct_example(1459, broad_centers, broad_primes, residual_r=6),
        construct_example(13123, broad_centers, broad_primes, residual_r=8),
    ]
    receipt = {
        "status": "passed",
        "scope": "Exact finite controls of the written uniform generic-source "
                 "counterfamily; same Mersenne targets, different actual sources. "
                 "No prescribed residual full-horizon survivor, central-band "
                 "counterexample, uniform residual descent, or Lean replay.",
        "small_exhaustive_controls": small,
        "cutoff_controls": cutoff,
        "constructed_examples": examples,
        "checks": dict(sorted(CHECKS.items())),
        "total_checks": sum(CHECKS.values()),
        "source_sha256": {
            path.name: sha256(path.read_bytes()).hexdigest()
            for path in (Path(__file__).resolve(), HERE/"GENERIC_OCCUPATION_OBSTRUCTION.md")
        },
    }
    args.output.write_text(json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": receipt["status"], "total_checks": receipt["total_checks"],
                      "small_actual_sources": small["total_sources_examined_in_cylinders"],
                      "constructed_examples": len(examples),
                      "largest_L": max(example["L"] for example in examples),
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
