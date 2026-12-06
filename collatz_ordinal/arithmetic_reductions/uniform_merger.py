#!/usr/bin/env python3
"""Check a uniform six-phase merger at L = 19 modulo 2*3^13.

Prints a JSON receipt; it does not write files.  The default includes a
22-step prefix check at a 3,188,665-bit Mersenne input, but never prints
that integer and does not replay its long phase.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


PHASES = ((4, 1), (3, 2), (1, 1), (6, 1), (1, 2))
WORD = "".join("1" * a + "0" * b for a, b in PHASES)
POWER_TWO = 2**22
POWER_THREE = 3**14
PERIOD = 2 * 3**13
OFFSET = 26438939


def v2(n: int) -> int:
    if n <= 0:
        raise ValueError("v2 requires a positive integer")
    return (n & -n).bit_length() - 1


def affine_data(word: str) -> tuple[int, int, int]:
    odd = beta = 0
    for k, bit in enumerate(word):
        if bit == "1":
            odd += 1
            beta = 3 * beta + 2**k
        elif bit != "0":
            raise ValueError("not a parity word")
    return len(word), odd, beta


def apply_word(start: int, word: str) -> int:
    n = start
    for bit in word:
        assert n > 1
        assert n % 2 == int(bit)
        n = (3 * n + 1) // 2 if bit == "1" else n // 2
    return n


def source(exponent: int) -> int:
    if exponent < 19 or (exponent - 19) % PERIOD:
        raise ValueError("exponent is outside the proved positive class")
    numerator = POWER_TWO * (1 << exponent) - 10211081
    assert numerator % POWER_THREE == 0
    result = numerator // POWER_THREE
    assert result > 0 and result & 1
    return result


def binary_sha256(n: int) -> str:
    return hashlib.sha256(n.to_bytes((n.bit_length() + 7) // 8, "big")).hexdigest()


def fixed_prefix_check(exponent: int) -> dict:
    original = (1 << exponent) - 1
    smaller = source(exponent)
    checkpoint = 3 * (1 << exponent) - 1
    assert 0 < smaller < original
    assert POWER_THREE * (original - smaller) == 588665 * original + 6016777
    n = smaller
    phase_endpoints = []
    for odd, even in PHASES:
        assert v2(n + 1) == odd
        end_odd = apply_word(n, "1" * odd)
        assert v2(end_odd) == even
        n = apply_word(end_odd, "0" * even)
        assert n & 1
        phase_endpoints.append(n)
    assert n == checkpoint
    assert apply_word(smaller, WORD) == checkpoint
    assert v2(checkpoint + 1) == exponent
    result = {
        "exponent": exponent,
        "mersenne_bit_length": original.bit_length(),
        "source_bit_length": smaller.bit_length(),
        "fixed_prefix_steps_replayed": len(WORD),
        "fixed_prefix_complete_phases": len(PHASES),
        "source_binary_sha256": binary_sha256(smaller),
        "intermediate_binary_sha256": binary_sha256(checkpoint),
        "long_phase_odd_run_length_verified": exponent,
        "long_phase_even_run_length_from_formula": 2 + v2(exponent + 1),
    }
    if exponent == 19:
        result.update({"original": original, "smaller_source": smaller,
                       "intermediate": checkpoint, "fixed_phase_endpoints": phase_endpoints})
    return result


def check_base_common_checkpoint() -> dict:
    exponent = 19
    original = (1 << exponent) - 1
    smaller = source(exponent)
    d = 2 + v2(exponent + 1)
    forward_word = "1" * exponent + "0" + "1" + "0" * (d - 2)
    source_word = WORD + "1" * exponent + "0" * d
    checkpoint = (3 ** (exponent + 1) - 1) >> d
    assert checkpoint == 217924025
    assert v2(3 ** (exponent + 1) - 1) == d
    assert apply_word(original, forward_word) == checkpoint
    assert apply_word(smaller, source_word) == checkpoint
    assert len(forward_word) == exponent + d == 23
    assert len(source_word) == exponent + d + 22 == 45
    return {"common_checkpoint": checkpoint, "D": d,
            "original_steps": len(forward_word), "source_steps": len(source_word),
            "original_odd_count": forward_word.count("1"),
            "source_odd_count": source_word.count("1"),
            "original_word": forward_word, "source_word": source_word}


def old_catalogue_relation() -> dict:
    path = (Path(__file__).resolve().parents[1]
            / "counterexample_search/pattern_search/coalescence/coalescence_filters.json")
    raw = path.read_bytes()
    catalogue = json.loads(raw)
    mersenne = catalogue["families"]["1"]
    period = mersenne["minimal_period"]
    assert period == 1458 and PERIOD % period == 0
    assert 19 in mersenne["survivors_in_minimal_period"]
    return {"path": path.relative_to(Path(__file__).resolve().parents[1]).as_posix(),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "minimal_period": period, "retained_residue": 19,
            "new_period_is_multiple": True,
            "whole_new_class_in_old_surviving_residue": True}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-large-control", action="store_true",
                        help="omit the multi-million-bit fixed-prefix replay")
    args = parser.parse_args()
    k, s, beta = affine_data(WORD)
    assert (k, s, beta) == (22, 15, OFFSET)
    assert POWER_TWO + OFFSET == 3 * 10211081
    assert 10211081 % 3 != 0
    residue = (10211081 * pow(POWER_TWO, -1, POWER_THREE)) % POWER_THREE
    assert residue == 524288 == 2**19
    assert pow(2, PERIOD, POWER_THREE) == 1
    # The only prime factors of PERIOD are 2 and 3; these two inequalities
    # exclude every proper divisor as a possible multiplicative order.
    assert pow(2, PERIOD // 2, POWER_THREE) != 1
    assert pow(2, PERIOD // 3, POWER_THREE) != 1
    assert POWER_THREE - POWER_TWO == 588665 > 0
    assert 10211081 - POWER_TWO == 6016777 > 0
    for lift in (0, 1, 2, 3, 10, 100, 1000000):
        exponent = 19 + PERIOD * lift
        assert exponent & 1
        assert pow(2, exponent, POWER_THREE) == residue
    residual_hits = [r for r in range(1, 65) if (2 * 3**r + 1 - 19) % PERIOD == 0]
    assert residual_hits == [2]
    controls = [fixed_prefix_check(19)]
    if not args.skip_large_control:
        controls.append(fixed_prefix_check(19 + PERIOD))
    result = {
        "status": "passed",
        "scope": "Uniform theorem in UNIFORM_MERGER.md; exact symbolic identities and explicitly scoped finite controls here.",
        "fixed_word": WORD,
        "fixed_phases": [list(phase) for phase in PHASES],
        "affine_data": {"length": k, "odd_count": s, "beta": beta},
        "guard": {"exponent_residue": 19, "exponent_modulus": PERIOD,
                  "target_power_modulus": POWER_THREE, "power_residue": residue,
                  "positive_exponent_minimum": 19},
        "source_formula_in_N": {"numerator_coefficient": POWER_TWO,
                                "numerator_constant": -6016777,
                                "denominator": POWER_THREE},
        "positive_margin_numerator": {"coefficient_of_N": 588665, "constant": 6016777},
        "fixed_prefix_controls": controls,
        "base_common_checkpoint": check_base_common_checkpoint(),
        "old_catalogue": old_catalogue_relation(),
        "special_residual_family": {
            "finite_guard_check_r_range": [1, 64], "observed_r_in_class": residual_hits,
            "proved_all_r_intersection": [2],
            "proof": "For r!=2, v3(3^r-9)=min(r,2)<13."
        },
        "universal_collatz_coverage_claimed": False,
        "new_lean_proof_claimed": False,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
