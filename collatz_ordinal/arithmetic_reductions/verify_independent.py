#!/usr/bin/env python3
"""Independent checks for arithmetic reductions; emit a JSON receipt only.

The production two-phase search is checked against elementary forward
enumeration. No production replay, valuation, or bound helper is called.
The finite ancestry scans exhaust all smaller integer sources for two
specified targets; they make no universal coverage assertion.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import polynomial_certificates as polynomial
import two_phase
import uniform_merger


HERE = Path(__file__).resolve().parent
STEP_CAP = 10000


def step(n: int) -> int:
    if n <= 0:
        raise ValueError("positive integer state required")
    return (3 * n + 1) // 2 if n % 2 else n // 2


def integer_fingerprint(n: int) -> dict:
    if n < 0:
        raise ValueError("nonnegative integer required")
    raw = n.to_bytes(max(1, (n.bit_length() + 7) // 8), "big")
    return {"bit_length": n.bit_length(),
            "binary_sha256": hashlib.sha256(raw).hexdigest()}


def canonical_hash(value) -> str:
    raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def elementary_phase(start: int) -> tuple[int, int, int]:
    assert start > 0 and start % 2
    n, odd, even = start, 0, 0
    while n % 2:
        n = step(n)
        odd += 1
        assert odd <= STEP_CAP
    while not n % 2:
        n = step(n)
        even += 1
        assert odd + even <= STEP_CAP
    return n, odd, even


def elementary_word(start: int, word: str) -> int:
    n = start
    for bit in word:
        assert bit in "01" and n % 2 == int(bit)
        n = step(n)
    return n


def independent_two_phase_checks(limit: int = 128) -> dict:
    forward = defaultdict(list)
    for source in range(1, limit, 2):
        middle, a, b = elementary_phase(source)
        endpoint, c, d = elementary_phase(middle)
        if endpoint > 1:
            forward[endpoint].append((source, middle, a, b, c, d))
    endpoints = sorted(set(range(3, 2 * limit + 1, 2)) | set(forward))
    digest = hashlib.sha256()
    decisions = found = 0
    for original in range(2, limit + 1):
        for endpoint in endpoints:
            expected = next((row for row in forward[endpoint]
                             if row[0] < original), None)
            result = two_phase.search_two_phase(original, endpoint)
            witness = result["witness"]
            actual = None if witness is None else (
                witness.source, witness.intermediate,
                witness.first_odd, witness.first_even,
                witness.second_odd, witness.second_even,
            )
            assert result["search_complete"] and result["minimum_proved"]
            assert actual == expected, (original, endpoint, actual, expected)
            assert result["status"] == ("found" if actual else "gap")
            if actual:
                source, middle, a, b, c, d = actual
                assert elementary_word(source, "1" * a + "0" * b) == middle
                assert elementary_word(middle, "1" * c + "0" * d) == endpoint
                found += 1
            digest.update(json.dumps([original, endpoint, actual],
                                     separators=(",", ":")).encode() + b"\n")
            decisions += 1
    controls = []
    for original, endpoint, expected in (
        (32, 91, (31, 121, 5, 1, 1, 1)),
        (110, 31, (109, 41, 1, 2, 1, 1)),
    ):
        witness = two_phase.search_two_phase(original, endpoint)["witness"]
        actual = (witness.source, witness.intermediate, witness.first_odd,
                  witness.first_even, witness.second_odd, witness.second_even)
        assert actual == expected
        controls.append({"original": original, "endpoint": endpoint,
                         "source_middle_a_b_c_d": list(actual)})
    return {"source_limit_exclusive": limit,
            "original_target_range": [2, limit],
            "endpoints_per_target": len(endpoints),
            "complete_decisions": decisions, "found_decisions": found,
            "decision_sha256": digest.hexdigest(), "controls": controls}


def inverse_fraction(y: Fraction, odd: int, even: int) -> Fraction:
    # Repeated inverse branches, rather than the production closed formula.
    for _ in range(even):
        y *= 2
    for _ in range(odd):
        y = (2 * y - 1) / 3
    return y


def polynomial_identity_checks() -> dict:
    tuples = ((1, 1, 1, 1), (2, 3, 1, 2), (4, 1, 3, 2),
              (3, 5, 4, 6), (7, 2, 5, 1))
    comparisons = prefix_comparisons = integral = 0
    for original in (7, 15, 31, 127, 524287):
        for endpoint in (3, 5, 7, 91, 217924025):
            for a, b, c, d in tuples:
                middle = inverse_fraction(Fraction(endpoint), c, d)
                source = inverse_fraction(middle, a, b)
                expected = 3 ** (a + c) * (original - source)
                assert expected.denominator == 1
                assert polynomial.source_margin(original, endpoint, a, b, c, d) == expected
                if source.denominator == 1:
                    assert middle.denominator == 1
                    assert elementary_phase(int(source)) == (int(middle), a, b)
                    assert elementary_phase(int(middle)) == (endpoint, c, d)
                    integral += 1
                comparisons += 1
    for L in (2, 3, 5, 9, 19):
        original = 2**L - 1
        for p in sorted({0, 1, L // 2, L - 1, L}):
            endpoint = Fraction(3, 2) ** p * (original + 1) - 1
            assert endpoint.denominator == 1
            for a, b, c, d in tuples:
                source = inverse_fraction(inverse_fraction(endpoint, c, d), a, b)
                margin = 3 ** (a + c) * (original - source)
                coefficient = 2**p * 3 ** (a + c) - 2 ** (a + b + c + d) * 3**p
                constant = 2 ** (p + a) * (
                    2 ** (b + c) * (2**d - 1) + 3**c * (2**b - 1))
                assert coefficient != 0 and constant > 0
                assert 2**p * margin == coefficient * (original + 1) + constant
                prefix_comparisons += 1
    return {"phase_parameter_tuples": [list(row) for row in tuples],
            "fraction_expansion_comparisons": comparisons,
            "integral_cases_replayed_by_elementary_steps": integral,
            "initial_prefix_identity_comparisons": prefix_comparisons}


def finite_first_hit_dependencies() -> dict:
    records = []
    minimum = None
    minimum_starts = []
    maximum_odds = maximum_steps = 0
    for start in range(1, 1314):
        n, bits, seen = start, [], set()
        affine_scale, affine_offset = Fraction(1), Fraction(0)
        while n != 1:
            assert n not in seen, ("unexpected nonterminal cycle", start, n)
            seen.add(n)
            assert len(bits) < STEP_CAP
            bit = n % 2
            bits.append(str(bit))
            if bit:
                affine_scale *= Fraction(3, 2)
                affine_offset = (3 * affine_offset + 1) / 2
            else:
                affine_scale /= 2
                affine_offset /= 2
            n = step(n)
        word = "".join(bits)
        odd, length = word.count("1"), len(word)
        assert affine_scale * start + affine_offset == 1
        measure = Fraction(2) ** (length - 2 * odd)
        if minimum is None or measure < minimum:
            minimum, minimum_starts = measure, [start]
        elif measure == minimum:
            minimum_starts.append(start)
        maximum_odds = max(maximum_odds, odd)
        maximum_steps = max(maximum_steps, length)
        records.append({"start": start, "shortcut_length": length,
                        "odd_count": odd, "word": word})
    assert minimum == Fraction(1, 2**17)
    assert maximum_odds == 66 and minimum_starts == [871, 1161]
    c, S = Fraction(3, 2) ** 16, 66
    assert (2 * c.numerator - 1) // c.denominator == 1313
    gap = minimum * 4**S - c * 3**S - max(c - 2, Fraction(0)) / 2
    assert gap > 0
    return {"integer_starts": [1, 1313], "step_cap": STEP_CAP,
            "largest_first_hit_length": maximum_steps,
            "maximum_odd_count": maximum_odds,
            "minimum_mu": [minimum.numerator, minimum.denominator],
            "minimum_attainers": minimum_starts,
            "canonical_path_records_sha256": canonical_hash(records),
            "R": 16, "first_usable_S": S,
            "strict_inequality_gap": [gap.numerator, gap.denominator]}


def uniform_family_checks() -> dict:
    word = "1111011100101111110100"
    assert uniform_merger.WORD == word
    scale, offset = Fraction(1), Fraction(0)
    for bit in word:
        if bit == "1":
            scale, offset = 3 * scale / 2, (3 * offset + 1) / 2
        else:
            scale, offset = scale / 2, offset / 2
    assert scale == Fraction(3**15, 2**22)
    assert offset == Fraction(26438939, 2**22)
    # Invert at A=3N+2 and derive, rather than assume, the affine source.
    source_coefficient, source_constant = 3 / scale, (2 - offset) / scale
    assert source_coefficient == Fraction(4194304, 4782969)
    assert source_constant == Fraction(-6016777, 4782969)
    assert 1 - source_coefficient > 0 and -source_constant > 0
    modulus, period = 3**14, 2 * 3**13
    required_residue = (10211081 * pow(2**22, -1, modulus)) % modulus
    assert required_residue == 2**19
    assert pow(2, period, modulus) == 1
    assert pow(2, period // 2, modulus) != 1
    assert pow(2, period // 3, modulus) != 1
    for lift in (0, 1, 2, 17, 101, 1000000):
        assert pow(2, 19 + period * lift, modulus) == required_residue
    L, original = 19, 2**19 - 1
    source = source_coefficient * original + source_constant
    assert source.denominator == 1
    source = int(source)
    assert source == 459759 == uniform_merger.source(L)
    assert elementary_word(source, word) == 3 * 2**L - 1
    target_word = "1" * 19 + "0100"
    source_word = word + "1" * 19 + "0000"
    common = elementary_word(original, target_word)
    assert common == elementary_word(source, source_word) == 217924025
    assert len(target_word) == 23 and len(source_word) == 45
    assert original - source == 64528
    catalogue_path = (HERE.parent / "counterexample_search/pattern_search/coalescence/coalescence_filters.json")
    catalogue_raw = catalogue_path.read_bytes()
    old = json.loads(catalogue_raw)["families"]["1"]
    assert old["minimal_period"] == 1458 and period % 1458 == 0
    assert 19 in old["survivors_in_minimal_period"]
    residual_hits = [r for r in range(1, 65)
                     if (2 * 3**r + 1 - 19) % period == 0]
    assert residual_hits == [2]
    return {"fixed_word": word, "length": len(word), "odd_count": word.count("1"),
            "affine_scale": [scale.numerator, scale.denominator],
            "affine_offset": [offset.numerator, offset.denominator],
            "guard": {"residue": 19, "modulus": period},
            "positive_margin": {"coefficient": 588665, "constant": 6016777,
                                "denominator": modulus},
            "base_original": original, "base_source": source,
            "common_checkpoint": common, "target_word": target_word,
            "source_word": source_word,
            "old_catalogue_sha256": hashlib.sha256(catalogue_raw).hexdigest(),
            "old_retained_residue": 19, "old_minimal_period": 1458,
            "special_residual_r_range_checked": [1, 64],
            "special_residual_hits_in_checked_range": residual_hits,
            "scope": "Exact identities/order and L=19 paths; the all-exponent assertion has the proof in UNIFORM_MERGER.md."}


def finite_ancestry_experiment(original: int) -> dict:
    target_states, target_bits, n, seen = [], [], original, set()
    while n >= original:
        assert n not in seen and len(target_states) < STEP_CAP
        seen.add(n)
        target_states.append(n)
        target_bits.append(str(n % 2))
        n = step(n)
    descent_endpoint = n
    target_index = {value: index for index, value in enumerate(target_states)}
    assert 1 not in target_index and 2 not in target_index
    # A cache entry is (first target-set hit, distance to that hit or to 1).
    # Target-set states themselves are not inserted, so each new step adds
    # exactly one cache entry beyond the initial terminal state.
    cache = {1: (None, 0)}
    new_steps = maximum_new_chain = maximum_source_distance = 0
    hits = []
    digest = hashlib.sha256()
    for source in range(1, original):
        n, trail, local_seen = source, [], set()
        while n not in cache and n not in target_index:
            assert n not in local_seen, ("unexpected nonterminal cycle", source, n)
            assert len(trail) < STEP_CAP, ("uncached step cap", source)
            local_seen.add(n)
            trail.append(n)
            n = step(n)
            new_steps += 1
        label, distance = (n, 0) if n in target_index else cache[n]
        maximum_new_chain = max(maximum_new_chain, len(trail))
        for value in reversed(trail):
            distance += 1
            assert distance <= STEP_CAP, ("total distance cap", source)
            assert value not in cache
            cache[value] = (label, distance)
        label, distance = cache[source]
        maximum_source_distance = max(maximum_source_distance, distance)
        digest.update(f"{source}:{label or 0}:{distance}\n".encode())
        if label is not None:
            n, word = source, []
            while n != label:
                assert n not in target_index and len(word) < STEP_CAP
                word.append(str(n % 2))
                n = step(n)
            assert len(word) == distance
            extra = []
            while not n % 2:
                extra.append("0")
                n = step(n)
            target_word = "".join(target_bits[:target_index[label]])
            hits.append({"source": source, "first_common_checkpoint": label,
                         "target_steps": target_index[label], "source_steps": distance,
                         "target_word": target_word, "source_word": "".join(word),
                         "next_odd_checkpoint": n, "extra_even_steps": len(extra),
                         "target_word_to_next_odd": target_word + "".join(extra),
                         "source_word_to_next_odd": "".join(word + extra)})
    assert len(cache) == new_steps + 1
    if original == 127:
        assert len(target_states) == 15 and len(cache) == 207 and new_steps == 206
        assert hits == []
    elif original == 524287:
        assert len(target_states) == 56 and len(cache) == 833079 and new_steps == 833078
        assert len(hits) == 1
        witness = hits[0]
        assert (witness["source"], witness["first_common_checkpoint"],
                witness["target_steps"], witness["source_steps"],
                witness["next_odd_checkpoint"]) == (459759, 871696100, 21, 43, 217924025)
    return {"original": original, "source_range_inclusive": [1, original - 1],
            "target_states_before_first_descent": len(target_states),
            "first_descent_steps": len(target_bits), "first_descent_endpoint": descent_endpoint,
            "target_word_to_first_descent": "".join(target_bits),
            "cached_states": len(cache), "elementary_new_steps": new_steps,
            "step_cap": STEP_CAP, "maximum_uncached_chain": maximum_new_chain,
            "maximum_source_stop_distance": maximum_source_distance,
            "source_classification_sha256": digest.hexdigest(), "smaller_sources": hits,
            "scope": "All smaller integer starts and all actual paths to the listed pre-first-descent target states; finite range only."}


def complete_large_two_phase_searches() -> dict:
    records = []
    for r in range(1, 9):
        L = 2 * 3**r + 1
        original = 2**L - 1
        for kind, endpoint in (("original", original),
                               ("first_full_phase_checkpoint", (3**L - 1) // 2)):
            result = two_phase.search_two_phase(original, endpoint)
            assert result["status"] == "gap" and result["witness"] is None
            assert result["search_complete"] and result["minimum_proved"]
            cutoffs = dict(result["cutoffs"])
            cutoffs["intermediate_max"] = integer_fingerprint(cutoffs["intermediate_max"])
            records.append({"r": r, "L": L, "endpoint_kind": kind,
                            "original": integer_fingerprint(original),
                            "endpoint": integer_fingerprint(endpoint),
                            "outcome": "gap", "search_complete": True,
                            "cutoffs": cutoffs, "stats": result["stats"]})
    return {"cases": records, "cases_sha256": canonical_hash(records),
            "scope": "Complete exactly-two-full-phase exclusion at sixteen specified endpoints; no all-inverse-word or universal-family assertion."}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large-searches", action="store_true",
                        help="include sixteen complete production two-phase searches for residual r=1..8")
    args = parser.parse_args()
    result = {
        "status": "passed",
        "two_phase_forward_comparison": independent_two_phase_checks(),
        "polynomial_fraction_checks": polynomial_identity_checks(),
        "finite_first_hit_dependencies": finite_first_hit_dependencies(),
        "uniform_family": uniform_family_checks(),
        "complete_finite_ancestry_experiments": [finite_ancestry_experiment(n)
                                                for n in (127, 524287)],
        "universal_coverage_claimed": False,
        "new_lean_proof_claimed": False,
    }
    if args.large_searches:
        result["large_two_phase_searches"] = complete_large_two_phase_searches()
    result["reviewed_source_sha256"] = {
        name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        for name in ("two_phase.py", "TWO_PHASE.md", "polynomial_certificates.py",
                     "POLYNOMIAL.md", "uniform_merger.py", "UNIFORM_MERGER.md",
                     "RATIONAL_FAMILIES.md", "rational_families.py")
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
