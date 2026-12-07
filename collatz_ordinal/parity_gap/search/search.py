#!/usr/bin/env python3
"""Exact bounded-prefix audits for canonical residual Collatz tails.

The modular scan constructs no residual integer N_r, L_r, or H_r.  Its
ordinary indices are consecutive, not a randomly sampled residue class.
All decisions and maxima use integers.  The default finite audit can be
extended to every ordinary r only for q <= its explicitly recorded cap.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
OLD = HERE.parents[1] / "actual_parity" / "computation"


def v2(value: int) -> int:
    if value <= 0:
        raise ValueError("a positive integer is required")
    return (value & -value).bit_length() - 1


def checkpoint_mod(r: int, precision: int) -> int:
    """Independent nested-power route for selected controls."""
    modulus = 1 << (precision + 6)
    exponent_modulus = 1 << (precision + 3)
    a, c = (3, 29) if r & 1 else (1, 13)
    exponent = (a * pow(9, r // 2, exponent_modulus) + 1) % exponent_modulus
    numerator = (3 * pow(9, exponent, modulus) + c) % modulus
    assert numerator % 64 == 0
    return numerator >> 6


def elementary_word(value: int, length: int) -> str:
    bits = []
    for _ in range(length):
        bit = value & 1
        bits.append(str(bit))
        value = (3 * value + 1) // 2 if bit else value // 2
    return "".join(bits)


def modular_runs(value: int, precision: int):
    """Actual parity runs through precision, retaining only needed bits."""
    left = precision
    while left:
        if value == 0:
            yield 0, left
            return
        if value & 1:
            count = min(v2(value + 1), left)
            yield 1, count
            value = (pow(3, count) * (value + 1) >> count) - 1
        else:
            count = min(v2(value), left)
            yield 0, count
            value >>= count
        left -= count
        value &= (1 << left) - 1


def new_maximum(r: int, q: int, odd: int) -> dict:
    excess = max(2 * odd - q, 0)
    return {"r": r, "q": q, "odd": odd, "positive_excess": excess,
            "ratio_numerator": excess * excess, "ratio_denominator": r * q}


def larger(left: dict, right: dict) -> bool:
    return (left["ratio_numerator"] * right["ratio_denominator"] >
            right["ratio_numerator"] * left["ratio_denominator"])


def scan(q_cap: int, upper_r: int | None = None) -> dict:
    if q_cap < 1:
        raise ValueError("positive q cap required")
    if upper_r is None:
        upper_r = (q_cap - 1) // 2
    if upper_r < 1:
        raise ValueError("positive ordinary-index cap required")
    modulus = 1 << (q_cap + 6)
    mask = modulus - 1
    x = pow(9, 3, modulus)
    byte_width = (q_cap + 7) // 8
    checkpoint_digest = hashlib.sha256()
    word_digest = hashlib.sha256()
    best = new_maximum(1, 1, 0)
    failures = []
    controls = 0
    runs_count = 0
    blocks = []
    block_best = new_maximum(1, 1, 0)
    block_start = 1
    block_width = max(1, upper_r // 16)
    control_indices = set(range(1, min(upper_r, 32) + 1))
    for power in range(upper_r.bit_length() + 1):
        for offset in (-1, 0, 1):
            index = (1 << power) + offset
            if 1 <= index <= upper_r:
                control_indices.add(index)
    control_indices.add(upper_r)
    for r in range(1, upper_r + 1):
        numerator = (27 * x + (29 if r & 1 else 13)) & mask
        assert numerator % 64 == 0
        start = numerator >> 6
        checkpoint_digest.update(start.to_bytes(byte_width, "little"))
        if r in control_indices:
            assert start == checkpoint_mod(r, q_cap)
            controls += 1
        q = odd = code = 0
        first_failure = None
        for bit, count in modular_runs(start, q_cap):
            runs_count += 1
            before_q, before_odd = q, odd
            if bit:
                code |= ((1 << count) - 1) << q
                odd += count
            q += count
            if bit:
                candidate = new_maximum(r, q, odd)
                if larger(candidate, best):
                    best = candidate
                if larger(candidate, block_best):
                    block_best = candidate
                if candidate["ratio_numerator"] > 2 * candidate["ratio_denominator"]:
                    if first_failure is None:
                        lo, hi = 1, count
                        while lo < hi:
                            mid = (lo + hi) // 2
                            qq, aa = before_q + mid, before_odd + mid
                            ee = max(2 * aa - qq, 0)
                            if ee * ee > 2 * r * qq:
                                hi = mid
                            else:
                                lo = mid + 1
                        first_failure = new_maximum(r, before_q + lo, before_odd + lo)
        assert q == q_cap
        word_digest.update(code.to_bytes(byte_width, "little"))
        if r in control_indices:
            width = min(q_cap, 512)
            independent = elementary_word(start, width)
            assert independent == "".join(str((code >> k) & 1) for k in range(width))
            controls += 1
        if first_failure is not None:
            failures.append(first_failure)
        if r % block_width == 0 or r == upper_r:
            blocks.append({"first_r": block_start, "last_r": r, "maximum": block_best})
            block_start = r + 1
            block_best = new_maximum(1, 1, 0)
        x = x * x * x & mask
    witness_length = best["q"]
    witness_word = elementary_word(checkpoint_mod(best["r"], witness_length), witness_length)
    assert witness_word.count("1") == best["odd"]
    best["word_sha256"] = hashlib.sha256(witness_word.encode()).hexdigest()
    if witness_length <= 256:
        best["word"] = witness_word
    return {
        "q_cap": q_cap, "ordinary_indices_first": 1, "ordinary_indices_last": upper_r,
        "covers_all_ordinary_r_for_this_q_cap": 2 * (upper_r + 1) >= q_cap,
        "trivial_remaining_range_starts_at_r": upper_r + 1,
        "parity_bits_audited": q_cap * upper_r, "maximal_runs_processed": runs_count,
        "independent_controls": controls,
        "checkpoint_residues_sha256": checkpoint_digest.hexdigest(),
        "parity_words_lsb_first_sha256": word_digest.hexdigest(),
        "maximum_E_positive_squared_over_rq": best,
        "failed_indices_for_E_positive_squared_le_2rq": failures,
        "blocks": blocks,
    }


def decode_varints(raw: bytes):
    value = shift = 0
    for byte in raw:
        value |= (byte & 127) << shift
        if byte < 128:
            yield value
            value = shift = 0
        else:
            shift += 7
    assert shift == 0


def stored_prefixes() -> dict:
    receipt = json.loads((OLD / "receipt.json").read_text())
    cases = []
    for old in receipt["cases"]:
        r, length = old["r"], old["L"]
        raw = gzip.decompress((OLD / old["phase_trace"]["path"]).read_bytes())
        assert hashlib.sha256(raw).hexdigest() == old["phase_trace"]["uncompressed_sha256"]
        assert raw[:4] == b"CPH1"
        values = iter(decode_varints(raw[4:]))
        assert (next(values), next(values)) == (r, length)
        q_cap, t0 = 4 * length, length + 6
        t = q = odd = maximum_excess = maximum_odd_run = 0
        best = new_maximum(r, 1, 0)
        for ones, zeros in zip(values, values):
            for bit, count in ((1, ones), (0, zeros)):
                left, right = max(t, t0), min(t + count, t0 + q_cap)
                count_inside = max(0, right - left)
                t += count
                if count_inside:
                    q += count_inside
                    if bit:
                        odd += count_inside
                        maximum_odd_run = max(maximum_odd_run, count_inside)
                        candidate = new_maximum(r, q, odd)
                        maximum_excess = max(maximum_excess, candidate["positive_excess"])
                        if larger(candidate, best):
                            best = candidate
            if t >= t0 + q_cap:
                break
        assert q == q_cap
        assert 17 * length - 8 * odd >= 0
        assert best["ratio_numerator"] <= 2 * best["ratio_denominator"]
        cases.append({
            "r": r, "L": length, "q_cap": q_cap, "odd_at_cap": odd,
            "maximum_positive_excess": maximum_excess,
            "maximum_odd_run": maximum_odd_run,
            "maximum_E_positive_squared_over_rq": best,
            "phase_trace_uncompressed_sha256": old["phase_trace"]["uncompressed_sha256"],
        })
    return {"cases": cases, "parity_bits_audited": sum(row["q_cap"] for row in cases)}


def verify_local_formulas() -> dict:
    controls = 0
    for r in range(1, 65):
        for precision in (1, 2, 8, 31, 64, 127):
            modulus = 1 << precision
            x = checkpoint_mod(r, precision)
            next_x = checkpoint_mod(r + 1, precision)
            c, c_next = (29, 13) if r & 1 else (13, 29)
            numerator = (64 * x - c) ** 3 + c_next * 729
            assert numerator % 64 == 0
            assert (numerator // 64 * pow(729, -1, modulus)) % modulus == next_x
            next_same = checkpoint_mod(r + 2, precision)
            numerator_same = (64 * x - c) ** 9 + c * 3**24
            assert numerator_same % 64 == 0
            assert (numerator_same // 64 * pow(3**24, -1, modulus)) % modulus == next_same
            controls += 2
    return {"adjacent_and_same_parity_polynomial_controls": controls}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--q-cap", type=int, default=8192)
    parser.add_argument("--upper-r", type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"scope": "exact finite prefixes only; the growing 4L diagonal remains unproved",
              "formula_controls": verify_local_formulas(),
              "stored_full_4L_prefixes": stored_prefixes(),
              "modular_prefix_scan": scan(args.q_cap, args.upper_r)}
    result["source_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    content = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(content)
    print(content, end="")


if __name__ == "__main__":
    main()
