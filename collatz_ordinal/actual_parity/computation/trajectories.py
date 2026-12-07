#!/usr/bin/env python3
"""Exact actual residual trajectories, maximal phases, and tail balances.

Requires a C++17 compiler and GMP for the accelerated engine. Python's
independent elementary replay checks r<=8. No floating logarithm decides
a parity, crossing, source comparison, or reported budget.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import time


HERE = Path(__file__).resolve().parent


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def log_interval(n: int, terms: int = 80) -> tuple[Fraction, Fraction]:
    z = Fraction(n - 1, n + 1)
    total, power = Fraction(0), z
    for i in range(terms):
        total += 2 * power / (2 * i + 1)
        power *= z * z
    remainder = 2 * power / ((2 * terms + 1) * (1 - z * z))
    return total, total + remainder


def alpha_certificate() -> dict:
    l2, h2 = log_interval(2)
    l3, h3 = log_interval(3)
    scale = 1 << 64
    low_fraction, high_fraction = l3 * scale / h2, h3 * scale / l2
    low = low_fraction.numerator // low_fraction.denominator
    high = -(-high_fraction.numerator // high_fraction.denominator)
    assert high - low == 1
    return {"atanh_series_terms": 80, "denominator": scale,
            "strict_lower_numerator": low, "strict_upper_numerator": high,
            "definition": "lower/2^64 < log_2(3) < upper/2^64",
            "certified_with_exact_fraction_remainders": True}


def decode_runs(raw: bytes):
    assert raw[:4] == b"CPH1"
    offset = 4

    def take():
        nonlocal offset
        value = shift = 0
        while True:
            byte = raw[offset]
            offset += 1
            value |= (byte & 127) << shift
            if byte < 128:
                return value
            shift += 7

    r, L = take(), take()
    yield r, L
    while offset < len(raw):
        yield take(), take()


def integer_digest(value: int) -> str:
    return digest(value.to_bytes((value.bit_length() + 7) // 8, "big"))


def elementary_replay(r: int, steps: int) -> tuple[bytearray, dict]:
    L = 2 * 3**r + 1
    N = (1 << L) - 1
    state, p3, s = N, 1, 0
    bits = bytearray()
    crossing = descent = None
    snapshots = {}
    times = {L + 6: "canonical", 4 * L + 6: "tail3L", 5 * L + 6: "tail4L"}
    for t in range(1, steps + 1):
        bit = state & 1
        bits.append(bit)
        if bit:
            state = (3 * state + 1) // 2
            p3 *= 3
            s += 1
        else:
            state //= 2
        if crossing is None and p3.bit_length() <= t:
            crossing = {"step": t, "odds": s, "state_sha256": integer_digest(state)}
        if descent is None and state < N:
            descent = {"step": t, "odds": s, "state_sha256": integer_digest(state)}
        if t in times:
            snapshots[times[t]] = {"step": t, "odds": s, "state_sha256": integer_digest(state)}
    return bits, {"crossing": crossing, "descent": descent, **snapshots}


def balance_stats(raw: bytes, start: int, end: int) -> dict:
    assert start <= end
    position = balance = odds = 0
    minimum = maximum = min_at = max_at = 0
    iterator = decode_runs(raw)
    next(iterator)
    for a, b in iterator:
        for bit, length in ((1, a), (0, b)):
            left, right = max(start, position), min(end, position + length)
            if right > left:
                used = right - left
                odds += used if bit else 0
                balance += -used if bit else used
                if balance < minimum:
                    minimum, min_at = balance, right - start
                if balance > maximum:
                    maximum, max_at = balance, right - start
            position += length
        if position >= end:
            break
    assert balance == end - start - 2 * odds
    return {"steps": end - start, "odds": odds, "zeros": end - start - odds,
            "zeros_minus_ones": balance,
            "minimum_prefix_balance": minimum, "minimum_at_step": min_at,
            "maximum_prefix_balance": maximum, "maximum_at_step": max_at}


def summarize_case(row: dict, certificate: dict, verify_small: bool) -> dict:
    r, L = row["r"], row["L"]
    prefix = HERE / "traces" / f"r{r:02d}"
    raw_path, zipped_path = prefix.with_suffix(".runs"), prefix.with_suffix(".runs.gz")
    raw = raw_path.read_bytes() if raw_path.exists() else gzip.decompress(zipped_path.read_bytes())
    iterator = decode_runs(raw)
    assert next(iterator) == (r, L)
    bits = bytearray()
    count = 0
    odd_hist, even_hist = Counter(), Counter()
    for a, b in iterator:
        count += 1
        if count > 1:
            odd_hist[a] += 1
        even_hist[b] += 1
        bits.extend(b"\x01" * a)
        bits.extend(b"\x00" * b)
    assert count == row["maximal_phases"] and len(bits) == row["recorded_steps"]
    assert bits.count(1) == row["recorded_odds"]
    if not zipped_path.exists() or raw_path.exists():
        zipped_path.write_bytes(gzip.compress(raw, mtime=0))
    if raw_path.exists():
        raw_path.unlink()
    row["phase_trace"] = {"path": str(zipped_path.relative_to(HERE)),
                          "uncompressed_sha256": digest(raw),
                          "compressed_sha256": digest(zipped_path.read_bytes()),
                          "format": "CPH1, unsigned LEB128 r,L, then maximal (odd,even) run lengths",
                          "last_phase_may_extend_past_last_requested_checkpoint": True}
    row["parity_bytes_sha256"] = digest(bits)
    row["odd_run_histogram_after_initial"] = dict(sorted(odd_hist.items()))
    row["even_run_histogram"] = dict(sorted(even_hist.items()))
    for name in ("crossing", "descent", "canonical", "tail3L", "tail4L"):
        event = row[name]
        if not event["found"]:
            continue
        data = prefix.with_suffix(f".{name}.bin").read_bytes()
        event["state_sha256"] = digest(data)
        event["state_below_start"] = int.from_bytes(data, "big") < (1 << L) - 1
        event["state_file"] = str(prefix.with_suffix(f".{name}.bin").relative_to(HERE))
        event["parity_prefix_sha256"] = digest(bits[:event["step"]])
        assert bits[:event["step"]].count(1) == event["odds"]
        if event["step"] >= L + 6:
            event["canonical_tail"] = balance_stats(raw, L + 6, event["step"])
    if row["crossing"]["found"]:
        crossing = row["crossing"]
        crossing["within_simple_rhin_budget"] = (
            L >= 14 and crossing["odds"].bit_length() <= (10 * L - 133) // 143
        )
        # The exact integer power check covers the possible boundary s=2^e.
        if L >= 14:
            exponent = (10 * L - 133) // 143
            crossing["simple_rhin_budget_log2"] = exponent
            crossing["within_simple_rhin_budget"] = crossing["odds"] <= 1 << exponent
        row["first_crossing_equals_first_actual_descent"] = (
            row["descent"]["found"] and crossing["step"] == row["descent"]["step"]
        )
    if row["canonical"]["found"]:
        canonical_state = int.from_bytes(prefix.with_suffix(".canonical.bin").read_bytes(), "big")
        assert canonical_state == (pow(3, L + 2) + (29 if r % 2 else 13)) // 64
        # Independent elementary replay supplies a readable 256-bit tail
        # even for the three small cases whose 4L trace is shorter.
        tail_bits = bytearray()
        tail_state = canonical_state
        for _ in range(256):
            bit = tail_state & 1
            tail_bits.append(bit)
            tail_state = (3 * tail_state + 1) // 2 if bit else tail_state // 2
        shared = min(256, len(bits) - (L + 6))
        assert tail_bits[:shared] == bits[L + 6:L + 6 + shared]
        row["canonical_tail_first_128_bits"] = "".join(str(bit) for bit in tail_bits[:128])
        row["canonical_tail_first_256_bits"] = "".join(str(bit) for bit in tail_bits)
        row["independent_canonical_tail_replay"] = {"steps": 256, "recorded_bits_compared": shared,
                                                    "passed": True}
    if row["tail3L"]["found"]:
        a3 = row["tail3L"]["canonical_tail"]["odds"]
        row["tail3L"]["balanced_tail_condition"] = 2 * a3 <= 3 * L
        row["tail3L"]["balance_margin"] = 3 * L - 2 * a3
    if row["tail4L"]["found"]:
        a4 = row["tail4L"]["canonical_tail"]["odds"]
        row["tail4L"]["seventeen_over_eight_condition"] = 8 * a4 <= 17 * L
        row["tail4L"]["integer_margin"] = 17 * L - 8 * a4
        row["tail4L"]["half_density_odd_excess"] = a4 - 2 * L
    if verify_small and r <= 8:
        independently_replayed, events = elementary_replay(r, len(bits))
        assert independently_replayed == bits
        for name, event in events.items():
            assert event is not None and row[name]["found"]
            for key, value in event.items():
                assert row[name][key] == value, (r, name, key)
        row["independent_elementary_replay"] = {"steps": len(bits), "passed": True}
    return row


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--r", type=int, nargs="+", default=list(range(1, 13)))
    parser.add_argument("--seconds-cap", type=int, default=600)
    parser.add_argument("--step-multiple", type=int, default=20)
    parser.add_argument("--reuse", action="store_true")
    parser.add_argument("--skip-small-replay", action="store_true")
    args = parser.parse_args()
    assert all(1 <= r <= 14 for r in args.r)
    (HERE / "traces").mkdir(exist_ok=True)
    certificate = alpha_certificate()
    engine_source = HERE / "phase_engine.cpp"
    engine_digest = digest(engine_source.read_bytes())
    binary = HERE / "phase_engine"
    subprocess.run(["g++", "-O3", "-std=c++17", str(engine_source), "-lgmpxx", "-lgmp", "-o", str(binary)], check=True)
    rows = []
    for r in sorted(set(args.r)):
        prefix = HERE / "traces" / f"r{r:02d}"
        engine_receipt = prefix.with_suffix(".engine.json")
        if args.reuse and engine_receipt.exists():
            row = json.loads(engine_receipt.read_text())
            assert row["engine_source_sha256"] == engine_digest
            assert row["logarithm_certificate"] == certificate
        else:
            L = 2 * 3**r + 1
            print(json.dumps({"starting_r": r, "input_bits": L}), flush=True)
            started = time.monotonic()
            completed = subprocess.run(
                [str(binary), str(r), str(prefix), str(certificate["strict_lower_numerator"]),
                 str(certificate["strict_upper_numerator"]), str(args.step_multiple * L + 100),
                 str(args.seconds_cap)], check=True, text=True, stdout=subprocess.PIPE)
            row = json.loads(completed.stdout)
            row["engine_source_sha256"] = engine_digest
            row["logarithm_certificate"] = certificate
            engine_receipt.write_text(json.dumps(row, indent=2) + "\n")
            print(json.dumps({"finished_r": r, "seconds": round(time.monotonic() - started, 3),
                              "status": row["status"], "crossing": row["crossing"]}), flush=True)
        rows.append(summarize_case(row, certificate, not args.skip_small_replay))

    old_path = HERE.parents[1] / "arithmetic_rounds/round3/polynomial_thresholds/receipt.json"
    old = {entry["r"]: entry for entry in json.loads(old_path.read_text())["actual_residual_controls"]}
    historical_comparisons = []
    for row in rows:
        r = row["r"]
        if r in old:
            expected, actual = old[r], row["crossing"]
            assert actual["step"] == expected["first_coefficient_length"]
            assert actual["odds"] == expected["first_coefficient_odd_count"]
            assert actual["parity_prefix_sha256"] == expected["parity_bytes_sha256"]
            historical_comparisons.append(r)
    comparisons = []
    for i, left in enumerate(rows):
        for right in rows[i + 1:]:
            if left["r"] % 2 != right["r"] % 2:
                continue
            delta = right["r"] - left["r"]
            expected = (delta & -delta).bit_length() - 2
            a, b = left["canonical_tail_first_128_bits"], right["canonical_tail_first_128_bits"]
            actual = next((k for k, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
            assert actual == expected
            comparisons.append({"r": left["r"], "s": right["r"], "exact_common_tail_bits": actual})
    for left, right in zip(rows, rows[1:]):
        if right["r"] == left["r"] + 1 and left["crossing"]["found"] and right["crossing"]["found"]:
            right["crossing"]["odd_count_minus_three_previous"] = right["crossing"]["odds"] - 3 * left["crossing"]["odds"]
    prefix_lines = ["# Actual parity prefixes after the common checkpoint", "",
                    "Each block contains exactly 256 actual parity bits after H_r, grouped into four lines of 64 bits. A one denotes an odd shortcut input and a zero an even input. These are prefixes of specific positive inputs, not freely selected words. A block extending beyond the recorded 4L window is supplied by the independent elementary replay from H_r.", ""]
    for row in rows:
        value = row["canonical_tail_first_256_bits"]
        prefix_lines += [f"## r = {row['r']}, L = {row['L']}", "", "```text"]
        prefix_lines += [value[i:i + 64] for i in range(0, 256, 64)]
        prefix_lines += ["```", ""]
    (HERE / "PREFIXES.md").write_text("\n".join(prefix_lines))
    receipt = {"status": "passed", "scope": "Finite actual trajectories, not a uniform parity theorem",
               "all_requested_crossings_found": all(row["crossing"]["found"] for row in rows),
               "all_requested_tail_checkpoints_reached": all(row["tail4L"]["found"] for row in rows),
               "logarithm_certificate": certificate, "cases": rows,
               "historical_parity_hash_comparisons": historical_comparisons,
               "same_parity_index_prefix_comparisons": comparisons,
               "readable_prefixes_sha256": digest((HERE / "PREFIXES.md").read_bytes()),
               "source_sha256": {name: digest((HERE / name).read_bytes()) for name in ("phase_engine.cpp", "trajectories.py", "read_trace.py")}}
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "r_values": [row["r"] for row in rows],
                      "crossings": [{"r": row["r"], "t": row["crossing"].get("step"),
                                     "s": row["crossing"].get("odds"),
                                     "a3L": row["tail3L"].get("canonical_tail", {}).get("odds"),
                                     "a4L": row["tail4L"].get("canonical_tail", {}).get("odds")}
                                    for row in rows]}, indent=2))


if __name__ == "__main__":
    main()
