#!/usr/bin/env python3
"""Exact, bounded searches of compactly specified large Collatz inputs.

This is a search, not a counterexample proof. A first descent eliminates a
least-counterexample candidate, whereas reaching the explicitly recorded
finite basin is the stronger outcome used for the shortlisted candidates.
Only Python integer arithmetic decides parity, iterates, limits, and ranks.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import time


SEED = 20261206
MINIMUM = 1 << 71
LOCAL_BASIN = 100_000


def valuation2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def fingerprint(n: int) -> str:
    return hashlib.sha256(n.to_bytes((n.bit_length() + 7) // 8, "big")).hexdigest()


def affine(word: str) -> tuple[int, int, int]:
    a, b, d = 1, 0, 1
    for bit in word:
        if bit == "1":
            a, b = 3 * a, 3 * b + d
        elif bit != "0":
            raise ValueError("Parity word must be binary")
        d *= 2
    return a, b, d


def rotate_to_expanding_prefixes(word: str) -> str:
    """Rotate an expanding word after its minimum exact prefix multiplier."""
    a = minimum_a = 1
    minimum_j = 0
    for j, bit in enumerate(word, 1):
        if bit == "1":
            a *= 3
        if (a << minimum_j) < (minimum_a << j):
            minimum_a, minimum_j = a, j
    result = word[minimum_j:] + word[:minimum_j]
    a = 1
    for j, bit in enumerate(result, 1):
        if bit == "1":
            a *= 3
        assert a > (1 << j), (word, result, j)
    return result


def construct(spec: dict) -> int:
    if spec["kind"] == "periodic_binary":
        width, repeats = spec["width"], spec["repeats"]
        motif = int(spec["motif_hex"], 16)
        assert (1 << (width - 1)) <= motif < (1 << width)
        return motif * ((1 << (width * repeats)) - 1) // ((1 << width) - 1)
    if spec["kind"] == "expanding_fixed_point_lift":
        a, b, d = affine(spec["parity_word"])
        assert a > d
        modulus = 1 << spec["precision_bits"]
        residue = (-b * pow(a - d, -1, modulus)) % modulus
        return residue + spec["lift"] * modulus
    raise ValueError(spec["kind"])


def evaluate(n: int, *, limit: int, stop_at_first_descent: bool,
             bit_limit: int = 262_144, basin: int = LOCAL_BASIN) -> dict:
    """Exact odd-step acceleration; count every underlying shortcut step.

    First crossings during a halving run are computed exactly. Brent's
    constant-memory check detects a repeated odd state, with a verifiable
    shortcut period. Finite limits always produce an unresolved outcome.
    """
    assert n > 1 and n & 1
    x = n
    steps = batches = 0
    first_descent = None
    first_descent_endpoint = None
    peak_bits = n.bit_length()
    peak = n
    anchor, anchor_step, power, lam = x, 0, 1, 0
    status = "step_limit"
    cycle = None
    while steps < limit:
        if x <= basin:
            status = "local_basin"
            break
        assert x & 1
        y = (3 * x + 1) // 2
        steps += 1
        batches += 1
        if y > peak:
            peak, peak_bits = y, y.bit_length()
        if peak_bits > bit_limit:
            x, status = y, "bit_limit"
            break
        halving_count = valuation2(y)
        allowed_halvings = min(halving_count, limit - steps)

        if first_descent is None and (y >> allowed_halvings) < n:
            crossing = (y // n).bit_length()
            assert crossing <= allowed_halvings
            first_descent = steps + crossing
            first_descent_endpoint = y >> crossing
            if stop_at_first_descent:
                steps, x, status = first_descent, first_descent_endpoint, "first_descent"
                break
        if (y >> allowed_halvings) <= basin:
            crossing = (y // (basin + 1)).bit_length()
            assert crossing <= allowed_halvings
            steps, x, status = steps + crossing, y >> crossing, "local_basin"
            break
        x = y >> allowed_halvings
        steps += allowed_halvings
        if allowed_halvings != halving_count:
            status = "step_limit"
            break
        lam += 1
        if x == anchor:
            cycle = {"anchor_hex": hex(anchor), "shortcut_period": steps - anchor_step,
                     "odd_period": lam}
            status = "nontrivial_cycle"
            break
        if lam == power:
            anchor, anchor_step = x, steps
            power *= 2
            lam = 0

    result = {
        "status": status, "steps": steps, "odd_batches": batches,
        "initial_bits": n.bit_length(), "final_bits": x.bit_length(),
        "peak_bits": peak_bits, "first_descent_steps": first_descent,
        "initial_sha256": fingerprint(n), "final_sha256": fingerprint(x),
        "peak_sha256": fingerprint(peak),
    }
    if x <= basin:
        result["basin_entry"] = x
    if first_descent_endpoint is not None:
        result["first_descent_endpoint_sha256"] = fingerprint(first_descent_endpoint)
    if cycle:
        result["cycle"] = cycle
    return result


def candidates(seed: int = SEED):
    rng = random.Random(seed)
    # All leading/trailing-one binary motifs of width at most twelve.
    for width in range(2, 13):
        for motif in range((1 << (width - 1)) | 1, 1 << width, 2):
            for repeats in (8, 32, 128, 512):
                yield {"kind": "periodic_binary", "family": "exhaustive_small_motif",
                       "width": width, "motif_hex": hex(motif), "repeats": repeats}
    # Wider reproducible motifs with several distinct one densities.
    for case in range(2000):
        width = rng.choice((16, 31, 63, 127, 255))
        density_numerator = rng.choice((5, 6, 7, 8, 9))
        motif = (1 << (width - 1)) | 1
        for j in range(1, width - 1):
            if rng.randrange(10) < density_numerator:
                motif |= 1 << j
        yield {"kind": "periodic_binary", "family": "seeded_wide_motif", "case": case,
               "width": width, "motif_hex": hex(motif),
               "repeats": rng.choice((8, 32, 128))}
    # Pick the expansion factors closest to one among 2 <= h <= 512.
    ranked = []
    for h in range(2, 513):
        a = 3 ** h
        k = a.bit_length() - 1
        ranked.append((Fraction(a, 1 << k), h, k))
    choices = sorted(ranked)[:16]
    choices += [entry for entry in ranked if entry[1] in (2, 3, 4, 5, 7, 12, 17, 27, 41)]
    used = set()
    for multiplier, h, k in choices:
        if h in used:
            continue
        used.add(h)
        clustered = "1" * h + "0" * (k - h)
        balanced = "".join(str(((j + 1) * h + k - 1) // k - (j * h + k - 1) // k)
                           for j in range(k))
        variants = [("clustered", clustered), ("balanced", balanced)]
        for variant in range(2):
            scrambled = list(clustered)
            rng.shuffle(scrambled)
            variants.append((f"shuffled_{variant}", rotate_to_expanding_prefixes("".join(scrambled))))
        for pattern, word in variants:
            # Check the exact multiplier of every prefix, independent of its offset.
            assert rotate_to_expanding_prefixes(word) == word
            for requested_bits in (128, 512, 2048, 8192):
                copies = max(1, requested_bits // k)
                precision = k * copies
                for lift in (0, 1, 7):
                    yield {"kind": "expanding_fixed_point_lift",
                           "family": "near_critical_parity", "shape": pattern,
                           "ones": h, "parity_word": word,
                           "precision_bits": precision, "forced_copies": copies,
                           "forced_steps": precision, "lift": lift}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    parser.add_argument("--seed", type=int, default=SEED)
    parser.add_argument("--step-limit", type=int, default=250_000)
    parser.add_argument("--full-limit", type=int, default=2_000_000)
    parser.add_argument("--shortlist", type=int, default=32)
    args = parser.parse_args()
    started = time.monotonic()
    records = []
    seen = set()
    skipped_small = 0
    for spec in candidates(args.seed):
        n = construct(spec)
        if n < MINIMUM:
            skipped_small += 1
            continue
        digest = fingerprint(n)
        if digest in seen:
            continue
        seen.add(digest)
        result = evaluate(n, limit=args.step_limit, stop_at_first_descent=True)
        records.append({"spec": spec, "evaluation": result})
        if len(records) % 1000 == 0:
            print(json.dumps({"evaluated": len(records), "elapsed_seconds": round(time.monotonic()-started, 3),
                              "largest_first_descent": max(r["evaluation"]["first_descent_steps"] or 0 for r in records)}), flush=True)
    def difficulty(record):
        e = record["evaluation"]
        return Fraction(e["first_descent_steps"] or args.step_limit, e["initial_bits"])
    ranking = sorted(records, key=difficulty, reverse=True)
    absolute_ranking = sorted(records, key=lambda r: r["evaluation"]["first_descent_steps"] or args.step_limit, reverse=True)
    shortlist, shortlist_hashes = [], set()
    for record in ranking[:args.shortlist] + absolute_ranking[:args.shortlist]:
        digest = record["evaluation"]["initial_sha256"]
        if digest not in shortlist_hashes:
            shortlist_hashes.add(digest)
            full = evaluate(construct(record["spec"]), limit=args.full_limit, stop_at_first_descent=False)
            shortlist.append({**record, "full_evaluation": full})
    unresolved = [r for r in records if r["evaluation"]["status"] not in ("first_descent", "local_basin")]
    output = {
        "scope": "Finite exact search; first descent alone does not prove convergence.",
        "seed": args.seed, "minimum_inclusive": "2^71", "local_basin_inclusive": LOCAL_BASIN,
        "first_descent_step_limit": args.step_limit, "full_shortlist_step_limit": args.full_limit,
        "bit_limit": 262144, "distinct_candidates": len(records), "skipped_small_specs": skipped_small,
        "families": dict(Counter(r["spec"]["family"] for r in records)),
        "statuses": dict(Counter(r["evaluation"]["status"] for r in records)),
        "shortlist_statuses": dict(Counter(r["full_evaluation"]["status"] for r in shortlist)),
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "shortlist": shortlist, "unresolved": unresolved,
        "best_ratio": ranking[:10], "longest_first_descent": absolute_ranking[:10],
        "records": records,
    }
    args.output.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({k: output[k] for k in ("distinct_candidates", "families", "statuses", "shortlist_statuses", "elapsed_seconds")}), flush=True)


if __name__ == "__main__":
    main()
