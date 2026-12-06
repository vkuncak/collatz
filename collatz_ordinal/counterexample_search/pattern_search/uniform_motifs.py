#!/usr/bin/env python3
"""Finite certificates for infinite families of repeated binary motifs.

For width w and motif a, N_r=a(2^(wr)-1)/(2^w-1). Its stable low bits
are the odd-denominator rational -a/(2^w-1). A finite contracting parity
prefix of that rational yields one exact first-descent certificate for
every sufficiently long repetition. The finitely many shorter repeats
are checked separately. This proves first descent, not convergence of
every member of the infinite family.
"""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import time

from search_patterns import evaluate


def repeated(motif: int, width: int, repeats: int) -> int:
    return motif * ((1 << (width * repeats)) - 1) // ((1 << width) - 1)


def contracting_prefix(motif: int, width: int, limit: int) -> dict:
    denominator = (1 << width) - 1
    numerator = -motif
    a, b, d = 1, 0, 1
    word = []
    for k in range(1, limit + 1):
        bit = numerator & 1
        word.append(str(bit))
        if bit:
            numerator = (3 * numerator + denominator) // 2
            a, b = 3 * a, 3 * b + d
        else:
            numerator //= 2
        d *= 2
        assert d * numerator == -a * motif + b * denominator
        if a < d:
            cutoff = max(2, b // (d - a) + 1)
            r0 = max(1, (k + width - 1) // width)
            while repeated(motif, width, r0) < cutoff:
                r0 += 1
            n0 = repeated(motif, width, r0)
            endpoint_numerator = a * n0 + b
            assert endpoint_numerator % d == 0
            assert endpoint_numerator // d < n0
            return {"status": "uniform_first_descent", "width": width,
                    "motif_hex": hex(motif), "parity_word": "".join(word),
                    "steps": k, "odd_steps": word.count("1"),
                    "offset_hex": hex(b), "cutoff_hex": hex(cutoff),
                    "repetitions_from": r0,
                    "least_covered_input_hex": hex(n0),
                    "least_endpoint_hex": hex(endpoint_numerator // d)}
    return {"status": "no_contracting_prefix_within_limit", "width": width,
            "motif_hex": hex(motif), "steps": limit,
            "final_rational_numerator_hex": hex(numerator)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-width", type=int, default=16)
    parser.add_argument("--prefix-limit", type=int, default=20_000)
    parser.add_argument("--finite-limit", type=int, default=100_000)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("uniform_motifs_summary.json"))
    args = parser.parse_args()
    started = time.monotonic()
    certificates = []
    residuals = []
    exceptions_checked = 0
    finite_failures = []
    by_width = {}
    for width in range(1, args.max_width + 1):
        counts = Counter()
        for motif in range(1, 1 << width, 2):
            if motif == (1 << width) - 1:
                counts["all_ones_excluded"] += 1
                continue
            cert = contracting_prefix(motif, width, args.prefix_limit)
            counts[cert["status"]] += 1
            if cert["status"] != "uniform_first_descent":
                residuals.append(cert)
                continue
            finite_checks = []
            for repeats in range(1, cert["repetitions_from"]):
                n = repeated(motif, width, repeats)
                if n == 1:
                    finite_checks.append({"repeats": repeats, "status": "terminal_one"})
                    continue
                evaluation = evaluate(n, limit=args.finite_limit,
                                      stop_at_first_descent=True, basin=1)
                finite_checks.append({"repeats": repeats, "status": evaluation["status"],
                                      "first_descent_steps": evaluation["first_descent_steps"]})
                exceptions_checked += 1
                if evaluation["first_descent_steps"] is None:
                    finite_failures.append({"width": width, "motif_hex": hex(motif),
                                            "repeats": repeats, "evaluation": evaluation})
            cert["shorter_repetitions"] = finite_checks
            certificates.append(cert)
        by_width[str(width)] = dict(counts)
        print(json.dumps({"width": width, "counts": dict(counts),
                          "elapsed_seconds": round(time.monotonic() - started, 3)}), flush=True)

    certificate_path = args.output.with_name("uniform_motif_certificates.json.gz")
    serialized = json.dumps(certificates, separators=(",", ":"), sort_keys=True).encode()
    with gzip.GzipFile(filename=str(certificate_path), mode="wb", mtime=0) as f:
        f.write(serialized)
    summary = {
        "scope": "First descent for every repetition of each certified motif, excluding the terminal integer 1; not an infinite convergence theorem.",
        "max_width": args.max_width, "prefix_limit": args.prefix_limit,
        "finite_exception_limit": args.finite_limit, "by_width": by_width,
        "infinite_families_certified": len(certificates),
        "finite_exception_inputs_checked": exceptions_checked,
        "all_ones_motifs_excluded": args.max_width,
        "residuals": residuals, "finite_failures": finite_failures,
        "largest_uniform_prefix_steps": max(c["steps"] for c in certificates),
        "largest_repetition_threshold": max(c["repetitions_from"] for c in certificates),
        "hardest_prefixes": sorted(certificates, key=lambda c:c["steps"], reverse=True)[:10],
        "certificate_file": certificate_path.name,
        "uncompressed_certificate_sha256": hashlib.sha256(serialized).hexdigest(),
        "elapsed_seconds": round(time.monotonic() - started, 3),
    }
    args.output.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: summary[k] for k in ("infinite_families_certified", "finite_exception_inputs_checked", "largest_uniform_prefix_steps", "largest_repetition_threshold", "elapsed_seconds")}), flush=True)


if __name__ == "__main__":
    main()
