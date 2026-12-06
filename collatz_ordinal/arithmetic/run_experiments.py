"""Reproduce the arithmetic results without third-party dependencies."""

from __future__ import annotations

import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from certificates import (
    certify_input, check_certificate, enumerate_prefix_certificates,
    make_certificate, odd_run_family,
)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--depth", type=int, default=20)
    parser.add_argument("--family-max-h", type=int, default=64)
    parser.add_argument("--step-limit", type=int, default=10000)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    if args.limit < 2 or args.family_max_h < 3:
        parser.error("require limit>=2 and family-max-h>=3")
    args.output_dir.mkdir(parents=True, exist_ok=True)

    histogram: Counter[int] = Counter()
    maximum_steps = 0
    maximizing_inputs = []
    failures = []
    for n in range(2, args.limit + 1):
        certificate = certify_input(n, args.step_limit)
        if certificate is None:
            failures.append(n)
            continue
        histogram[certificate.steps] += 1
        if certificate.steps > maximum_steps:
            maximum_steps = certificate.steps
            maximizing_inputs = [n]
        elif certificate.steps == maximum_steps:
            maximizing_inputs.append(n)

    family = []
    density = Fraction(3, 4)  # all even starts and 1 mod 4 above 1
    for h in range(2, args.family_max_h + 1):
        q, r, certificate = odd_run_family(h)
        density += Fraction(1, 1 << certificate.depth)
        family.append({
            "h": h, "q": q, "inverse_residue": r,
            "certificate": certificate.as_dict(),
            "check": check_certificate(certificate).__dict__,
        })
    # All omitted h > H lie in n == -1 mod 2^(H+1).
    density_upper = density + Fraction(1, 1 << (args.family_max_h + 1))

    prefix = enumerate_prefix_certificates(args.depth)
    sample_certificates = prefix.pop("sample_certificates")
    results = {
        "map_convention": "C(n)=n/2 for even n, (3n+1)/2 for odd n; first descent below the original n; n>=2",
        "claim_scope": "finite verified experiments and symbolic residue families; universal coverage is not claimed",
        "input_verification": {
            "inclusive_lower": 2, "inclusive_upper": args.limit,
            "maximum_per_input_steps": args.step_limit,
            "verified_inputs": sum(histogram.values()),
            "unresolved_inputs": failures,
            "maximum_first_descent_steps": maximum_steps,
            "maximizing_inputs": maximizing_inputs,
            "first_descent_step_histogram": dict(sorted(histogram.items())),
        },
        "prefix_cover": prefix,
        "odd_run_family": {
            "h_lower": 2, "h_upper": args.family_max_h,
            "formula": "q=min{q>=1:2^q(2^h-1)>3^h-1}; r=(3^h)^(-1) mod 2^q; n == 2^h*r-1 mod 2^(h+q)",
            "total_density_including_even_and_1_mod_4_lower": str(density),
            "total_density_upper": str(density_upper),
            "density_decimal": float(density),
            "tail_error_upper": str(density_upper - density),
            "baseline_density_even_1_mod_4_3_mod_16": "13/16",
            "certificates": family,
        },
    }
    examples = {
        "format_version": 1,
        "positive_controls": [make_certificate(d, r, w).as_dict()
                              for d, r, w in [(1, 0, "0"), (2, 1, "10"), (4, 3, "1100")]],
        "strict_endpoint_negative_control": make_certificate(2, 1, "10", 1).as_dict(),
        "prefix_cover_sample": sample_certificates,
    }
    (args.output_dir / "experiment_results.json").write_text(json.dumps(results, indent=2) + "\n")
    (args.output_dir / "certificate_examples.json").write_text(json.dumps(examples, indent=2) + "\n")
    print(json.dumps({
        "verified_inputs": results["input_verification"]["verified_inputs"],
        "unresolved_inputs": failures,
        "maximum_first_descent_steps": maximum_steps,
        "maximizing_inputs": maximizing_inputs,
        "prefix_final_level": prefix["levels"][-1],
        "closures_using_earlier_prefix": prefix["closures_using_earlier_prefix"],
        "family_density": float(density),
        "family_density_error_bound": str(density_upper - density),
        "output_directory": str(args.output_dir),
    }, indent=2))


if __name__ == "__main__":
    main()
