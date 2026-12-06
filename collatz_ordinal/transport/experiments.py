"""Reproduce cycle-2 symbolic certificates, density sums, and selector audit."""

from __future__ import annotations

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import (
    make_certificate, odd_run_family, select_known_certificate,
)
from .transport import (
    check_transport, make_transport, odd_even_odd_family, pumped_seed_family,
    select_certificate,
)


def decimal_fraction(value: Fraction, digits: int = 50) -> str:
    with localcontext() as context:
        context.prec = digits
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--family-max-h", type=int, default=64)
    parser.add_argument("--pump-max-t", type=int, default=64)
    parser.add_argument("--sample-limit", type=int, default=100000)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    args = parser.parse_args()
    if args.family_max_h < 2 or args.pump_max_t < 1 or args.sample_limit < 2:
        parser.error("require family-max-h>=2, pump-max-t>=1, sample-limit>=2")

    base = [make_certificate(1, 0, "0"), make_certificate(2, 1, "10")]
    cycle1 = [odd_run_family(h)[2] for h in range(2, args.family_max_h + 1)]
    additions = [odd_even_odd_family(h) for h in range(2, args.family_max_h + 1)]
    pumped = [pumped_seed_family(t) for t in range(1, args.pump_max_t + 1)]
    certificates = base + cycle1 + [x.transport.certificate for x in additions + pumped]
    for index, first in enumerate(certificates):
        for second in certificates[index + 1:]:
            modulus = 1 << min(first.depth, second.depth)
            if (first.residue - second.residue) % modulus == 0:
                raise AssertionError("claimed disjoint symbolic cylinders overlap")

    old_density = sum((Fraction(1, 1 << c.depth) for c in base + cycle1), Fraction())
    family_increment = sum((Fraction(1, 1 << x.transport.certificate.depth) for x in additions), Fraction())
    pump_increment = sum((Fraction(1, 1 << x.transport.certificate.depth) for x in pumped), Fraction())
    density = old_density + family_increment + pump_increment
    # All old/new h-family tails lie in n == -1 mod 2^(H+1).
    h_tail = Fraction(1, 1 << (args.family_max_h + 1))
    # Each pump term has modulus at least 2^(3t+56).
    pump_tail = Fraction(1, 7 * (1 << (3 * args.pump_max_t + 56)))
    tail_bound = h_tail + pump_tail

    counts = Counter()
    gaps = []
    previously_uncovered = []
    for n in range(2, args.sample_limit + 1):
        selection = select_certificate(n)
        counts[selection.source] += 1
        if selection.status == "coverage_gap":
            if len(gaps) < 25:
                gaps.append(n)
        elif selection.source != "cycle1_structural" and len(previously_uncovered) < 25:
            if select_known_certificate(n) is not None:
                raise AssertionError("reported new support was already in previous selector")
            previously_uncovered.append(n)

    negative = [
        ("downstream descent does not retain original target", make_transport(6, 7, ("1110", "10"))),
        ("contracting slope can still have a growing endpoint", make_transport(8, 7, ("1110100", "1"))),
    ]
    result = {
        "scope": "symbolic independently total families and original-target transport; global coverage remains open",
        "map": "shortcut C, with terminal input 1; descent target is original input n",
        "density": {
            "h_truncation": args.family_max_h, "pump_truncation": args.pump_max_t,
            "cycle1_exact_partial": str(old_density),
            "odd_even_odd_exact_increment_partial": str(family_increment),
            "pump_exact_increment_partial": str(pump_increment),
            "extended_exact_partial": str(density),
            "extended_exact_upper_bound": str(density + tail_bound),
            "tail_error_bound": str(tail_bound),
            "cycle1_rounded_decimal": decimal_fraction(old_density),
            "odd_even_odd_rounded_decimal_increment": decimal_fraction(family_increment),
            "pump_rounded_decimal_increment": decimal_fraction(pump_increment),
            "extended_rounded_decimal": decimal_fraction(density),
            "independent_finite_disjointness_check": True,
            "checked_cylinders": len(certificates),
            "comparison_warning": "cycle1 depth20 finite sieve already covered15957/16384; this extends the compact structural selector, not the best finite sieve density",
        },
        "finite_selector_audit": {
            "inclusive_lower": 2, "inclusive_upper": args.sample_limit,
            "fallback_steps": 0, "counts_by_source": dict(counts),
            "first_coverage_gaps": gaps,
            "first_newly_supported_inputs": previously_uncovered,
        },
        "new_family_certificates": [x.as_dict() for x in additions],
        "pumped_certificates": [x.as_dict() for x in pumped],
        "selected_examples": {str(n): select_certificate(n).as_dict() for n in (1, 7, 11, 27, 31, 175)},
        "bounded_fallback_examples": {
            "31_with_budget1": select_certificate(31, 1).as_dict(),
            "31_with_budget100": select_certificate(31, 100).as_dict(),
        },
        "negative_controls": [
            {"description": description, "transport": certificate.as_dict(),
             "check": check_transport(certificate).__dict__}
            for description, certificate in negative
        ],
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "cycle1_density_partial": decimal_fraction(old_density, 25),
        "new_family_increment_partial": decimal_fraction(family_increment, 25),
        "pumped_increment_partial": decimal_fraction(pump_increment, 25),
        "extended_density_partial": decimal_fraction(density, 25),
        "tail_error_bound": str(tail_bound),
        "selector_counts": dict(counts),
        "first_coverage_gaps": gaps,
        "checked_disjoint_cylinders": len(certificates),
        "output": str(args.output),
    }, indent=2))


if __name__ == "__main__":
    main()
