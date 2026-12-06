"""Exact cycle-3 class unions and finite selector audit, with explicit scope."""

from __future__ import annotations

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import make_certificate, odd_run_family
from collatz_ordinal.transport.transport import odd_even_odd_family, pumped_seed_family
from .families import (
    TAILS, cylinder_union_density, maximal_odd_even_phase, pullback_family,
    seed_suffix_transfers, select_certificate, try_phase_transfer,
)


def decimal_fraction(value):
    with localcontext() as context:
        context.prec = 50
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-h", type=int, default=64)
    parser.add_argument("--max-t", type=int, default=64)
    parser.add_argument("--sample-limit", type=int, default=100000)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    args = parser.parse_args()
    if args.max_h < 2 or args.max_t < 1 or args.sample_limit < 2:
        parser.error("require max-h>=2, max-t>=1, sample-limit>=2")

    old = [make_certificate(1, 0, "0"), make_certificate(2, 1, "10")]
    old += [odd_run_family(h)[2] for h in range(2, args.max_h + 1)]
    old += [odd_even_odd_family(h).transport.certificate for h in range(2, args.max_h + 1)]
    old += [pumped_seed_family(t).transport.certificate for t in range(1, args.max_t + 1)]
    families = [pullback_family(h, name) for h in range(2, args.max_h + 1) for name in TAILS]
    suffixes = seed_suffix_transfers()
    with_pullbacks = old + [family.transport.certificate for family in families]
    direct = with_pullbacks + [transfer.transport.certificate for transfer in suffixes]
    old_density = cylinder_union_density(old)
    pullback_density = cylinder_union_density(with_pullbacks)
    direct_density = cylinder_union_density(direct)
    tail_bound = Fraction(1, 1 << (args.max_h + 1)) + Fraction(1, 7 * (1 << (3 * args.max_t + 56)))

    counts = Counter()
    gaps = []
    for n in range(2, args.sample_limit + 1):
        selected = select_certificate(n)
        counts[selected.source] += 1
        if selected.status == "coverage_gap" and len(gaps) < 30:
            gaps.append(n)
    examples = {}
    for n in (31, 39, 47, 59, 63, 71, 79, 91):
        selected = select_certificate(n)
        certificate = selected.certificate
        endpoint = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
        examples[str(n)] = {"selection": selected.as_dict(),
                            "actual_phase": maximal_odd_even_phase(n).as_dict(),
                            "certified_endpoint": endpoint}
    bad_switch = try_phase_transfer(31, make_certificate(2, 1, "10"))
    result = {
        "scope": "uniform guarded fixed-tail pullbacks, generic suffix transfer, and one actual phase switch; universal coverage remains open",
        "structural_selector": "fixed, independently total, nonrecursive downstream grammar; fallback disabled in audit",
        "direct_subsystem_density": {
            "scope": "old families plus new direct pullbacks plus finite symbolic suffix closure; excludes the additional actual-phase transfer rule",
            "h_truncation": args.max_h, "pump_truncation": args.max_t,
            "stored_cylinders_with_overlaps": len(direct),
            "method": "exact least-significant-bit prefix union, NOT addition of overlapping class densities",
            "cycle2_exact_partial": str(old_density),
            "with_pullbacks_exact_partial": str(pullback_density),
            "with_suffixes_exact_partial": str(direct_density),
            "direct_exact_upper_bound": str(direct_density + tail_bound),
            "tail_bound_on_exact_fraction": str(tail_bound),
            "cycle2_rounded_partial": decimal_fraction(old_density),
            "with_pullbacks_rounded_partial": decimal_fraction(pullback_density),
            "direct_rounded_partial": decimal_fraction(direct_density),
            "comparison_warning": "cycle1 finite depth20 sieve already covered15957/16384; this is a structural grammar extension, not an improved finite-sieve record",
        },
        "full_selector_finite_audit": {
            "inclusive_lower": 2, "inclusive_upper": args.sample_limit,
            "fallback_steps": 0, "counts_by_source": dict(counts),
            "first_coverage_gaps": gaps,
            "no_density_inference": "only a finite audit is asserted for the full selector including actual-phase transfers",
        },
        "pullback_families": [family.as_dict() for family in families],
        "suffix_transfer_source": pumped_seed_family(1).transport.as_dict(),
        "suffix_transfers": [transfer.as_dict() for transfer in suffixes],
        "requested_examples": examples,
        "negative_original_target_switch": bad_switch.as_dict(),
        "remaining_obligation": "guarded local progress does not bound an unbounded sequence of switches or remove the exposed complement",
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "stored_cylinders_with_overlaps": len(direct),
        "symbolic_suffix_transfers": len(suffixes),
        "cycle2_density_partial": decimal_fraction(old_density),
        "with_pullbacks_density_partial": decimal_fraction(pullback_density),
        "direct_density_partial": decimal_fraction(direct_density),
        "full_selector_finite_counts": dict(counts),
        "first_coverage_gaps": gaps,
        "requested_example_endpoints": {n: example["certified_endpoint"] for n, example in examples.items()},
        "output": str(args.output),
    }, indent=2))


if __name__ == "__main__":
    main()
