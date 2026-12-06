"""Reproduce uniform recursive certificates and strict hierarchy-extension examples."""

from __future__ import annotations

from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.switching_families.families import (
    cylinder_union_density, select_certificate as cycle3_select,
)
from .families import (
    SEEDS, check_recursive_family, nested_ladder_family, odd_ladder_family, replay_family,
    reset_prefix, seed_ladder_family,
)


def decimal_fraction(value):
    with localcontext() as context:
        context.prec = 50
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def main() -> None:
    ordinary_h = list(range(2, 21))
    large_h = [59, 60, 64, 80]
    odd_instances = [odd_ladder_family(h) for h in ordinary_h + large_h]
    seed_instances = [seed_ladder_family(name, t) for name in SEEDS for t in range(3, 21)]
    all_instances = odd_instances + seed_instances
    for instance in all_instances:
        if not check_recursive_family(instance).accepted:
            raise AssertionError("generated recursive family proof rejected")
    certificates = [instance.transport.certificate for instance in all_instances]
    exact_finite_union = cylinder_union_density(certificates)
    sum_of_weights = sum((Fraction(1, 1 << certificate.depth) for certificate in certificates), Fraction())
    if exact_finite_union != sum_of_weights:
        raise AssertionError("claimed recursive-family disjointness failed")

    hierarchy = []
    for h in large_h:
        instance = odd_ladder_family(h)
        n = instance.transport.certificate.least
        old = cycle3_select(n)
        result = resolve(n, 1)
        if old.status != "coverage_gap" or result.selection.status != "certified" or result.witness is None:
            raise AssertionError("uniform S1>S0 comparison failed")
        sources = result.witness.sources
        if not h < len(sources) <= 2 * h or any(source.used_word != "10" for source in sources):
            raise AssertionError("unbounded actual source-call theorem failed")
        hierarchy.append({
            "h": h, "original_start": n, "start_bit_length": n.bit_length(),
            "S0_status": old.status, "S1_status": result.selection.status,
            "source_calls_before_original_descent": len(sources),
            "all_sources_are_the_known_10_rule": True,
            "first_checkpoint": result.initial_checkpoint,
            "final_endpoint": result.witness.endpoint,
            "used_shortcut_steps": result.certificate.steps,
            "guarded_full_family_steps": instance.transport.certificate.steps,
            "full_family_replay": replay_family(instance),
        })

    seed_bases = {}
    for name, spec in SEEDS.items():
        instance = seed_ladder_family(name, 3)
        prefix = affine_word(spec.prefix)
        seed_bases[name] = {
            "prefix": spec.prefix, "prefix_steps": prefix.steps,
            "prefix_multiplier": 3 ** prefix.odd_steps, "prefix_offset": prefix.offset,
            "prefix_denominator": 1 << prefix.steps,
            "family": instance.as_dict(),
            "replay": replay_family(instance, spec.minimum_start),
            "scope": "uniform t>=3 proof lift from a fixed checked seed, not a proof of the entire reset-index family",
        }

    nested_records = []
    for t, h in [(t, 59) for t in range(5)] + [(3, 64)]:
        instance = nested_ladder_family(t, h)
        n = instance.transport.certificate.least
        lower = resolve(n, t)
        higher = resolve(n, t + 1)
        if lower.selection.status != "coverage_gap" or higher.selection.status != "certified":
            raise AssertionError("exact hierarchy-tier theorem failed")
        if not instance.transport.certificate.word.startswith(higher.certificate.word):
            raise AssertionError("hierarchy returned a word outside the guarded construction")
        nested_records.append({
            "t": t, "h": h, "family": instance.as_dict(),
            "original_start": n, "start_bit_length": n.bit_length(),
            "minimum_successful_tier": t + 1,
            "tier_t_status": lower.selection.status,
            "tier_t_plus_one_status": higher.selection.status,
            "successful_word_is_guarded_prefix": True,
            "used_shortcut_steps": higher.certificate.steps,
            "guarded_full_word_steps": instance.transport.certificate.steps,
        })

    density = Fraction(1, 1984) + Fraction(1, 3 * (1 << 19)) + Fraction(1, 3 * (1 << 59))
    strict_extension_density = Fraction(1, 31 * (1 << 291))
    result = {
        "scope": "independently total recursive-family proofs; universal Collatz/reset-family coverage is not claimed",
        "proof_parameter": "remaining repetitions r, with guarded recursive rule(r,b)->(r-1,3b)",
        "odd_ladder_families": [instance.as_dict() for instance in odd_instances],
        "seed_ladder_families": [instance.as_dict() for instance in seed_instances],
        "seed_bases": seed_bases,
        "uniform_strict_hierarchy_extension": hierarchy,
        "all_finite_hierarchy_levels_strict": {
            "theorem": "for every t>=0,h>=max(59,t), every member of(110)^t1^h0(10)^(2h) is outside S_t and inside S_(t+1)",
            "scope": "the frozen cycle3 base selector and its repeated-transfer hierarchy only",
            "examples": nested_records,
        },
        "domain_density": {
            "scope": "these three pairwise-disjoint families alone, not an addition to previous selector coverage",
            "odd_ladder_exact": "1/1984",
            "seed159_exact": str(Fraction(1, 3 * (1 << 19))),
            "seed1819_exact": str(Fraction(1, 3 * (1 << 59))),
            "combined_exact": str(density), "combined_rounded_decimal": decimal_fraction(density),
            "uniform_S1_not_S0_subfamily_exact": str(strict_extension_density),
            "finite_overlap_check": True,
            "finite_proof_instances_checked": len(all_instances),
        },
        "universal_reset_prefix_examples": [reset_prefix(j) for j in range(1, 13)],
        "reset_family_remaining_obligation": (
            "The uniform prefix reaches the odd M_j=(3^(6j)-1)/(8*2^v2(j)), still above the original n_j. "
            "The fixed seed1819 is lifted to an infinite t-family, but no theorem proves descent for every reset index j."
        ),
    }
    output = Path(__file__).with_name("results.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "recursive_family_instances": len(all_instances),
        "strict_hierarchy_examples": [
            {key: item[key] for key in ("h", "start_bit_length", "source_calls_before_original_descent", "used_shortcut_steps")}
            for item in hierarchy
        ],
        "seed_endpoints": {name: item["replay"]["endpoint"] for name, item in seed_bases.items()},
        "reset_prefix_examples": 12,
        "nested_exact_tier_examples": [{key: item[key] for key in ("t", "h", "minimum_successful_tier", "used_shortcut_steps")}
                                       for item in nested_records],
        "family_domain_exact_density": str(density),
        "output": str(output),
    }, indent=2))


if __name__ == "__main__":
    main()
