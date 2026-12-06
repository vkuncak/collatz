"""Reproducible exact examples, distinguished from the parameter-uniform proof."""

from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path

from collatz_ordinal.adaptive_families.families import (
    check_adaptive_family, phase_cost, phase_ladder_family, recommended_tail,
    repeated_three_density, replay_family, reset_obstruction,
)
from collatz_ordinal.recursive_families.families import select_family_certificate as cycle4_family_select
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import check_transport, make_transport


def ratio(value: Fraction) -> dict:
    return {"numerator": value.numerator, "denominator": value.denominator}


def run() -> dict:
    examples = []
    lists = [(), (3,), (2, 3), (3, 2), (2, 5, 2), (5, 3, 2), (7, 4),
             (60, 2), (2, 11, 3, 8), tuple(range(2, 12))]
    requests = [(phases, recommended_tail(phases), True) for phases in lists]
    requests += [((3,) * 19, 59, True), ((2,) * 80, 59, False)]
    for phases, h, audit_hierarchy in requests:
        family = phase_ladder_family(phases, h)
        cert = family.transport.certificate
        replay = replay_family(family)
        n = cert.least
        item = {
            "family": family.as_dict(), "family_checker_accepted": check_adaptive_family(family).accepted,
            "amplitude_budget": ratio(family.budget), "original_start": n,
            "input_bits": n.bit_length(), "full_endpoint": replay["endpoint"],
            "original_target_margin": n - replay["endpoint"],
            "actual_phases": replay["phases"],
            "tail_entry": replay["tail"]["entry"],
            "recursive_tail_parameter": 2 * h,
            "input_phase_read_bound": n.bit_length(),
            "theorem_minimum_tier": len(phases) + 1,
            "hierarchy_audit_performed": audit_hierarchy,
            "cycle4_family_selector_status": cycle4_family_select(n).status,
        }
        if audit_hierarchy:
            below = resolve(n, len(phases))
            at = resolve(n, len(phases) + 1)
            if below.selection.status != "coverage_gap" or at.selection.status != "certified":
                raise AssertionError("minimum-tier theorem failed on an audited example")
            if not cert.word.startswith(at.certificate.word):
                raise AssertionError("hierarchy left the proved guarded word")
            item.update({"at_previous_tier": below.selection.status,
                         "at_proved_tier": at.selection.status,
                         "hierarchy_used_steps": at.certificate.steps})
        examples.append(item)

    control = phase_ladder_family((2, 5, 3), 59)
    replay = replay_family(control)
    first_source = replay["tail"]["sources"][0]
    words = tuple("1" * a + "0" for a in control.phase_lengths + (control.h,)) + ("10",)
    transport = make_transport(max(sum(map(len, words)), replay["original_target"].bit_length()),
                               replay["original_target"], words)
    negative = {
        "original_target": replay["original_target"],
        "local_source_start": first_source["start"],
        "local_source_endpoint": first_source["endpoint"],
        "local_source_descends": first_source["endpoint"] < first_source["start"],
        "original_target_closed": first_source["endpoint"] < replay["original_target"],
        "composite_checker_accepted": check_transport(transport).accepted,
    }
    if not negative["local_source_descends"] or negative["original_target_closed"] or negative["composite_checker_accepted"]:
        raise AssertionError("original-target negative control failed")

    density = repeated_three_density()
    with localcontext() as context:
        context.prec = 60
        approximate = str(Decimal(density.numerator) / Decimal(density.denominator))
    return {
        "scope": "Parameterized theorems are proved in RESULTS.md; finite examples do not establish global coverage.",
        "family_instances": len(examples),
        "hierarchy_audits": sum(item["hierarchy_audit_performed"] for item in examples),
        "phase_costs": {str(a): phase_cost(a) for a in range(2, 21)},
        "examples": examples,
        "original_target_negative_control": negative,
        "repeated_three_subfamily_density": {
            "definition": "(1110)^t 1^h0(10)^(2h), t>=1, h>=max(59,4t)",
            "exact": ratio(density), "rounded_decimal": approximate,
            "added_to_previous_selector_density": False,
            "disjoint_from_cycle4_constructed_families": True,
        },
        "adaptive_family_density_upper_bound": ratio(Fraction(128, 93 * (1 << 296))),
        "adaptive_increment_beyond_S3_density_upper_bound": ratio(Fraction(2, 93 * (1 << 296))),
        "reset_obstructions": [reset_obstruction(j) for j in [1, 2, 3, 4, 10, 20, 100]],
        "limitations": [
            "The exact minimum-tier result concerns the unchanged frozen base and hierarchy.",
            "The parser is independently total but can return a coverage gap.",
            "Every reset-index input is outside this particular adaptive family.",
            "No universally sufficient input-derived tier has been proved.",
        ],
    }


if __name__ == "__main__":
    result = run()
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"family_instances": result["family_instances"],
                      "hierarchy_audits": result["hierarchy_audits"],
                      "reset_obstructions": len(result["reset_obstructions"]),
                      "output": str(destination)}, indent=2))
