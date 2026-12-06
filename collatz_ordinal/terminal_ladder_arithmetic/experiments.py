"""Exact certificate/minimum evidence, with no global orbit-coverage claim."""

import json
from pathlib import Path

from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_dependencies.parser import recognize as old_recognize
from collatz_ordinal.terminal_ladders.parser import recognize
from collatz_ordinal.terminal_ladder_arithmetic.arithmetic import (
    flat_family, least_member_outside_tier, replay_family, reset_obstruction,
)


def run() -> dict:
    requests = [((), 3, 4), ((), 4, 4), ((3,), 3, 4), ((2, 2, 2), 3, 4),
                ((2, 2, 2), 4, 5), ((2, 2, 2, 2), 3, 4), ((2, 3), 5, 8)]
    examples = []
    for phases, h, q in requests:
        family = flat_family(phases, h, q)
        n = family.certificate.least
        accepted = recognize(n)
        below = resolve(n, len(phases))
        at = resolve(n, len(phases) + 1)
        if not accepted.accepted or below.selection.status != "coverage_gap" or at.selection.status != "certified":
            raise AssertionError("the exact-tier or recognizer comparison failed")
        examples.append({"family": family.as_dict(), "replay": replay_family(family),
                         "parser": accepted.as_dict(), "cycle6_raw_status": old_recognize(n).status,
                         "at_previous_tier": below.selection.status,
                         "at_proved_tier": at.selection.status,
                         "hierarchy_used_steps": at.certificate.steps})
    minimum = least_member_outside_tier(3)
    if old_recognize(minimum["least_input"]).accepted:
        raise AssertionError("the minimum new input was already in the previous grammar")
    return {
        "scope": "Exact terminal-ladder arithmetic and exhaustive parameter minima, not a general Collatz input scan.",
        "family_instances": len(examples), "examples": examples,
        "least_raw_grammar_member": least_member_outside_tier(0),
        "least_member_outside_S3_and_least_new_public_acceptance": minimum,
        "reset_obstructions": [reset_obstruction(j) for j in [1, 2, 3, 11, 43, 171, 683]],
        "independent_bound_constants": {"three_to_twelve": 3 ** 12, "two_to_nineteen": 1 << 19,
                                        "phase_bits_less_than": "5*bit_length(n)",
                                        "full_word_bits_less_than": "6*bit_length(n)"},
        "limitations": [
            "Family cylinders at different q may nest; their densities cannot be added naively.",
            "The least new input is minimal for this exact public extension, not among all S3 gaps.",
            "Every reset-index input remains outside the generalized raw grammar.",
            "No independently total universally sufficient hierarchy tier is proved.",
        ],
    }


if __name__ == "__main__":
    result = run()
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"family_instances": result["family_instances"],
                      "least_raw_input": result["least_raw_grammar_member"]["least_input"],
                      "least_new_public_input": result["least_member_outside_S3_and_least_new_public_acceptance"]["least_input"],
                      "parameter_classes_checked": result["least_member_outside_S3_and_least_new_public_acceptance"]["candidate_families_checked"],
                      "output": str(destination)}, indent=2))
