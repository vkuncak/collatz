"""Exact finite evidence for the sharp theorem; no orbit-search coverage claim."""

import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_families.families import (
    admitted_phase_lists, bank_exclusion_audit, check_sharpened_family,
    least_representative_above_tier, phase_ladder_family, recommended_tail,
    replay_family, reset_obstruction,
)
from collatz_ordinal.transport.transport import check_transport, make_transport


def run() -> dict:
    requests = [(phases, 3) for phases in admitted_phase_lists(3)]
    requests += [((), h) for h in range(4, 8)]
    requests += [((3,), 4), ((2, 3), 4), ((3, 2), 4), ((2,), 5),
                 ((2, 2), 5), ((2, 5, 2), 10), ((7, 4), recommended_tail((7, 4)))]
    examples = []
    for phases, h in requests:
        family = phase_ladder_family(phases, h)
        replay = replay_family(family)
        cert = family.transport.certificate
        below = resolve(cert.least, len(phases))
        at = resolve(cert.least, len(phases) + 1)
        if (below.selection.status != "coverage_gap" or at.selection.status != "certified"
                or not cert.word.startswith(at.certificate.word)):
            raise AssertionError("audited minimum-tier statement failed")
        examples.append({
            "family": family.as_dict(), "checker_accepted": check_sharpened_family(family).accepted,
            "replay": replay, "at_previous_tier": below.selection.status,
            "at_proved_tier": at.selection.status,
            "hierarchy_used_steps": at.certificate.steps,
            "hierarchy_endpoint": (3 ** at.certificate.odd_steps * cert.least + at.certificate.offset)
                                  // (1 << at.certificate.steps),
        })

    h2_word = "110" + "10" * 4
    h2_cert = make_transport(len(h2_word), affine_word(h2_word).residue, (h2_word,)).certificate
    base = resolve(h2_cert.least, 0)
    if base.certificate.word != "11010":
        raise AssertionError("sharp h2 boundary source changed")
    sharpness = {"h": 2, "least": h2_cert.least,
                 "whole_word": h2_word, "base_source_word": base.certificate.word,
                 "whole_cylinder_covered_by_base_prefix": h2_word.startswith(base.certificate.word)}

    family = phase_ladder_family((), 3)
    replay = replay_family(family)
    first = replay["tail"]["sources"][0]
    word = "111010"
    attempted = make_transport(max(len(word), replay["original_target"].bit_length()),
                               replay["original_target"], ("1110", "10"))
    negative = {"original_start": replay["original_target"],
                "tail_entry": first["start"], "one_source_endpoint": first["endpoint"],
                "source_descends": first["endpoint"] < first["start"],
                "original_target_closed": first["endpoint"] < replay["original_target"],
                "composite_checker_accepted": check_transport(attempted).accepted}
    if not negative["source_descends"] or negative["original_target_closed"] or negative["composite_checker_accepted"]:
        raise AssertionError("original-target control failed")

    minimum = least_representative_above_tier(3)
    minimum_family = phase_ladder_family(minimum["phase_lengths"], minimum["h"])
    if resolve(minimum["least_input"], 3).selection.status != "coverage_gap":
        raise AssertionError("claimed new minimum was already in S3")
    return {
        "scope": "Uniform sharp theorem plus exact finite bank and parameter audits; not global Collatz coverage.",
        "family_instances": len(examples),
        "bank_audit": bank_exclusion_audit(),
        "examples": examples,
        "sharpness_h2": sharpness,
        "original_target_negative_control": negative,
        "least_family_member": least_representative_above_tier(0),
        "least_family_member_outside_S3": minimum,
        "minimum_new_replay": replay_family(minimum_family),
        "h3_exact_slice": {"all_phase_lists": [list(p) for p in admitted_phase_lists(3)],
                           "total_density": {"numerator": 4681, "denominator": 1 << 28},
                           "increment_beyond_S3_density": {"numerator": 9, "denominator": 1 << 28}},
        "reset_obstructions": [reset_obstruction(j) for j in [1, 2, 3, 10, 100]],
        "limitations": [
            "Minimum tiers are relative to the unchanged frozen selector hierarchy.",
            "The least new input is minimal only in this grammar outside S3, not among all S3 gaps.",
            "Every reset-index input remains outside the raw sharpened grammar.",
            "The S3-preserving wrapper may still handle a raw grammar nonmember by fallback.",
        ],
    }


if __name__ == "__main__":
    result = run()
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"family_instances": result["family_instances"],
                      "least_new_input_outside_S3": result["least_family_member_outside_S3"]["least_input"],
                      "parameter_families_checked_for_minimum": result["least_family_member_outside_S3"]["candidate_families_checked"],
                      "output": str(destination)}, indent=2))
