#!/usr/bin/env python3
"""Six bounded actual searches, then exact coefficientwise extensions."""

from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COUNTS = Counter()
MAX_STEPS = 5000
TERNARY = 3**18
EXPECTED = {(15, 1): (120, 75, 126, 125), (15, 2): (128, 80, 125, 124),
            (16, 1): (117, 72, 132, 129), (16, 2): (123, 75, 131, 127),
            (53, 1): (397, 249, 354, 352), (53, 2): (460, 290, 353, 353)}


def check(value, category, label):
    if not value:
        raise AssertionError(f"{category}: {label}")
    COUNTS[category] += 1


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def valuation(x, prime):
    assert x > 0
    count = 0
    while x % prime == 0:
        x //= prime
        count += 1
    return count


def affine(word):
    a, c = 1, 0
    for i, bit in enumerate(word):
        if bit == "1":
            a, c = 3 * a, 3 * c + (1 << i)
    return a, c, 1 << len(word)


def crt_source(word, unit):
    a, c, binary = affine(word)
    residue = -c * pow(a, -1, binary) % binary
    ternary_residue = 20 + 3**17 * unit
    source = ternary_residue + TERNARY * ((residue - ternary_residue)
                                         * pow(TERNARY, -1, binary) % binary)
    return source, residue, binary


def orbit20():
    orbit, value, word = {}, 20, ""
    while value not in orbit:
        orbit[value] = (len(word), word)
        word += str(value % 2)
        value = step(value)
    check(list(orbit) == [20, 10, 5, 8, 4, 2, 1] and value == 2,
          "complete_target_orbit20", "preperiod and cycle entry")
    return orbit


def first_event(source, orbit):
    value, word, trace = source, "", [source]
    for clock in range(1, MAX_STEPS + 1):
        word += str(value % 2)
        value = step(value)
        trace.append(value)
        smaller_s = 0 < value < source and value % 27 == 20
        if smaller_s or value in orbit:
            if value in orbit:
                target, (target_clock, target_word) = 20, orbit[value]
                kind = "orbit20_merger"
            else:
                target, target_clock, target_word = value, 0, ""
                kind = "smaller_S_forward_return"
            return {"kind": kind, "clock": clock, "word": word, "trace": trace,
                    "target": target, "target_clock": target_clock,
                    "target_word": target_word, "meeting": value}
    return {"kind": "no_event_within_cap", "clock": MAX_STEPS, "word": word, "trace": trace}


def progression_guard_check(base, period, word, label):
    for i, bit in enumerate(word):
        check(base > 0 and base % 2 == int(bit) and period % 2 == 0,
              "whole_progression_actual_parities", f"{label},time={i}")
        if bit == "1":
            base, period = (3 * base + 1) // 2, 3 * period // 2
        else:
            base, period = base // 2, period // 2
    return base, period


def main():
    orbit = orbit20()
    records = []
    for h in (15, 16, 53):
        required = "111100" * h + "0000011"
        for unit in (1, 2):
            label = f"h={h},unit={unit}"
            x, residue, binary = crt_source(required, unit)
            check(0 < x < TERNARY * binary and gcd(TERNARY, binary) == 1
                  and x % TERNARY == 20 + 3**17 * unit and x % binary == residue,
                  "least_positive_CRT_source", label)
            check(valuation(x - 20, 3) == 17 and ((x - 20) // 3**17) % 3 == unit,
                  "exact_annulus_and_unit", label)
            event = first_event(x, orbit)
            check(event["kind"] != "no_event_within_cap", "bounded_search_finished", label)
            t, word, trace = event["clock"], event["word"], event["trace"]
            y = event["target"]
            check(word.startswith(required) and len(word) == t,
                  "retained_complete_binary_prefix", label)
            for i, value in enumerate(trace[:-1]):
                check(value > 0 and value % 2 == int(word[i]) and step(value) == trace[i + 1],
                      "actual_sample_source_guards", f"{label},time={i}")
            for i, value in enumerate(trace[1:-1], 1):
                check(not (0 < value < x and value % 27 == 20) and value not in orbit,
                      "sample_first_event_minimality", f"{label},time={i}")
            check(all(value > x for value in trace[1:len(required) + 1]),
                  "specified_finite_no_descent_prefix", label)
            check(event["kind"] == "smaller_S_forward_return" and event["target_word"] == ""
                  and event["target_clock"] == 0 and event["meeting"] == y == trace[-1]
                  and 0 < y < x and y % 27 == 20,
                  "observed_one_arm_meeting_and_size", label)
            odd = word.count("1")
            check((t, odd, x.bit_length(), y.bit_length()) == EXPECTED[h, unit],
                  "printed_calibration_table", label)

            a, c, denominator = affine(word)
            source_period, target_period = TERNARY * denominator, 3 ** (18 + odd)
            check(a == 3**odd and a < denominator and a * x + c == denominator * y,
                  "exact_contracting_affine_word", label)
            check(progression_guard_check(x, source_period, word, label) == (y, target_period),
                  "whole_progression_endpoint_identity", label)
            check(0 < y < x and 0 < target_period < source_period
                  and source_period % TERNARY == 0 and target_period % 27 == 0,
                  "whole_progression_same_set_and_strict_size", label)
            check(crt_source(word, unit)[0] == x and x < source_period,
                  "full_recorded_word_CRT_progression", label)

            trace_text = "\n".join(str(value) for value in trace) + "\n"
            records.append({
                "h": h, "ternary_depth": 17, "ternary_unit": unit,
                "source": str(x), "target": str(y), "meeting_point": str(y),
                "source_bit_length": x.bit_length(), "target_bit_length": y.bit_length(),
                "source_clock": t, "target_clock": 0,
                "source_word": word, "target_word": "",
                "source_odd_inputs": odd, "target_odd_inputs": 0,
                "event": event["kind"], "first_event_for_this_least_source_verified": True,
                "earlier_orbit20_meeting_found": False,
                "first_ordinary_descent_clock": next(i for i, value in enumerate(trace) if value < x),
                "maximum_search_clock": MAX_STEPS, "search_cap_reached": False,
                "original_binary_word": required, "original_binary_residue": str(residue),
                "original_binary_modulus": str(binary),
                "original_ternary_residue": str(20 + 3**17 * unit),
                "original_ternary_modulus": str(TERNARY),
                "original_CRT_modulus": str(TERNARY * binary),
                "source_trajectory_sha256": sha256(trace_text.encode()).hexdigest(),
                "source_trajectory_encoding": "decimal states including both endpoints, one per line, final newline",
                "guard_verification": {"exact_v3_x_minus20": 17,
                                       "both_complete_words_actual": True,
                                       "target_in_S_and_strictly_smaller": True,
                                       "specified_prefix_stays_above_source": True},
                "source_affine_word": {"coefficient": str(a), "constant": str(c),
                                       "denominator": str(denominator)},
                "target_affine_word": {"coefficient": "1", "constant": "0", "denominator": "1"},
                "progression_extension": {
                    "proof_status": "coefficientwise_verified_for_all_nonnegative_parameters",
                    "parameter_domain": "integer v >= 0",
                    "source_base": str(x), "source_step": str(source_period),
                    "target_base": str(y), "target_step": str(target_period),
                    "meeting_base": str(y), "meeting_step": str(target_period),
                    "source_clock": t, "target_clock": 0,
                    "source_word": word, "target_word": "",
                    "certified_return_by_this_clock": True,
                    "first_return_on_every_lift_proved": False,
                    "exact_annulus_unit_and_original_binary_prefix_retained": True,
                    "extra_binary_resolution": t - len(required),
                    "fraction_of_original_input_class": f"1/2^{t - len(required)}",
                    "base_and_step_size_inequalities_verified": True,
                },
            })

    inputs = [HERE / "TWO_ARM_ANNULUS_CALIBRATION.md", Path(__file__).resolve(),
              ROOT / "research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md"]
    result = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "sample_count": len(records), "proved_progression_extensions": len(records),
        "max_steps_per_sample": MAX_STEPS,
        "actual_total_source_steps": sum(row["source_clock"] for row in records),
        "all_first_events_are_smaller_S_forward_returns": True,
        "orbit20_first_occurrences": [{"value": str(value), "clock": data[0], "word": data[1]}
                                      for value, data in orbit.items()],
        "scope": {"finite_calibration_only_h_15_16_53": True,
                  "six_proved_infinite_progression_extensions": True,
                  "first_return_claim_only_for_six_least_samples": True,
                  "genuine_two_arm_rule_found": False,
                  "whole_annulus_unit_class_covered": False,
                  "h_uniform_cover_proved": False,
                  "other_smaller_source_orbits_searched": False,
                  "subsequent_convergence_to_one_checked": False},
        "records": records,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in inputs},
    }
    (HERE / "calibration.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "samples": len(records),
                      "assertions": result["assertions"],
                      "actual_total_source_steps": result["actual_total_source_steps"],
                      "source_clocks": [row["source_clock"] for row in records],
                      "proved_progression_extensions": len(records), "bindings": len(inputs)}, indent=2))


if __name__ == "__main__":
    main()
