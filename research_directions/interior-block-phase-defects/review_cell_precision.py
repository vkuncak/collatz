#!/usr/bin/env python3
"""Independent audit of first sharp-interval source-prefix exclusions.

Does not import or call the producer's functions. Maxima use a backward
greedy recursion; endpoints use direct rational trajectory composition.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--certificates", type=Path, required=True)
parser.add_argument("--benchmark", type=Path, required=True)
parser.add_argument("--driver", type=Path, required=True)
args = parser.parse_args()
producer = json.loads(args.certificates.read_text())
shared = json.loads(args.benchmark.read_text())
counts = Counter()


def check(ok, label):
    counts[label] += 1
    if not ok:
        raise AssertionError(label)


def v2(number):
    if number <= 0:
        raise ValueError("positive integer required")
    exponent = 0
    while number % 2 == 0:
        number //= 2
        exponent += 1
    return exponent


def frac(record):
    return Fraction(int(record["numerator"]), int(record["denominator"]))


def rec(value):
    return {"numerator": str(value.numerator), "denominator": str(value.denominator)}


check(producer["driver_sha256"] == sha256(args.driver.read_bytes()).hexdigest(),
      "producer_driver_identity")
check(producer["shared_benchmark_sha256"] == sha256(args.benchmark.read_bytes()).hexdigest(),
      "producer_benchmark_identity")
groups = {group["r"]: group for group in shared["carry_cells"]}
reviews = []
for cert in producer["certificates"]:
    r, p = cert["r"], cert["prefix"]
    L = 2 * 3 ** r + 1
    N = 2 ** L - 1
    numerator_source = 3 ** (L + 2) + (13 if r % 2 == 0 else 29)
    check(numerator_source % 64 == 0, "source_checkpoint_integrality")
    H = numerator_source // 64
    b = v2(H)
    z = H // 2 ** b
    T0 = L + 6 + b
    n = 17 * L // 8
    caps = [(3 ** (L + 2 + j)).bit_length() - 1 - T0 for j in range(n + 1)]
    s = caps[-1]
    Y = int(cert["Y"])
    suffix = cert["fixed_suffix"]
    end, terminal = n - len(suffix), s - sum(suffix)
    check((str(N), str(z), n, s) ==
          (cert["original_target"], cert["normalized_source"], cert["n"], cert["s"]),
          "independent_source_horizon_total")
    check(n <= 3 * L - 2 and 3 ** (L + 2) > 2 ** T0, "report_guard_hypotheses")
    shared_cell = next(cell for cell in groups[r]["cells"] if int(cell["Y"]) == Y)
    check(not suffix or suffix == shared_cell["suffix"], "predeclared_candidate_suffix")
    check(Y >= N and Y % 2 == 1 and Y % 3 != 0, "original_candidate_target")

    # Check the canonical trajectory from the original N, then the actual
    # odd prefix independently of the producer's saved valuation list.
    state = N
    for _ in range(T0):
        state = (3 * state + 1) // 2 if state % 2 else state // 2
        check(state >= N, "canonical_original_target_guard")
    check(state == z, "canonical_checkpoint_identity")
    states, totals, word = [z], [0], []
    for j in range(1, p + 1):
        odd_update = 3 * state + 1
        valuation = v2(odd_update)
        state = odd_update // 2 ** valuation
        states.append(state)
        totals.append(totals[-1] + valuation)
        word.append(valuation)
        check(state > 0 and state % 2 == 1, "actual_prefix_positive_odd")
        if j < p or cert["reason"] != "infeasible_actual_prefix":
            check(state >= N and totals[-1] <= caps[j], "all_actual_original_target_guards")
    check(word == cert["actual_prefix"], "independent_actual_prefix_word")
    check(totals[-1] + 1 == cert["source_bits"], "reported_complete_source_precision")
    check(str(state) == cert["actual_endpoint"], "reported_actual_endpoint")

    # The candidate suffix is an actual integer backward path from Y,
    # not merely a word accepted from the shared benchmark on trust.
    back, reverse_total = Y, 0
    for j, a in enumerate(reversed(suffix), 1):
        value = 2 ** a * back - 1
        check(value % 3 == 0, "suffix_integer_inverse")
        prior = value // 3
        check(prior > 0 and prior % 2 == 1 and v2(3 * prior + 1) == a,
              "suffix_exact_positive_odd_valuation")
        check(prior >= N and back >= N, "suffix_original_target_guard")
        reverse_total += a
        check(s - reverse_total <= caps[n - j], "suffix_original_coefficient_guard")
        back = prior
    if suffix:
        check(str(back) == shared_cell["suffix_start"], "independent_suffix_start")

    def interval(cut):
        low = totals[:cut + 1]
        while len(low) < end:
            low.append(low[-1] + 1)
        low.append(terminal)
        # Work backwards from the terminal position rather than use the
        # producer's direct min(U_i, terminal-end+i) formula.
        high = [None] * (end + 1)
        high[end] = terminal
        for j in range(end - 1, cut, -1):
            high[j] = min(caps[j], high[j + 1] - 1)
        high[:cut + 1] = totals[:cut + 1]
        for a in suffix:
            low.append(low[-1] + a)
            high.append(high[-1] + a)
        endpoints, numerators = [], []
        for positions in (low, high):
            check(len(positions) == n + 1 and positions[-1] == s,
                  "independent_extremal_length_total")
            check(all(positions[j] < positions[j + 1] for j in range(n))
                  and all(positions[j] <= caps[j] for j in range(n + 1)),
                  "independent_extremal_positivity_barriers")
            value = Fraction(z)
            for left, right in zip(positions, positions[1:]):
                value = (3 * value + 1) / (2 ** (right - left))
                check(value > N, "direct_formal_original_target_guard")
            offset_num = value * (2 ** s) - 3 ** n * z
            check(offset_num.denominator == 1, "direct_extremal_numerator_integrality")
            endpoints.append(value - Y)
            numerators.append(offset_num.numerator)
        return endpoints, numerators

    preceding, preceding_numerators = interval(p - 1)
    check(preceding[0] <= 0 <= preceding[1], "preceding_interval_retains_Y")
    check(preceding == list(map(frac, cert["previous_interval_minus_Y"])),
          "reported_preceding_interval_exact")

    cap_bad = totals[-1] > caps[p]
    total_bad = totals[-1] + end - p > terminal
    current = None
    if cert["reason"] == "infeasible_actual_prefix":
        check(cap_bad or total_bad, "independent_infeasibility")
        check(cap_bad == cert["coefficient_barrier_failed"]
              and total_bad == cert["remaining_total_failed"], "reported_infeasibility_type")
        check((states[-1] < N) == cert["actual_endpoint_below_original_target"],
              "reported_original_target_failure")
    else:
        check(not cap_bad and not total_bad, "current_prefix_still_feasible")
        current, current_numerators = interval(p)
        check(preceding[0] <= current[0] <= current[1] <= preceding[1],
              "explicit_interval_nestedness")
        check(current == list(map(frac, cert["interval_minus_Y"])),
              "reported_current_interval_exact")
        check(current_numerators == [int(cert["lower_numerator"]), int(cert["upper_numerator"])],
              "reported_extremal_numerators_from_direct_composition")
        check((cert["reason"] == "upper_loss" and current[1] < 0)
              or (cert["reason"] == "lower_loss" and current[0] > 0),
              "independent_exclusion_sign")
        check(int(cert["required_numerator"]) == 2 ** s * Y - 3 ** n * z,
              "reported_required_numerator")
    reviews.append({"r": r, "Y": str(Y), "suffix_length": len(suffix),
                    "first_prefix": p, "source_bits": totals[-1] + 1,
                    "reason": cert["reason"],
                    "preceding_interval_minus_Y": list(map(rec, preceding)),
                    "current_interval_minus_Y": None if current is None else list(map(rec, current)),
                    "firstness_argument": "The preceding sharp interval retains Y; earlier formal classes contain the preceding class. The present class is either infeasible or its sharp interval excludes Y."})

check(len(reviews) == 12, "all_twelve_certificates_reviewed")
result = {"status": "passed", "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
          "reviewed_driver_sha256": sha256(args.driver.read_bytes()).hexdigest(),
          "reviewed_receipt_sha256": sha256(args.certificates.read_bytes()).hexdigest(),
          "shared_benchmark_sha256": sha256(args.benchmark.read_bytes()).hexdigest(),
          "counts": dict(counts), "total_checks": sum(counts.values()), "certificates": reviews,
          "scope": "First exclusion by these nested sharp interval/feasibility tests starting at prefix16; no claim of optimal source precision or of uniform residual exclusion."}
output = HERE / "cell_precision_independent_review.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": "passed", "certificates": len(reviews),
                  "assertions": sum(counts.values()), "receipt": str(output)}, indent=2))
