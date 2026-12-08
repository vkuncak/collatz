#!/usr/bin/env python3
"""Compare independently generated carry cells and audit source precision."""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--benchmark", type=Path, required=True)
parser.add_argument("--receipt", type=Path, default=HERE / "interior_blocks_receipt.json")
args = parser.parse_args()
shared = json.loads(args.benchmark.read_text())
own = json.loads(args.receipt.read_text())
counts = Counter()


def check(ok, kind):
    counts[kind] += 1
    if not ok:
        raise AssertionError(kind)


def frac(record):
    return Fraction(int(record["numerator"]), int(record["denominator"]))


def v2(value):
    value = abs(value)
    return None if not value else (value & -value).bit_length() - 1


source_table = {row["r"]: row for row in own["sources"]}
comparisons = []
for group in shared["carry_cells"]:
    r = group["r"]
    row = source_table[r]
    for left, right in [
        (int(row["N"]), int(group["original_target"])),
        (int(row["z"]), int(group["normalized_source"])),
        (row["n"], group["n"]), (row["s"], group["critical_total"]),
        (row["p"], len(group["prefix"])), (row["t"], group["prefix_total"]),
        (row["prefix"], group["prefix"]),
        (row["complete_prefix_bits"], group["full_prefix_source_bits"]),
        (row["k"], group["suffix_depth"]),
        (frac(row["Lambda"]), frac(group["Lambda"])),
        (frac(row["Gamma"]), frac(group["Gamma"])),
        (frac(row["A"]), frac(group["upper_normalized_offset"])),
        (frac(row["W"]) / 3, frac(group["central_band_width"])),
        (list(map(frac, row["central_band"])), list(map(frac, group["central_band_endpoints"]))),
        (row["central_count"], group["eligible_central_endpoints"]),
        (row["selected_Y"], [cell["Y"] for cell in group["cells"]]),
    ]:
        check(left == right, "common_parameter_and_cell_equality")
    x = int(row["z"])
    for a in row["prefix"]:
        check(v2(3 * x + 1) == a, "prefix_replay")
        x = (3 * x + 1) >> a
    check(x == int(group["prefix_endpoint"]), "common_prefix_endpoint")
    for cell in group["cells"]:
        matches = [control for control in own["controls"]
                   if control["r"] == r and control["Y"] == cell["Y"]]
        check(bool(matches), "every_shared_cell_has_controls")
        for control in matches:
            check(control["suffix"] == cell["suffix"], "common_candidate_suffix")
            check(control["exact_backward_source"] == cell["suffix_start"],
                  "common_suffix_source")
            middle_length = row["n"] - row["p"] - row["k"]
            middle_total = row["s"] - row["t"] - sum(control["suffix"])
            needed = ((1 << middle_total) * int(control["exact_backward_source"])
                      - 3 ** middle_length * x)
            check(middle_length == cell["middle_length"]
                  and middle_total == cell["middle_total"]
                  and needed == int(cell["required_middle_numerator"]),
                  "common_exact_middle_length_total_and_numerator")
            check(int(cell["middle_lower"]) <= needed <= int(cell["middle_upper"]),
                  "shared_middle_interval_nonexclusion")
        comparisons.append({"r": r, "Y": cell["Y"],
                            "controls_compared": len(matches),
                            "middle_numerator_verified": True})

precision_rows = []
for control in own["controls"]:
    source = source_table[control["r"]]
    z = int(source["z"])
    modulus = 1 << (source["s"] + 1)
    inverse = pow(3 ** source["n"], -1, modulus)
    for sample in control["samples"]:
        representative = (((1 << source["s"]) - int(sample["B"])) * inverse) % modulus
        e_inverse = v2((representative - z) % modulus)
        state, total, e_replay = z, 0, None
        for a_formal in sample["word"]:
            a_actual = v2(3 * state + 1)
            if a_actual != a_formal:
                e_replay = total + min(a_actual, a_formal)
                break
            total += a_actual
            state = (3 * state + 1) >> a_actual
        check(e_inverse == e_replay == sample["source_bits_matched"],
              "independent_inverse_and_forward_precision")
        check(e_replay is not None and source["complete_prefix_bits"] <= e_replay < source["s"] + 1,
              "formal_status_and_retained_prefix")
        precision_rows.append({"r": control["r"], "J": control["J"],
                               "modulus": control["modulus"], "sample": sample["name"],
                               "source_bits_matched": e_replay})

result = {"status": "passed", "counts": dict(counts),
          "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
          "shared_benchmark_sha256": sha256(args.benchmark.read_bytes()).hexdigest(),
          "construction_receipt_sha256": sha256(args.receipt.read_bytes()).hexdigest(),
          "cell_comparisons": comparisons, "independent_source_precision": precision_rows}
output = HERE / "shared_benchmark_comparison.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": "passed", "assertions": sum(counts.values()),
                  "cells_compared": len(comparisons), "sample_precisions_checked": len(precision_rows),
                  "receipt": str(output)}, indent=2))
