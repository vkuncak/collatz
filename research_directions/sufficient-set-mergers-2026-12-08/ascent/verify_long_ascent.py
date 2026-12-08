#!/usr/bin/env python3
"""Exact finite controls for the long-ascent sample; not an asymptotic proof."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import comb
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "AGENTS.md").is_file())
COUNTS = Counter()


def check(value, category):
    assert value, category
    COUNTS[category] += 1


def step(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2


def parity_control():
    for b in range(1, 11):
        words = {}
        for n in range(1 << b, 1 << (b + 1)):
            y = n
            word = []
            for _ in range(b):
                word.append(y & 1)
                y = step(y)
            words[n] = tuple(word)
        check(len(set(words.values())) == 1 << b, "parity_bijection")
        for h in range(b + 1):
            sample = [n for n in words if (n + 1) % (1 << h) == 0]
            count = 1 << (b - h)
            check(len(sample) == count, "sample_size")
            check(sample == [(a << h) - 1 for a in range(count + 1, 2 * count + 1)],
                  "sample_endpoints")
            check(all(words[n][:h] == (1,) * h for n in sample), "forced_odd_prefix")
            for t in range(h, b + 1):
                hist = Counter(sum(words[n][:t]) for n in sample)
                expect = {h + k: comb(t - h, k) * (1 << (b - t))
                          for k in range(t - h + 1)}
                check(dict(hist) == expect, "conditional_binomial_counts")
            for a in (count + 1, 2 * count):
                y = (a << h) - 1
                for _ in range(h):
                    y = step(y)
                check(y == 3 ** h * a - 1, "exact_initial_ascent")


def pilot_control():
    expected = {
        18: (4096, 2224, 699),
        24: (65536, 36825, 9518),
        30: (1048576, 652148, 146413),
    }
    rows = []
    for b, expectation in expected.items():
        h = b // 3
        count = 1 << (b - h)
        missed_b = missed_2b = 0
        for a in range(count + 1, 2 * count + 1):
            n = (a << h) - 1
            y = n
            first = None
            for t in range(1, 2 * b + 1):
                y = step(y)
                if y < n:
                    first = t
                    break
            missed_b += first is None or first > b
            missed_2b += first is None
        check((count, missed_b, missed_2b) == expectation, "exhaustive_deadline_calibration")
        rows.append({"b": b, "h": h, "inputs": count,
                     "misses_b": missed_b, "misses_2b": missed_2b})
    return rows


def main():
    parity_control()
    # Exact integer witnesses for the logarithmic inequalities in the proofs.
    check(3 ** 7 < 2 ** 12, "positive_descent_margin")
    check(3 ** 2 > 2 ** 3, "kappa_exceeds_three_halves")
    check(3 ** 18 < 2 ** 29, "epsilon_one_tenth_suffices")
    rows = pilot_control()
    inputs = [HERE / "LONG_ASCENT_TRANSFER.md", Path(__file__).resolve(),
              HERE / "report_fragment.tex"]
    result = {
        "status": "passed", "date": "2026-12-08",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "samples": rows,
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in inputs},
        "scope": {
            "ordinary_proofs_separate_from_finite_controls": True,
            "conditional_binomial_window_exact": True,
            "fixed_translate_exception_bound_proved": True,
            "uniform_growth_exponent_obstruction_proved": True,
            "user_b18_b24_calibrations_reproduced": True,
            "relative_descent_by_2b_proved": False,
            "full_inselmann_preprint_audited": False,
            "ambient_density_claimed_relative_without_bound": False,
        },
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": result["assertions"],
                      "samples": rows, "bindings": len(inputs)}))


if __name__ == "__main__":
    main()
