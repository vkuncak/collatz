#!/usr/bin/env python3
"""Exact local formal controls; no prescribed nonbase orbit is constructed."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PARENT = "29954f07112df5041d64955940ec773968b32b8e"
COUNTS = Counter()


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError(category)


def floor_log2_q(value):
    k = value.numerator.bit_length()-value.denominator.bit_length()
    if k >= 0:
        if value.numerator < value.denominator << k:
            k -= 1
    elif value.numerator << -k < value.denominator:
        k -= 1
    return k


def rise(phase, length):
    return [floor_log2_q(phase*3**h) for h in range(length+1)]


def compositions(total, length):
    if length == 0:
        if total == 0:
            yield ()
        return
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total-length+2):
        for rest in compositions(total-first, length-1):
            yield (first,)+rest


def envelope(length):
    H = (3**length).bit_length()
    values = set()
    for total in range(0 if length == 1 else length-1, 7):
        for prefix in compositions(total, length-1):
            for last in range(1, 6+H-total+1):
                values.add(prefix+(last,))
    return values


def stopped_words(entry, u, length, prefix=(), total=0):
    """Direct crossing/guard oracle; does not call the envelope formula."""
    if len(prefix) == length-1:
        for last in range(max(1, entry-total+1),
                          entry+u[length]-total+1):
            yield prefix+(last,)
        return
    for next_value in range(1, entry-total+1):
        yield from stopped_words(entry, u, length,
                                 prefix+(next_value,), total+next_value)


def grammar_controls():
    counts = {}
    witnesses = 0
    phase_cuts = sorted(F(1 << (3**h).bit_length(), 3**h)
                        for h in range(1, 5))
    boundary = [F(1)]+phase_cuts+[F(2)]
    phases = [F(1)]+phase_cuts+[(a+b)/2 for a, b in
                                       zip(boundary, boundary[1:])]
    expected = (8, 39, 95, 155)
    for length in range(1, 5):
        H = (3**length).bit_length()
        check(H == (2, 4, 5, 7)[length-1], "exact_ceiling_values")
        direct = set()
        for phase in phases:
            u = rise(phase, length)
            for entry in range(7):
                for word in stopped_words(entry, u, length):
                    direct.add(word)
                    partial = [0]
                    for value in word:
                        partial.append(partial[-1]+value)
                    slack = [entry+u[h]-partial[h]
                             for h in range(length+1)]
                    check(all(v <= entry for v in partial[:-1])
                          and partial[-1] > entry, "static_barrier_stop")
                    check(min(slack) >= 0, "all_local_guards")
                    check(slack[-1] <= H-1 <= 6, "next_anchor_bound")
                    check(max(slack[:-1]) <= 8, "internal_slack_bound")
                    check(partial[-2] <= 6 and partial[-1] <= 6+H,
                          "valuation_total_bounds")
                    check(word[-1] <= 10, "crossing_bound")
                    witnesses += 1
        words = envelope(length)
        check(direct == words, "independent_envelope_equality")
        check(len(words) == expected[length-1], "exact_vocabulary_count")
        formula = (8 if length == 1 else
                   sum(comb(s-1, length-2)*(6+H-s)
                       for s in range(length-1, 7)))
        check(formula == len(words), "composition_count")
        # Constructive sufficiency at a phase attaining the ceiling.
        phase = (F(1 << H, 3**length)+2)/2
        u = rise(phase, length)
        check(u[-1] == H, "ceiling_attaining_phase")
        for word in words:
            total = sum(word)
            internal = total-word[-1]
            entry = min(6, total-1)
            check(internal <= entry < total <= entry+u[-1],
                  "constructive_envelope_witness")
        counts[str(length)] = len(words)
    check(sum(counts.values()) == 297, "total_vocabulary")
    # The next-anchor conclusion also applies to arbitrarily deeper entries.
    for entry in (7, 20, 100, 1000):
        for length in range(1, 5):
            H = (3**length).bit_length()
            phase = (F(1 << H, 3**length)+2)/2
            u = rise(phase, length)
            prefix = (1,)*(length-1)
            for overshoot in range(1, H+1):
                last = entry+overshoot-sum(prefix)
                check(last >= 1 and sum(prefix) <= entry,
                      "deep_first_block")
                next_entry = entry+u[-1]-(sum(prefix)+last)
                check(0 <= next_entry <= H-1 <= 6, "deep_first_block")
    # Guarded internal visits do not bound the unguarded crossing.
    entry, length, word = 6, 4, (1, 1, 1, 100)
    u = rise(F(3, 2), length)
    totals = [0, 1, 2, 3, 103]
    check(all(entry+u[i]-totals[i] >= 0 for i in range(length)),
          "unguarded_crossing_negative_control")
    check(totals[-1] > entry and entry+u[-1]-totals[-1] < 0,
          "unguarded_crossing_negative_control")
    check(word not in envelope(length) and word[-1] > 10,
          "unguarded_crossing_negative_control")
    return {"word_counts_by_length": counts, "total_words": 297,
            "exact_phase_count": len(phases),
            "guarded_local_word_occurrences": witnesses,
            "scope": "Formal free-entry/free-phase envelope, not source realization."}


def capacity_controls():
    records = 0
    for phase in (F(1), F(9, 8), F(3, 2), F(31, 16)):
        for h in list(range(1, 9))+[16]:
            barrier_rise = rise(phase, h)[-1]
            ceil_h = (3**h).bit_length()
            check(barrier_rise <= ceil_h, "future_barrier_rise")
            for initial in range(9):
                for final in range(9):
                    v = barrier_rise+initial-final
                    if v < h:
                        continue
                    check(v <= ceil_h+8, "future_total_bound")
                    for k in (0, 1, 4, 8):
                        modulus = 3**k * (1 << (v+1))
                        check(modulus < 1024*3**(k+h), "two_sided_modulus")
                        records += 1
    for k in range(9):
        check(2*3**k < 1024*3**k, "empty_future_modulus")
    for L in (163, 164, 200, 900, 3500):
        m = 17*L//8-16
        width = 1 << L
        check(m < 3*L, "horizon_bound")
        check(29*width > 3072*3**8*L, "short_window_impossibility")
        check(F(width, 1024*3**8) > F(m, 29),
              "short_window_impossibility")
        for k in range(9):
            for h in range(9-k):
                v = (3**h).bit_length()+8 if h else 0
                modulus = 3**k * (1 << (v+1))
                capacity = (width+modulus-1)//modulus
                check(capacity > F(width, 1024*3**(k+h)),
                      "uniform_ceiling_capacity")
                check(capacity > F(m, 29), "uniform_ceiling_capacity")
    for L in range(163, 1025):
        check(F(2*(L), L+1) > 1, "uniform_height_monotonicity")
    return {"formal_endpoint_modulus_cases": records,
            "short_window_sum_maximum": 8,
            "scope": "Bounds a specified ceiling-capacity expression, not actual occupancy."}


def main():
    grammar = grammar_controls()
    capacity = capacity_controls()
    paths = [
        HERE/"SHORT_CLUSTER_GRAMMAR_AND_CAPACITY.md",
        HERE/"report_fragment.tex", Path(__file__).resolve(),
        ROOT/"research_directions/changing-slack-renewals-2026-12-08/arithmetic/SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md",
        ROOT/"research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md",
    ]
    record = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "parent_research_snapshot": PARENT,
        "assertions": sum(COUNTS.values()), "categories": dict(COUNTS),
        "grammar_controls": grammar, "capacity_controls": capacity,
        "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                   for p in paths},
        "scope": {"old_unpublished_receipt_reused": False,
                  "formal_local_words_claimed_actual": False,
                  "actual_occupancy_lower_bound_claimed": False,
                  "source_count_proved": False,
                  "nonbase_prescribed_source_materialized": False,
                  "historical_suites_or_lean_replayed": False}}
    (HERE/"validation.json").write_text(json.dumps(record, indent=2)+"\n")
    print(json.dumps({"status": "passed", "assertions": record["assertions"],
                      "categories": dict(COUNTS), "word_counts": grammar["word_counts_by_length"]},
                     indent=2))


if __name__ == "__main__":
    main()
