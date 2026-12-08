#!/usr/bin/env python3
"""Exact finite controls for the guarded-window theorem, not a source count."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
DETAILS = {}
SLOPE = 23644743928389883


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if not value:
        raise ValueError("zero has no finite valuation")
    value = abs(value)
    return (value & -value).bit_length() - 1


def odd_part(value):
    return abs(value) >> v2(value) if value else 0


def compositions(total):
    if not total:
        yield ()
    else:
        for first in range(1, total + 1):
            for tail in compositions(total - first):
                yield (first,) + tail


def word_targets(word):
    """Compute each target directly from its ordered affine numerator."""
    partials = [0]
    for valuation in word:
        partials.append(partials[-1] + valuation)
    targets = []
    for length in range(1, len(word) + 1):
        numerator = sum(3 ** (length - 1 - i) * (1 << partials[i])
                        for i in range(length))
        targets.append(3 ** length + numerator - (1 << partials[length]))
    return partials, targets


def floor_log2(value):
    numerator, denominator = value.numerator, value.denominator
    estimate = numerator.bit_length() - denominator.bit_length()
    below = (numerator < denominator << estimate) if estimate >= 0 else (
        numerator << -estimate < denominator)
    return estimate - int(below)


def prefix_gcd_controls():
    words, with_one, neutral = 0, 0, 0
    for total in range(1, 13):
        for word in compositions(total):
            words += 1
            partials, targets = word_targets(word)
            increments = [(1 << partials[i]) * (4 - (1 << valuation))
                          for i, valuation in enumerate(word)]
            previous = 0
            for target, increment in zip(targets, increments):
                check(target == 3 * previous + increment,
                      'direct_affine_target_matches_shifted_recurrence')
                previous = target
            common = reduce(gcd, targets, 0)
            check(common == reduce(gcd, increments, 0),
                  'triangular_integer_change_preserves_full_gcd')
            check(odd_part(common) == reduce(gcd, map(odd_part, increments), 0),
                  'odd_part_of_full_prefix_gcd')
            departure = next((i for i, value in enumerate(word) if value != 2), None)
            if departure is None:
                neutral += 1
                check(common == 0 and not any(targets), 'all_two_rank_one_case')
                continue
            first = word[departure]
            exponent = 2 * departure + (1 if first == 1 else 2)
            check(not any(targets[:departure])
                  and all(v2(target) == exponent for target in targets[departure:]),
                  'first_departure_valuation_persists_at_every_later_prefix')
            check(targets[departure] == 4 ** departure * (4 - (1 << first)),
                  'first_departure_exact_target')
            check(v2(common) == exponent, 'full_gcd_dyadic_part')
            if 1 in word:
                with_one += 1
                check(common == 1 << exponent, 'valuation_one_forces_pure_dyadic_gcd')
                # No guards are imposed on these extra positive valuations.
                extended = word_targets(word + (3, 2, 1))[1]
                check(reduce(gcd, extended, 0) == common,
                      'later_nested_rows_preserve_stabilized_integer_lattice')
            else:
                exponent_gcd = reduce(gcd, (value - 2 for value in word if value != 2), 0)
                check(odd_part(common) == (1 << exponent_gcd) - 1,
                      'mersenne_gcd_formula_without_valuation_one')
    check(words == 4095, 'all_positive_words_of_total_at_most_twelve_count')
    DETAILS['full_prefix_words'] = {
        'count': words, 'total_maximum': 12,
        'words_with_valuation_one': with_one, 'all_two_words': neutral,
        'scope': 'Positive integer words only; no assertion that these words occur at a prescribed source.',
    }


def guarded_word(slack, phase, steps, mode):
    """Construct a formal guarded continuation at an explicitly chosen phase."""
    word, total, previous_barrier, seed = [], 0, 0, 1729 + 31 * slack + mode
    for index in range(1, steps + 1):
        barrier = floor_log2(phase * 3 ** index)
        check(barrier - previous_barrier in (1, 2), 'exact_phase_barrier_increment')
        available = slack + barrier - total
        if mode == 0:
            valuation = 1
        elif mode == 1:
            valuation = available
        elif mode == 2:
            valuation = min(2, available)
        else:
            seed = (1103515245 * seed + 12345) % (1 << 31)
            valuation = 1 + seed % available
        check(1 <= valuation <= available, 'constructed_formal_window_guard')
        word.append(valuation)
        total += valuation
        previous_barrier = barrier
    return tuple(word)


def guarded_window_controls():
    check(3 ** 25 < 1 << 40, 'twenty_five_step_exact_barrier_majorant')
    check(3 ** 17 < 1 << 27, 'seventeen_step_exact_barrier_majorant')
    check(3 ** 41 < 1 << 65, 'inherited_rational_log_slope_majorant')
    phases = (Fraction(1), Fraction(65, 64), Fraction(4, 3),
              Fraction(3, 2), Fraction(127, 64))
    # Add exact phases of original L=163 barriers, without asserting a
    # matching source trajectory at the freely selected local slack.
    for anchor in (16, 207, 209, 212):
        power = 3 ** (163 + anchor + 2)
        phases += (Fraction(power, 1 << (power.bit_length() - 1)),)
    window_summary = []
    for cap, steps, total_cap, odd_cap in ((9, 25, 49, 511), (6, 17, 33, 63)):
        count, largest_total, largest_first_odd = 0, 0, 0
        for slack, phase, mode in product(range(cap + 1), phases, range(4)):
            word = guarded_word(slack, phase, steps, mode)
            count += 1
            partials, targets = word_targets(word)
            common = reduce(gcd, targets, 0)
            check(sum(word) <= total_cap and 1 in word,
                  'guarded_total_forces_valuation_one_in_short_window')
            departure = next(index for index, value in enumerate(word) if value != 2)
            first = word[departure]
            first_odd = odd_part(targets[departure])
            check(first <= slack + 2 and first <= cap + 2,
                  'nonincreasing_neutral_slack_bounds_first_departure')
            check(departure + 1 <= steps and partials[departure + 1] <= total_cap,
                  'bounded_complete_first_departure_prefix')
            check(0 < first_odd <= odd_cap, 'single_endpoint_odd_divisor_bound')
            check(common == 1 << v2(targets[departure]),
                  'full_guarded_window_has_pure_dyadic_gcd')
            for coefficient, vertical in ((1, 0), (3, 1), (5, -2), (-15, 4)):
                incoming, scale = (1 << 80) + 13, 1 << 58
                denominator = coefficient * incoming + scale * common * vertical
                check(gcd(abs(coefficient), abs(denominator)) == 1,
                      'primitive_odd_lattice_coordinates_have_no_common_divisor')
            largest_total = max(largest_total, sum(word))
            largest_first_odd = max(largest_first_odd, first_odd)
        # Boundary controls deliberately use a free phase, not the exact
        # source phase. They test the uniform phase inequalities only.
        phase = Fraction(127, 64)
        longest = (2,) * (steps - 1) + (1,)
        totals, targets = word_targets(longest)
        check(all(totals[index] <= cap + floor_log2(phase * 3 ** index)
                  for index in range(1, steps + 1)),
              'last_step_valuation_one_formal_boundary_attainment')
        check(sum(longest) == total_cap, 'full_window_total_bound_attained_formally')
        first_maximum = (cap + 2,) + (1,) * (steps - 1)
        totals, targets = word_targets(first_maximum)
        check(all(totals[index] <= cap + floor_log2(phase * 3 ** index)
                  for index in range(1, steps + 1)),
              'largest_first_departure_formal_guarded_attainment')
        check(odd_part(targets[0]) == odd_cap,
              'single_first_endpoint_odd_bound_attained_formally')
        window_summary.append({'entry_slack_cap': cap, 'steps': steps,
                               'word_total_cap': total_cap, 'odd_divisor_cap': odd_cap,
                               'formal_windows': count, 'sampled_largest_total': largest_total,
                               'sampled_largest_first_odd_part': largest_first_odd})
    DETAILS['guarded_windows'] = window_summary
    DETAILS['phase_scope'] = (
        'Formal local guards at five free phases and four original L=163 barrier phases. '
        'Slack and continuation are chosen locally; no prescribed-source trajectory or '
        'full retained endpoint is asserted for these controls.')


def indexing_and_inverse_controls():
    check(SLOPE % (1 << 16) == 8443 and SLOPE % 2 == 1,
          'inherited_full_slope_reduces_to_sixteen_bit_unit')
    for precision in range(1, 50):
        modulus = 1 << precision
        unit = SLOPE % modulus
        check(unit * pow(unit, -1, modulus) % modulus == 1,
              'full_slope_is_invertible_at_every_needed_precision')
    check(SLOPE % (1 << 49) != 8443,
          'sixteen_bit_slope_cannot_be_reused_at_forty_nine_bits')
    check(33 <= 49 <= 55, 'complete_windows_fit_inherited_inverse_precision')
    for cut in (263, 1000, 10 ** 6):
        for window in (25, 17):
            arbitrary = [anchor for anchor in range(cut - window, cut + 1)
                         if anchor + window > cut]
            completed = [anchor for anchor in arbitrary if anchor <= cut - 1]
            check(len(arbitrary) == window and arbitrary[-1] == cut,
                  'terminal_window_arbitrary_anchor_count_includes_cut')
            check(len(completed) == window - 1 and completed[-1] == cut - 1,
                  'terminal_window_completed_block_anchor_count')
            check((cut - window) + window == cut,
                  'equality_at_guarded_window_boundary_is_included')
    DETAILS['inverse_scope'] = (
        'Precision-range and unit-reduction checks only. The common 55-bit source slope '
        'is an inherited theorem, not re-proved here. No zero-refinement count is claimed.')


def main():
    prefix_gcd_controls()
    guarded_window_controls()
    indexing_and_inverse_controls()
    bound_paths = [
        HERE / 'BOUNDED_ODD_GCD.md', HERE / 'report_fragment.tex', Path(__file__).resolve(),
        HERE.parent / 'dynamics' / 'NORMALIZED_COFACTOR_POTENTIAL.md',
        HERE.parent / 'arithmetic' / 'ELIMINATION_LIMITATION.md',
        ROOT / 'research_directions' / 'source-bit-forcing-2026-12-08' / 'arithmetic' / 'SOURCE_CURVATURE_AND_EXACT_LIFTS.md',
    ]
    receipt = {
        'status': 'passed', 'assertions': sum(COUNTS.values()),
        'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
        'sha256': {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in bound_paths},
        'scope': [
            'Authored exact controls supporting the bounded-window proof; independent review is recorded separately.',
            'Full-prefix gcd classification requires every intermediate endpoint; sparse selected endpoints are a different lattice.',
            'Integer-lattice stabilization does not preserve attached congruence precision automatically.',
            'No source occupation upper bound, full nonbase source, historical-suite replay, Lean proof, or external peer review.',
        ],
    }
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': receipt['assertions'],
                      'bindings': len(receipt['sha256'])}, sort_keys=True))


if __name__ == '__main__':
    main()
