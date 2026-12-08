#!/usr/bin/env python3
"""Exact finite source-precision certificates and targeted carry controls."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
P_LENGTH, P_TOTAL = 16, 51
COUNTS: Counter[str] = Counter()
ASSERTIONS = 0


def check(condition: bool, category: str, detail: object = '') -> None:
    global ASSERTIONS
    ASSERTIONS += 1
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, detail))


def valuation2(value: int) -> int:
    assert value > 0
    return (value & -value).bit_length() - 1


def ordered_numerator(word: tuple[int, ...] | list[int]) -> tuple[int, int]:
    numerator = total = 0
    for a in word:
        numerator = 3 * numerator + (1 << total)
        total += a
    return numerator, total


P_NUMERATOR, _ = ordered_numerator(P)


def source_residue(j: int, precision: int) -> int:
    """z_j modulo 2^precision; never forms L or the full source."""
    assert j >= 0 and precision >= 1
    r = 4 + (1 << 54) * j
    inner = pow(3, r, 1 << (precision + 4))
    exponent = (2 * inner + 3) % (1 << (precision + 5))
    remainder = (pow(3, exponent, 1 << (precision + 7)) + 13) % (1 << (precision + 7))
    assert remainder % 128 == 0
    return remainder // 128


def checkpoint_residue(j: int, budget: int) -> int:
    z = source_residue(j, P_TOTAL + budget + 1)
    numerator = 3 ** P_LENGTH * z + P_NUMERATOR
    assert numerator % (1 << P_TOTAL) == 0
    return (numerator >> P_TOTAL) % (1 << (budget + 1))


def decode_residue(x: int, budget: int) -> dict[str, object]:
    assert budget >= 0
    bits = budget + 1
    value = x % (1 << bits)
    assert value & 1
    word: list[int] = []
    total = 0
    carry_numerator = 0
    while True:
        raw = 3 * value + 1
        residue = raw % (1 << bits)
        if residue == 0:
            break
        a = valuation2(residue)
        assert 1 <= a < bits
        word.append(a)
        total += a
        carry_numerator = 3 * carry_numerator + (1 << total)
        bits -= a
        value = (raw >> a) % (1 << bits)
        assert value & 1 and bits == budget + 1 - total
    coefficient = Q(carry_numerator, 3 ** (len(word) + 1))
    return {'word': tuple(word), 'total': total, 'length': len(word),
            'next_valuation_min': bits, 'terminal_residue': value,
            'coefficient': coefficient}


def decode_source(j: int, budget: int) -> dict[str, object]:
    return decode_residue(checkpoint_residue(j, budget), budget)


def stopping_inverse(word: tuple[int, ...], budget: int) -> int:
    numerator, total = ordered_numerator(word)
    assert total <= budget
    terminal_modulus = 1 << (budget + 1 - total)
    terminal = -pow(3, -1, terminal_modulus) % terminal_modulus
    modulus = 1 << (budget + 1)
    return (((1 << total) * terminal - numerator)
            * pow(3 ** len(word), -1, modulus)) % modulus


def inverse_parameter(x: int, budget: int) -> int:
    candidate = 0
    for bits in range(1, budget + 1):
        modulus = 1 << (bits + 1)
        if checkpoint_residue(candidate, bits) != x % modulus:
            candidate += 1 << (bits - 1)
        assert checkpoint_residue(candidate, bits) == x % modulus
    return candidate


def budget_coefficient(budget: int, length: int) -> Q:
    if length == 0:
        return Q(0)
    assert 1 <= length <= budget
    return Q(1 << (budget - length + 1), 3) * (1 - Q(2, 3) ** length)


def compositions(total: int):
    if total == 0:
        yield ()
    else:
        for first in range(1, total + 1):
            for suffix in compositions(total - first):
                yield (first,) + suffix


def coefficient_from_word(word: tuple[int, ...]) -> Q:
    total, result = 0, Q(0)
    for h, a in enumerate(word, 1):
        total += a
        result += Q(1 << total, 3 ** (h + 1))
    return result


def certificate(j: int, budget: int) -> dict[str, object]:
    record = decode_source(j, budget)
    coefficient = record['coefficient']
    assert isinstance(coefficient, Q)
    return {
        'j': str(j), 'r': str(4 + (1 << 54) * j),
        'relative_valuation_budget': budget,
        'source_precision_bits': P_TOTAL + budget + 1,
        'completed_valuations_after_P': record['word'],
        'completed_length': record['length'],
        'completed_relative_total': record['total'],
        'next_checkpoint_index': P_LENGTH + record['length'] + 1,
        'next_valuation_lower_bound': record['next_valuation_min'],
        'carry_scaling': 'e_(p+ell+1)-e_(p+1) = coefficient / Gamma_p',
        'coefficient_numerator': str(coefficient.numerator),
        'coefficient_denominator': str(coefficient.denominator),
        'scope': 'Exact actual prefix from a finite source residue; next exact valuation and full-cut carry are not asserted.',
    }


def constant_controls() -> None:
    check(len(P) == 16 and sum(P) == 51, 'prefix_metadata')
    check(3 ** 5 < 2 ** 8 and 3 ** 2 > 2 ** 3, 'integer_power_inputs')
    check(3 ** 53 > 2 ** 84, 'integer_power_inputs')
    check(all(Q(1, 2) * (1 - Q(2, 3) ** (h + 1)) / (1 - Q(2, 3) ** h)
              <= Q(5, 6) for h in range(1, 65)), 'stopped_bound_monotonicity')
    check(Q(3, 4) - Q(2500, 36341) == Q(99023, 145364), 'tail_precision_constant')
    first_r = 4 + (1 << 54)
    bits = (6 * 10**16 * (first_r + 1)).bit_length()
    window = ((84 * first_r) // 53 - 6) // bits
    check(bits == 110 and window == 259555656054285, 'first_nonbase_integer_window')
    check(((84 * 4) // 53 - 6) // (6 * 10**16 * 5).bit_length() == 0,
          'empty_base_window')
    for L in (163, 487, 1459, 3501, 13123):
        up = (3 ** (L + 18)).bit_length() - 1 - L - 7
        delta = up - P_TOTAL
        m = 17 * L // 8 - P_LENGTH
        d = 3 * m // 4
        check(delta >= 49 and delta + 1 < d, 'stopping_horizon_controls', L)
        check(Q(up) > Q(L, 2) + 19, 'barrier_window_separation', L)
        check(Q(delta) < Q(3 * L, 5) - Q(146, 5), 'barrier_budget_majorant', L)
    for m in (64, 65, 2592, 2593, 10000):
        d = 3 * m // 4
        threshold = d - ((2500 * m - 30000) // 36341)
        beta = Q(36341, 50000)
        check(beta * (d - threshold) + Q(3, 5) <= Q(m, 20),
              'tail_certificate_integer_threshold', m)
        check(beta * (d - threshold + 1) + Q(3, 5) > Q(m, 20),
              'tail_certificate_integer_threshold', m)


def budget_controls() -> int:
    words_tested = 0
    for budget in range(0, 9):
        maxima = {0: Q(0)}
        for total in range(budget + 1):
            for word in compositions(total):
                length = len(word)
                value = coefficient_from_word(word)
                maxima[length] = max(maxima.get(length, Q(0)), value)
                check(value <= budget_coefficient(budget, length), 'positive_budget_word_controls', (budget, word))
                words_tested += 1
        check(all(maxima[length] == budget_coefficient(budget, length)
                  for length in range(budget + 1)), 'sharp_budget_maxima', budget)
        check(all(coefficient_from_word((budget - length + 1,) + (1,) * (length - 1))
                  == budget_coefficient(budget, length)
                  for length in range(1, budget + 1)), 'attaining_words', budget)
    return words_tested


def complete_period_controls() -> int:
    records = 0
    for budget in range(0, 9):
        words = []
        lengths: Counter[int] = Counter()
        inverses_ok = True
        carries_ok = True
        for j in range(1 << budget):
            x = checkpoint_residue(j, budget)
            record = decode_residue(x, budget)
            word = record['word']
            words.append(word)
            lengths[len(word)] += 1
            inverses_ok &= stopping_inverse(word, budget) == x
            carries_ok &= record['coefficient'] == coefficient_from_word(word)
            records += 1
        check(len(set(words)) == 1 << budget, 'complete_source_period_bijections', budget)
        check(lengths == Counter({h: comb(budget, h) for h in range(budget + 1)}),
              'stopping_length_distributions', budget)
        check(inverses_ok, 'exact_stopping_word_inverses', budget)
        check(carries_ok, 'exact_decoded_carry_coefficients', budget)
    return records


def precision_controls() -> list[dict[str, object]]:
    summaries = []
    for j in (0, 1, 2, 17, 255):
        for budget in (0, 1, 2, 7, 16, 64, 128):
            record = decode_source(j, budget)
            more = decode_source(j, 2 * budget + 32)
            word, ell = record['word'], record['length']
            check(more['word'][:ell] == word, 'larger_precision_prefix_agreement', (j, budget))
            check(len(more['word']) > ell, 'next_valuation_control_available', (j, budget))
            check(more['word'][ell] >= record['next_valuation_min'],
                  'exact_precision_exhaustion', (j, budget))
            check(record['total'] <= budget < record['total'] + more['word'][ell],
                  'stopping_budget_location', (j, budget))
            check(record['terminal_residue'] & 1, 'terminal_oddness', (j, budget))
            check(record['coefficient'] <= budget_coefficient(budget, ell),
                  'actual_finite_prefix_upper_bounds', (j, budget))
            summaries.append({'j': j, 'budget': budget, 'length': ell,
                              'total': record['total'], 'next_valuation_min': record['next_valuation_min']})
    for j, budget in ((0, 16), (1, 16), (17, 32), (255, 32)):
        residue = inverse_parameter(checkpoint_residue(j, budget), budget)
        check(residue == j, 'ordinary_parameter_inverse_bits', (j, budget))
        check(residue >> j.bit_length() == 0, 'zero_high_parameter_bits', (j, budget))
    for budget, upper in ((0, 0), (3, 5), (3, 37), (8, 17)):
        counts = Counter(j % (1 << budget) for j in range(upper + 1))
        check(all(counts[residue] == max(0, 1 + (upper - residue) // (1 << budget))
                  for residue in range(1 << budget)), 'finite_parameter_range_pruning', (budget, upper))
    check(decode_residue(1, 2)['word'] == (2,) and decode_residue(5, 2)['word'] == (),
          'missing_terminal_bit_negative_control')
    check(1 % 4 == 5 % 4 and valuation2(4) == 2 and valuation2(16) == 4,
          'missing_terminal_bit_negative_control')
    return summaries


def base_stopping_control() -> dict[str, object]:
    L, r = 163, 4
    z = (3 ** (L + 2) + 13) // 128
    for precision in (1, 8, 52, 64, 128, 300):
        check(source_residue(0, precision) == z % (1 << precision), 'base_modular_oracle', precision)
    up = (3 ** (L + 18)).bit_length() - 1 - L - 7
    delta = up - P_TOTAL
    record = decode_source(0, delta)
    y, total, word = z, 0, []
    e_at: dict[int, Q] = {}
    index = 0
    while total <= up:
        a = valuation2(3 * y + 1)
        y = (3 * y + 1) >> a
        total += a
        word.append(a)
        index += 1
        if index == P_LENGTH + 1 or total > up:
            gamma = Q(3 ** (L + index + 2), 1 << (L + 7 + total))
            e_at[index] = Q(y, 1) / gamma - (1 << L)
    tau = index
    check(tuple(word[:P_LENGTH]) == P, 'actual_base_prefix')
    check(tuple(word[P_LENGTH:-1]) == record['word'] and tau == P_LENGTH + record['length'] + 1,
          'actual_base_stopping_index')
    check(total > up and total - word[-1] <= up, 'actual_base_stopping_total')
    gamma_p = Q(3 ** (L + 18), 1 << (L + 7 + P_TOTAL))
    actual_carry = e_at[tau] - e_at[P_LENGTH + 1]
    check(actual_carry == record['coefficient'] / gamma_p, 'actual_base_exact_stopped_carry')
    fp = Q(1 << (L + 7 + up), 3 ** (L + 18))
    ell = record['length']
    bound = fp * Q(1, 1 << max(0, ell - 1)) / 3 * (1 - Q(2, 3) ** ell)
    check(0 <= actual_carry <= bound < Q(1, 9), 'actual_base_stopped_upper_bound')
    return {'r': r, 'L': L, 'U_p': up, 'relative_budget': delta,
            'completed_length': ell, 'tau': tau, 'S_tau': total,
            'next_valuation': word[-1],
            'stopped_carry_numerator': str(actual_carry.numerator),
            'stopped_carry_denominator': str(actual_carry.denominator)}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--decode-j', type=int)
    parser.add_argument('--budget', type=int, default=128)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.decode_j is not None:
        if args.decode_j < 0 or args.budget < 0:
            parser.error('parameter and budget must be nonnegative integers')
        value = certificate(args.decode_j, args.budget)
        rendered = json.dumps(value, indent=2) + '\n'
        if args.output:
            args.output.write_text(rendered)
        else:
            print(rendered, end='')
        return
    constant_controls()
    budget_words = budget_controls()
    period_records = complete_period_controls()
    precision_records = precision_controls()
    base_record = base_stopping_control()
    dependencies = [
        HERE / 'PRECISION_STOPPED_CARRY.md', HERE / 'report_fragment.tex', Path(__file__).resolve(),
        HERE / 'DYNAMICS_REVIEW.md',
        ROOT / 'research_directions/source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md',
        ROOT / 'research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md',
        ROOT / 'research_directions/source-occupation-2026-12-08/source/SOURCE_TIME_AND_SHALLOW_ENTRY.md',
        ROOT / 'research_directions/source-carry-upper-bound-2026-12-08/dynamics/ACTUAL_EARLY_CARRY_UPPER_BOUND.md',
    ]
    for path in dependencies:
        check(b'\x0c' not in path.read_bytes(), 'source_text_controls', str(path.relative_to(ROOT)))
    receipt = {
        'status': 'passed', 'assertions': ASSERTIONS, 'categories': dict(sorted(COUNTS.items())),
        'baseline': 'd0f5c28f4d1c4d38492347faa4603fc5eb983255',
        'controls': {'budget_words': budget_words, 'complete_period_records': period_records,
                     'cross_precision_records': precision_records, 'actual_base_stop': base_record},
        'sha256': {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
        'scope': ['Exact finite source residues and actual base replay.',
                  'Nonbase controls use modular residues only, not materialized full sources.',
                  'No nonbase adaptive U_p-sized residue or full-cut carry was computed.',
                  'The uniform stopped-carry bound is proved in the note; no missing full-cut bound is asserted.'],
    }
    destination = args.output or HERE / 'validation.json'
    destination.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': ASSERTIONS,
                      'budget_words': budget_words, 'period_records': period_records,
                      'cross_precision_pairs': len(precision_records),
                      'base_tau': base_record['tau'], 'receipt': str(destination.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
