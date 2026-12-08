#!/usr/bin/env python3
"""Independent controls for endpoint filtering and late-cofactor height.

Finite suffix extrema and constructed cofactor controls are formal.
Only the base prescribed source is materialized for word congruences.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
COUNTS = Counter()


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, COUNTS[category]))


def compositions(total, length=None):
    if length == 0:
        if total == 0:
            yield ()
        return
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    if length is None:
        for count in range(1, total + 1):
            yield from compositions(total, count)
        return
    for first in range(1, total - length + 2):
        for rest in compositions(total - first, length - 1):
            yield (first,) + rest


def offset(word):
    value = total = 0
    for step in word:
        value = 3 * value + (1 << total)
        total += step
    return total, value


def floor_log2(value):
    power = value.numerator.bit_length() - value.denominator.bit_length()
    if power >= 0 and value.numerator < value.denominator << power:
        return power - 1
    if power < 0 and value.numerator << -power < value.denominator:
        return power - 1
    return power


def endpoint_controls():
    for depth in range(3):
        for phase in (F(1), F(4, 3), F(3, 2), F(31, 16)):
            for length in range(1, 6):
                barriers = [depth + floor_log2(phase * 3 ** index)
                            for index in range(length + 1)]
                total = barriers[-1]
                multiplier = F(3 ** length, 1 << total)
                incoming = F(23)
                endpoints = []
                for word in compositions(total, length):
                    cumulative = 0
                    if any(sum(word[:index]) > barriers[index]
                           for index in range(1, length)):
                        continue
                    _, numerator = offset(word)
                    endpoints.append(multiplier * incoming + F(numerator, 1 << total))
                minimum = multiplier * (incoming + 1) - F(1 << length, 1 << total)
                terminal_gamma = (1 << depth) * phase * multiplier
                phase_sum = sum((F(1 << barriers[index], 1 << depth) / (phase * 3 ** index)
                                 for index in range(1, length)), F(0))
                maximum = multiplier * incoming + multiplier / 3 + terminal_gamma * phase_sum / 3
                check(endpoints and min(endpoints) == minimum and max(endpoints) == maximum,
                      'attained_formal_suffix_extrema')
    four = []
    for first in range(1, 5):
        _, numerator = offset((first, 5 - first))
        four.append(F(9 * 23 + numerator, 32))
    check(four == [F(53, 8), F(107, 16), F(109, 16), F(113, 16)],
          'suffix_interval_negative_values')
    check(min(four) < 7 < max(four) and 7 not in four and 7 % 6 == 1,
          'suffix_interval_not_exact_feasibility')


def full_word_controls():
    L, total, cofactor = 163, 0, 13
    source = (3 ** (L + 2) + 13) // 128
    state = source
    for step in P:
        raw = 3 * state + 1
        check(raw % (1 << (step + 1)) == 1 << step, 'base_incoming_word')
        state = raw >> step
        cofactor = 3 * cofactor + (1 << (total + 7))
        total += step
    check(state * (1 << (total + 7)) == 3 ** (L + len(P) + 2) + cofactor,
          'full_source_cofactor_identity')
    for valuation_total in range(1, 9):
        for word in compositions(valuation_total):
            _, numerator = offset(word)
            target = 3 ** len(word) * cofactor + (1 << (total + 7)) * (numerator - (1 << valuation_total))
            source_expression = 3 ** (L + len(P) + len(word) + 2) + target
            checkpoint_expression = 3 ** len(word) * state + numerator - (1 << valuation_total)
            check(source_expression == checkpoint_expression * (1 << (total + 7)),
                  'exact_late_word_target_identity')
            word_condition = checkpoint_expression % (1 << (valuation_total + 1)) == 0
            source_condition = source_expression % (1 << (total + valuation_total + 8)) == 0
            actual = state
            is_actual = True
            for step in word:
                raw = 3 * actual + 1
                if raw % (1 << (step + 1)) != 1 << step:
                    is_actual = False
                    break
                actual = raw >> step
            check(word_condition == source_condition == is_actual,
                  'source_congruence_terminal_oddness_equivalence')


def height_controls():
    # Construct the weaker algebraic hypotheses used by the height proof.
    # These odd cofactors are not asserted to arise from a source prefix.
    words = [word for total in range(1, 9) for word in compositions(total)]
    words.extend((total,) for total in range(9, 17))
    for total in (51, 73, 256):
        scale = 1 << (total + 7)
        for gamma in (F(1), F(3, 2), F(31, 16)):
            boundary = scale * gamma * 2 ** 16
            cofactor = -(-boundary.numerator // boundary.denominator)
            if cofactor % 2 == 0:
                cofactor += 1
            carry = F(cofactor, scale) / gamma
            check(cofactor % 2 == 1 and gamma >= 1 and carry >= 2 ** 16,
                  'formal_height_hypotheses')
            for word in words:
                valuation_total, numerator = offset(word)
                target = 3 ** len(word) * cofactor + scale * (numerator - (1 << valuation_total))
                check(F(target, scale) == 3 ** len(word) * gamma * carry + numerator - (1 << valuation_total),
                      'formal_normalized_height_identity')
                check(target % 2 == 1 and target > (1 << (total + 8)) * carry
                      >= 1 << (total + 24), 'formal_height_lower_bound')
    small_cofactor = (1 << 58) + 1
    low_carry_target = 3 * small_cofactor + (1 << 58) * (1 - (1 << 16))
    check(low_carry_target < 0, 'large_carry_hypothesis_negative_control')
    check(192 * 100304 == 19258368, 'charge_carry_constant')
    for phase in (F(501, 1000), F(2, 3), F(999, 1000)):
        for level in range(6):
            check(phase / (3 * 2 ** level) > F(1, 192), 'charged_terminal_carry_bound')
    product = 2 ** 16 * 192 * 100304
    check(product == 1262116405248, 'height_threshold_product')
    check(2100 * 601007860 - 100304 - product == 448 > 0, 'height_threshold_margin')
    check(17 * (2 * 3 ** 18 + 1) // 8 - 16 == 1646537064 > 601007860,
          'nonbase_height_size_comparison')
    check(23644743928389883 % (1 << 16) == 8443, 'sixteen_bit_source_slope')


def main():
    endpoint_controls()
    full_word_controls()
    height_controls()
    result = {
        'status': 'passed', 'reviewer': 'parallel_source_strategy_workstream',
        'assertions': sum(COUNTS.values()), 'categories': dict(sorted(COUNTS.items())),
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': [
            'Independent finite controls supporting an ordinary proof review.',
            'Only the base source is materialized for full-word congruence checks.',
            'Suffix extrema and constructed cofactor examples are formal, not prescribed-source prefixes.',
            'The height controls do not prove any shallow-source charge bound.',
            'No historical suite, nonbase full trajectory, Lean replay, or external peer review.'
        ]
    }
    (HERE / 'arithmetic_controls.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': result['assertions']}, sort_keys=True))


if __name__ == '__main__':
    main()
