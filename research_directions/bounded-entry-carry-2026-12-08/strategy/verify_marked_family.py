#!/usr/bin/env python3
"""Fresh exact finite controls for marked formal completions and collisions.

All sampled L values are formal phase controls. No nonbase prescribed
source or actual realization of these completed words is asserted.
Long words use injective base-eight integer encodings, not hash equality.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PARENT = '29954f07112df5041d64955940ec773968b32b8e'
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, COUNTS[category]))


def construction(L):
    p, n = len(P), 17 * L // 8
    m = n - p
    d, q = 3 * m // 4, p + 3 * m // 4
    power = 3 ** (L + 2)
    barriers = []
    for i in range(n + 1):
        barriers.append(power.bit_length() - 1 - L - 7)
        power *= 3
    w = [0] + [barriers[i] - barriers[i - 1] for i in range(1, n + 1)]
    total = [0] * (n + 1)
    for i, value in enumerate(P, 1):
        total[i] = total[i - 1] + value
    for i in range(p + 1, n):
        total[i] = min(51 + 3 * (i - p), barriers[i] - 1)
        if barriers[i] - total[i] == 1:
            A = i
            break
    else:
        raise AssertionError('No ramp hit')
    for i in range(A + 1, n):
        total[i] = barriers[i - 1] + 1
    total[n] = barriers[n]
    T = n - A - 1
    block_count = T // 96
    candidates = []
    for j in range(block_count):
        start = A + 96 * j
        early = next(i for i in range(start + 2, start + 13)
                     if w[i - 1] == w[i] == 2)
        late = next(i for i in range(start + 50, start + 61)
                    if w[i - 1] == w[i] == 2)
        candidates.append((early, late))
    return {'L': L, 'p': p, 'n': n, 'm': m, 'd': d, 'q': q,
            'U': barriers, 'w': w, 'S0': total, 'A': A, 'a': A - p,
            'T': T, 'F': block_count, 'candidates': candidates}


def phase_sums(data, totals, end):
    L, p, U = data['L'], data['p'], data['U']
    hnum = gnum = 0
    for i in range(p + 1, end + 1):
        hnum = 3 * hnum + (1 << (L + 7 + U[i]))
        gnum = 3 * gnum + (1 << (L + 7 + totals[i]))
    denominator = 3 ** (L + end + 2)
    return F(hnum, denominator), F(gnum, denominator)


def longest_run(values, equal=True):
    best = length = 0
    previous = None
    for value in values:
        if equal:
            length = length + 1 if value == previous else 1
        else:
            length = length + 1 if value != 3 else 0
        best = max(best, length)
        previous = value
    return best


def renewal_blocks(data, totals):
    p, q, U = data['p'], data['q'], data['U']
    blocks = []
    anchor = p
    while anchor <= q:
        end = anchor + 1
        while end <= q and totals[end] <= U[anchor]:
            end += 1
        c = end - 1
        ell = c - anchor
        undershoot = U[anchor] - totals[c]
        slack = U[c] - totals[c]
        expensive = ell <= 3 and undershoot + ell <= 4
        charge = WEIGHTS[slack] if expensive and slack <= 5 else 0
        blocks.append((anchor, end, expensive, charge))
        anchor = end
    return blocks


def exact_past_codes(data, vals, k):
    L, p, q = data['L'], data['p'], data['q']
    history = [1] * (L - 1) + [2, 3, 3] + vals[1:]
    history_length = L + 2
    check(max(history) < 8 and min(history) > 0, 'exact_window_encoding')
    check(history_length + p >= k, 'exact_window_encoding')
    mask = (1 << (3 * k)) - 1
    code = 0
    first = {}
    codes = {}
    collisions = []
    for position, value in enumerate(history, 1):
        code = ((code << 3) | value) & mask
        local = position - history_length
        if p <= local <= q:
            codes[local] = code
            if code in first:
                collisions.append((first[code], local))
            else:
                first[code] = local
        if local == q:
            break
    # Independent direct encodings at several boundaries check the slice.
    for endpoint in sorted(set([p, p + 1, (p + q) // 2, q])):
        end = history_length + endpoint
        direct = 0
        for value in history[end - k:end]:
            direct = 8 * direct + value
        check(direct == codes[endpoint], 'exact_window_encoding')
    return codes, collisions


def collision_equation_controls(data, totals, marks, bits, codes, k):
    A, q, U, candidates = data['A'], data['q'], data['U'], data['candidates']
    delta = [u - s for u, s in zip(U, totals)]
    vals = [0] + [totals[i] - totals[i - 1] for i in range(1, len(totals))]
    J = A if vals[A] == 3 else A - 1
    candidates_by_position = {position: (j, kind)
                              for j, pair in enumerate(candidates)
                              for kind, position in enumerate(pair)}
    maximum_entry = q - k
    entries = list(range(J - 1, maximum_entry + 1,
                         max(1, (maximum_entry - J + 2) // 9)))
    entries += [maximum_entry]
    pairs = 0
    for s in sorted(set(entries)):
        for difference in (1, 37, 96, 193):
            t = s + difference
            if t > maximum_entry:
                continue
            check(0 <= delta[s] <= 5 and 0 <= delta[t] <= 5,
                  'collision_entry_levels')
            e = delta[s] - delta[t]
            check(e in range(-5, 6), 'collision_entry_levels')
            contained = [j for j in range(1, data['F'])
                         if s + 1 <= A + 96 * j + 1
                         and A + 96 * j + 96 <= s + k]
            lower = (k - 2) // 96 - 2
            check(len(contained) >= lower, 'collision_grid_controls')
            for j in contained:
                c = candidates[j][0]
                target = c + difference
                lhs = int(target in marks) - bits[j]
                rhs = U[t] - U[s] + e - (U[target - 1] - U[c - 1])
                residual = totals[target] - totals[c] - (totals[t] - totals[s])
                check(lhs - rhs == residual, 'collision_equation_identity')
                if codes[s + k] == codes[t + k]:
                    check(lhs == rhs, 'equal_window_necessary_equations')
                role = candidates_by_position.get(target)
                check(role is None or role[0] > j or role == (j, 1),
                      'forward_dependency_structure')
            pairs += 1
    return pairs


def profile_controls(data, name, bits, test_injection):
    L, p, n, m, d, q = [data[x] for x in ('L', 'p', 'n', 'm', 'd', 'q')]
    A, a, T, blocks_count = [data[x] for x in ('A', 'a', 'T', 'F')]
    U, w, baseline, candidates = [data[x] for x in ('U', 'w', 'S0', 'candidates')]
    marks = {pair[0] if bits[j] else pair[1] for j, pair in enumerate(candidates)}
    totals = baseline.copy()
    for i in marks:
        totals[i] += 1
    delta = [u - s for u, s in zip(U, totals)]
    vals = [0] + [totals[i] - totals[i - 1] for i in range(1, n + 1)]
    check(tuple(vals[1:p + 1]) == P, 'formal_prefix_and_barriers')
    check(all(value >= 1 for value in vals[1:]), 'formal_prefix_and_barriers')
    check(all(slack >= 0 for slack in delta), 'formal_prefix_and_barriers')
    check(totals[n] == U[n], 'formal_prefix_and_barriers')
    check(all(delta[i] in (0, 1) for i in range(A + 1, n)),
          'formal_marker_structure')
    check(len(marks) == blocks_count, 'formal_marker_structure')
    check(all(vals[i] == 3 and vals[i + 1] == 1 for i in marks),
          'formal_marker_structure')
    check({i for i in range(A + 2, n) if vals[i] == 3} == marks,
          'formal_marker_structure')
    gaps = [right - left for left, right in zip(sorted(marks), sorted(marks)[1:])]
    check(all(38 <= gap <= 154 for gap in gaps), 'formal_marker_structure')
    check(vals[A + 1] == 2 and vals[n] in (2, 3), 'formal_marker_structure')
    check(F(L, 4) - F(33, 2) < a < F(3 * L, 7), 'formal_family_size')
    check(blocks_count > F(95 * L, 5376) - F(19, 16), 'formal_family_size')
    check(blocks_count < F(L, 20), 'formal_family_size')
    check(n <= 3 * L - 2 and m >= 64 and U[n] - 51 - m >= 36,
          'formal_auxiliary_feasibility')
    H, G = phase_sums(data, totals, n - 1)
    _, G0 = phase_sums(data, baseline, n - 1)
    check(0 < G - G0 < F(blocks_count, 2) < F(L, 40), 'formal_band_increment')
    gp = F(3 ** (L + p + 2), 1 << (L + 7 + 51))
    gamma = F(3 ** (L + n + 2), 1 << (L + 7 + totals[n]))
    lam = gamma / gp
    band_origin = 1 + lam
    band_width = lam / 3 + gamma * H / 3 - F(62, 3) * gamma - band_origin
    lower = band_origin + band_width / 3
    upper = band_origin + 2 * band_width / 3
    offset = lam / 3 + gamma * G / 3
    check(gp > 24 and 1 < gamma < 2, 'formal_band_coefficients')
    check(band_width > 0 and lower < offset < upper, 'formal_real_band')
    check(3 * (upper - offset) / gamma > F(13 * L - 21430, 480) > 0,
          'formal_real_band')
    ordered = 0
    for i in range(p + 1, n + 1):
        ordered = 3 * ordered + (1 << (totals[i - 1] - 51))
    check(offset == F(ordered, 1 << (totals[n] - 51)),
          'formal_affine_endpoint_identity')
    _, cut_sum = phase_sums(data, totals, q)
    _, old_cut_sum = phase_sums(data, baseline, q)
    carry = cut_sum / 3
    check(carry >= old_cut_sum / 3, 'formal_original_scale_carry')
    check(carry > F(m, 60) + F(7 * L, 48) - F(361, 180),
          'formal_original_scale_carry')
    blocks = renewal_blocks(data, totals)
    table = {start: end for start, end, _, _ in blocks}
    check(all(table.get(i) == i + 1 for i in range(A + 1, q + 1)),
          'formal_complete_tail_renewals')
    check(totals[q + 1] > U[q], 'formal_complete_tail_renewals')
    bstar = sum(expensive for _, _, expensive, _ in blocks)
    charge = sum(weight for _, _, _, weight in blocks)
    check(bstar >= d - a > F(261 * L, 224) - F(55, 4),
          'formal_renewal_lower_bounds')
    check(charge >= 79648 * (d - a), 'formal_renewal_lower_bounds')
    constant_run = longest_run(delta[p:])
    non_three_run = longest_run(vals[p + 1:], equal=False)
    check(constant_run <= 3, 'formal_residence_boundaries')
    check(non_three_run <= 190, 'formal_residence_boundaries')
    check(n - max(marks) <= 190, 'formal_residence_boundaries')
    record = {'L': L, 'name': name, 'n': n, 'A': A, 'F': blocks_count,
              'markers': len(marks), 'B_star': bstar, 'weighted_charge': charge,
              'maximum_constant_slack_visits': constant_run,
              'maximum_non_three_transitions': non_three_run,
              'mechanical_visit_upper_bound': non_three_run + 1,
              'first_block_fixed_late': bits[0] == 0,
              'actual_source_claimed': False}
    if test_injection:
        check(L >= 6000 and bits[0] == 0, 'injection_sample_scope')
        k = (12 * (L + 5) + 18) // 19
        codes, collisions = exact_past_codes(data, vals, k)
        pairs = collision_equation_controls(data, totals, marks, bits, codes, k)
        record.update(k=k, tested_past_words=len(codes),
                      repeated_word_endpoints=len(collisions),
                      first_collision=collisions[0] if collisions else None,
                      equation_window_pairs=pairs)
    return record


def family_controls():
    records = []
    for L in (3501, 6001, 7501):
        data = construction(L)
        Fcount = data['F']
        check(all(1 <= x <= 2 for x in data['w'][1:]), 'barrier_word_controls')
        check(all(data['w'][i:i + 2] != [1, 1]
                  for i in range(1, data['n'])), 'barrier_word_controls')
        check(all(data['w'][i:i + 3] != [2, 2, 2]
                  for i in range(1, data['n'] - 1)), 'barrier_word_controls')
        patterns = [('all_early', [1] * Fcount),
                    ('all_late', [0] * Fcount),
                    ('alternating', [j % 2 for j in range(Fcount)])]
        if L >= 6000:
            for seed in range(4):
                rng = Random(100000 * L + seed)
                patterns.append((f'seed_{seed}', [0] + [rng.randrange(2) for _ in range(Fcount - 1)]))
        for name, bits in patterns:
            records.append(profile_controls(data, name, bits, L >= 6000 and bits[0] == 0))
        if L >= 6000:
            tested = [r for r in records if r['L'] == L and 'repeated_word_endpoints' in r]
            check(any(r['repeated_word_endpoints'] == 0 for r in tested),
                  'finite_collision_free_witness')
    DETAILS['formal_profiles'] = records
    DETAILS['formal_parameter_note'] = 'Sample L values are exact formal phase controls, not nonbase prescribed-source parameters.'


def grid_and_union_controls():
    check(3 ** 12 > 2 ** 19 and 3 ** 2 > 2 ** 3 and 3 ** 3 < 2 ** 5,
          'exact_barrier_comparisons')
    cases = 0
    for offset in range(96):
        for length in (1, 2, 94, 95, 96, 97, 190, 191, 192, 193, 383, 384, 385, 3800):
            end = offset + length
            full = sum(offset <= 96 * j and 96 * j + 96 <= end
                       for j in range(end // 96 + 1))
            check(full >= length // 96 - 1, 'finite_grid_boundaries')
            cases += 1
    for L in list(range(6000, 6501)) + [7501, 10001]:
        k = (12 * (L + 5) + 18) // 19
        q0 = (L + 5) // 152
        n = 17 * L // 8
        check((k - 2) // 96 - 2 >= q0 - 3, 'finite_floor_boundaries')
        check(q0 >= 39 and n < 323 * (q0 + 1), 'finite_floor_boundaries')
    numerator = 11 * 323 ** 2 * 40 ** 2
    check(numerator == 1836190400 and numerator < 2 ** 35,
          'union_bound_arithmetic')
    for q0 in range(39, 80):
        ratio = F((q0 + 2) ** 2, 2 * (q0 + 1) ** 2)
        check(ratio < 1, 'union_bound_arithmetic')
    DETAILS['grid_boundary_cases'] = cases
    DETAILS['union_bound_base'] = {'Q0': 39, 'numerator': numerator,
                                  'denominator': 2 ** 36, 'below_one_half': True}


def rule_holds(rule, j, bits):
    kind = rule[0]
    if kind == 'free':
        return True
    if kind == 'pin':
        return bits[j] == rule[1]
    if kind == 'none':
        return False
    if kind == 'same':
        return 1 - 2 * bits[j] == rule[1]
    _, later, sign, difference = rule
    target = bits[later] if sign == 1 else 1 - bits[later]
    return target - bits[j] == difference


def triangular_controls():
    systems = assignments = 0
    for variables in range(1, 4):
        choices = []
        for j in range(variables):
            rules = [('free',), ('pin', 0), ('pin', 1), ('none',)]
            rules += [('same', difference) for difference in (-1, 0, 1)]
            rules += [('later', later, sign, difference)
                      for later in range(j + 1, variables)
                      for sign in (-1, 1) for difference in (-1, 0, 1)]
            choices.append(rules)
        for rules in product(*choices):
            constrained = sum(rule[0] != 'free' for rule in rules)
            free = [j for j, rule in enumerate(rules) if rule[0] == 'free']
            direct = 0
            for bits in product((0, 1), repeat=variables):
                direct += all(rule_holds(rule, j, bits) for j, rule in enumerate(rules))
                assignments += 1
            downward = 0
            for free_values in product((0, 1), repeat=len(free)):
                bits = [None] * variables
                for j, value in zip(free, free_values):
                    bits[j] = value
                valid = True
                for j in reversed(range(variables)):
                    if rules[j][0] == 'free':
                        continue
                    possibilities = []
                    for value in (0, 1):
                        bits[j] = value
                        if rule_holds(rules[j], j, bits):
                            possibilities.append(value)
                    if len(possibilities) > 1:
                        raise AssertionError('A forward constraint did not determine its source bit')
                    if not possibilities:
                        valid = False
                        break
                    bits[j] = possibilities[0]
                downward += valid
            check(direct <= 2 ** (variables - constrained), 'triangular_system_counts')
            check(downward == direct, 'triangular_descending_solver')
            systems += 1
    # Both hypotheses are necessary: permitting an earlier dependency or
    # counting repeated source variables as independent constraints fails.
    cycle_count = sum(bits[0] == bits[1] and bits[1] == bits[0]
                      for bits in product((0, 1), repeat=2))
    repeated_source_count = sum(bits[0] == 0 and bits[0] == 0
                                for bits in product((0, 1), repeat=2))
    check(cycle_count == 2 > 2 ** (2 - 2), 'dependency_negative_controls')
    check(repeated_source_count == 2 > 2 ** (2 - 2), 'dependency_negative_controls')
    DETAILS['triangular_systems'] = systems
    DETAILS['triangular_assignments_enumerated'] = assignments


def main():
    grid_and_union_controls()
    triangular_controls()
    family_controls()
    dependencies = [HERE / 'MARKED_FORMAL_FAMILY_AND_INJECTIVITY.md',
                    HERE / 'verify_marked_family.py', HERE / 'report_fragment.tex',
                    ROOT / 'research_directions/changing-slack-renewals-2026-12-08/renewal/CHANGING_SLACK_MECHANICAL_TAILS.md',
                    ROOT / 'research_directions/changing-slack-renewals-2026-12-08/arithmetic/SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md',
                    ROOT / 'research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md']
    receipt = {
        'schema_version': 1, 'status': 'passed', 'date': '2026-12-08',
        'parent_research_snapshot': PARENT,
        'provenance': 'Fresh written reconstruction and run; pre-outage chat counts are not reused.',
        'assertions': sum(COUNTS.values()), 'categories': dict(COUNTS),
        'details': DETAILS,
        'sha256': {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
        'scope': {
            'complete_ordinary_proofs_provided': True,
            'formal_real_band_completions_only': True,
            'actual_source_realization_asserted': False,
            'endpoint_oddness_or_integrality_asserted': False,
            'full_crt_realization_asserted': False,
            'all_arithmetic_filter_survival_asserted': False,
            'uniform_source_count_proved': False,
            'collatz_conjecture_proved': False,
            'long_words_encoded_injectively_not_probabilistically_hashed': True,
            'nonbase_source_materialized': False,
            'old_unpublished_receipt_reused': False,
            'historical_suite_or_lean_replay': False,
        },
    }
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': receipt['assertions'],
                      'categories': receipt['categories'],
                      'profiles': len(DETAILS['formal_profiles']),
                      'injection_controls': [
                          {'L': r['L'], 'name': r['name'], 'repeated_word_endpoints': r['repeated_word_endpoints']}
                          for r in DETAILS['formal_profiles'] if 'repeated_word_endpoints' in r],
                      'triangular_systems': DETAILS['triangular_systems']}, indent=2))


if __name__ == '__main__':
    main()
