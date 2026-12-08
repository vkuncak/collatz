#!/usr/bin/env python3
"""Focused independent endpoint, partition and selection controls.

The reviewer authored the sibling candidate-ratio note. Its controls are
deliberately not rerun or counted as independent review here.
"""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import re


HERE = Path(__file__).resolve().parent
COMPONENT = HERE.parent
ROOT = HERE.parents[2]
COUNTS = Counter()
DETAILS = {}
L = 163
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
RATE = F(211, 19440)


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    value = abs(value)
    if not value:
        raise ValueError('zero has no finite dyadic valuation')
    return (value & -value).bit_length() - 1


def barrier(scale, index):
    return (3 ** (scale + index + 2)).bit_length() - scale - 8


def source_data(length):
    states = [(3 ** (L + 2) + 13) // 128]
    totals = [0]
    word = []
    for _ in range(length):
        numerator = 3 * states[-1] + 1
        letter = v2(numerator)
        word.append(letter)
        totals.append(totals[-1] + letter)
        states.append(numerator >> letter)
    return states, totals, word


def closed_cofactor(totals, index):
    # Uses only totals at visits strictly before index. In particular a
    # normalized endpoint carry needs no valuation at that endpoint.
    return 13 * 3 ** index + 128 * sum(
        3 ** (index - 1 - h) * (1 << totals[h]) for h in range(index))


def normalized_carry(totals, index):
    return F((1 << L) * closed_cofactor(totals, index), 3 ** (L + index + 2))


def arithmetic_controls(states, totals):
    endpoint = 212
    check(all(totals[i] <= barrier(L, i) for i in range(endpoint + 1)),
          'actual_base_prefix_guards_only')
    Q = 1 << (totals[endpoint] + 7)
    P = totals[endpoint] + 8
    E = 3 ** (L + endpoint + 2)
    M = closed_cofactor(totals, endpoint) - Q
    check(M == Q * (states[endpoint] - 1) - E,
          'actual_base_closed_cofactor_identity')
    check(E > Q * (1 << L), 'actual_base_guard_for_recentering')

    for anchor in (207, 212):
        alpha = 3 ** (endpoint - anchor)
        source = 3 ** (L + anchor + 2)
        for B in (P - 1, P):
            modulus = 1 << B
            for u in (-7, 1, 5):
                v = -u * source + modulus
                z_num = alpha * v - u * M
                check(gcd(abs(u), abs(v)) == 1 and z_num % modulus == 0,
                      'primitive_congruence_pair_has_integral_vertical_coefficient')
                raw = (alpha * u, u * M + z_num)
                check(raw == (alpha * u, alpha * v)
                      and gcd(abs(raw[0]), abs(raw[1])) == alpha,
                      'terminal_combination_reduces_by_exact_odd_factor')
            # Algebraic alternative labels only, not a second trajectory.
            label_shift = 2 * Q
            check(label_shift % modulus == 0
                  and (M + label_shift) - (label_shift // modulus) * modulus == M,
                  'odd_label_translation_preserves_terminal_vertical_span')

        for delta in (-2, 0, 2):
            center = states[endpoint] - delta
            D = M - Q * (center - 1)
            common = gcd(alpha, abs(D))
            check(D == Q * delta - E and common == gcd(alpha, abs(delta)),
                  'integer_recentering_exact_gcd_including_zero')
            check((alpha * source + D) % (1 << P) == 0,
                  'integer_recentering_retains_terminal_oddness_bit')
            if delta:
                check(abs(D) // common > 1 << P,
                      'integer_recentering_reduced_height_above_terminal_precision')
            else:
                check(common == alpha and D // common == -source,
                      'exact_center_is_zero_expression_not_small_denominator')

        for t in (-3, 3):
            for offset in (-2, 2):
                J = t * states[endpoint] + offset
                A = t * alpha
                D = t * M - Q * (J - t)
                common = gcd(abs(A), abs(D))
                error = F(states[endpoint]) - F(J, t)
                check(A % 2 == D % 2 == 1
                      and (A * source + D) % (1 << P) == 0,
                      'signed_rational_center_preserves_odd_pair_and_precision')
                check(F(D, A) == -source + F(Q, alpha) * error,
                      'signed_rational_recentering_ratio_identity')
                check(2 * (abs(D) // common) > source,
                      'rational_recentering_height_after_full_reduction')

    # A real valuation-one witness at transition209->210. Three endpoint
    # rows have an odd index defect before reduction; the incoming row
    # removes it. This tests the qualification in the three-row claim.
    for B in (P - 1, P):
        selected = []
        for index in (209, 210, 212, 207):
            scale = 1 << max(0, B - (totals[index] + 8))
            shifted = closed_cofactor(totals, index) - (1 << (totals[index] + 7))
            selected.append((scale * 3 ** (index - 207), scale * shifted))
        indices = []
        for number in (3, 4):
            determinant_gcd = 0
            for i in range(number):
                for j in range(i):
                    determinant_gcd = gcd(determinant_gcd,
                                          abs(selected[i][0] * selected[j][1]
                                              - selected[j][0] * selected[i][1]))
            indices.append(determinant_gcd)
        check(indices == [9 * (1 << B), 1 << B],
              'three_actual_rows_need_odd_saturation_before_full_lattice_equality')
        vertical = (2 * selected[1][0] - 3 * selected[0][0],
                    2 * selected[1][1] - 3 * selected[0][1])
        check(vertical == (0, 1 << B),
              'weighted_actual_valuation_one_rows_supply_exact_vertical_generator')

    check((3 ** (endpoint - 207) * 3 ** (L + 207 + 2) + M + Q)
          % (1 << P) == Q,
          'even_endpoint_label_loses_the_terminal_oddness_bit')
    DETAILS['arithmetic_controls'] = {
        'actual_source_r': 4, 'actual_source_L': L,
        'actual_endpoint_used_for_identities': endpoint,
        'anchor_indices': [207, 212],
        'scope': 'Actual base prefix identities and accurately recentered pairs. The endpoint 212 is not the declared critical endpoint n; algebraic shifts of its label are not additional actual trajectories.',
    }


def partition_at_cut(totals, cut):
    # This function intentionally receives no total at cut+1.
    if len(totals) != cut + 1:
        raise AssertionError('cut-local input length')
    rows = []
    anchor = 16
    while anchor <= cut:
        stop = next((i for i in range(anchor + 1, cut + 1)
                     if totals[i] > barrier(L, anchor)), cut + 1)
        terminal = stop - 1
        length = terminal - anchor
        undershoot = barrier(L, anchor) - totals[terminal]
        depth = barrier(L, terminal) - totals[terminal]
        weight = WEIGHTS[depth] if (length <= 3 and undershoot + length <= 4
                                    and 0 <= depth <= 5) else 0
        carry = sum((F(1 << (L + 7 + totals[i]), 3 ** (L + i + 3))
                     for i in range(anchor, stop)), F(0))
        rows.append((anchor, stop, terminal, length, undershoot, depth, weight, carry))
        anchor = stop
    return rows


def partition_and_budget_controls(totals):
    summaries = []
    for cut in (205, 206, 209, 213):
        prefix_totals = totals[:cut + 1]
        rows = partition_at_cut(prefix_totals, cut)
        visits = [i for row in rows for i in range(row[0], row[1])]
        check(visits == list(range(16, cut + 1)) and rows[-1][1] == cut + 1
              and all(prefix_totals[i] <= barrier(L, i) for i in visits),
              'new_partition_covers_each_visit_once_with_true_final_truncation')
        weight = sum(row[6] for row in rows)
        carry = sum((row[7] for row in rows), F(0))
        for row in rows:
            check(row[7] <= RATE * (row[3] + 1) + F(row[6], 311040),
                  'actual_base_cut_local_six_price_block_bound')
        check(carry == normalized_carry(prefix_totals, cut + 1)
              - normalized_carry(prefix_totals, 16),
              'full_visit_carry_telescopes_without_next_valuation')
        check(carry <= RATE * (cut - 16 + 1) + F(weight, 311040),
              'all_charge_ledger_uses_the_new_visit_count')
        summaries.append({'cut': cut, 'weight': weight,
                          'last_block': list(rows[-1][:7])})
    check(summaries[0]['weight'] == 12821 and summaries[1]['weight'] == 0,
          'actual_partition_extension_can_decrease_weight')
    check(summaries[0]['last_block'] == [204, 206, 205, 1, 3, 5, 12821]
          and summaries[1]['last_block'] == [204, 207, 206, 2, 2, 6, 0],
          'actual_old_truncated_terminal_changes_charged_status')

    lower_rate, lower_offset = F(7159, 90000), F(603159, 90000)
    rho = F(111637, 11197440)
    mu = RATE + rho * F(24, 41)
    beta = F(1, 9) + rho - RATE
    check(mu == F(319261, 19128960) and beta == F(1234261, 11197440),
          'optional_cutoff_nine_inherited_phase_constants')
    cases = (
        ('all_weight', lower_rate - RATE - F(21000, 311040),
         lower_offset, 5704, F(2479, 2430000)),
        ('all_count', lower_rate - RATE - F(100304, 5 * 311040),
         lower_offset, 1598, F(3121, 2430000)),
        ('cutoff_nine_weight', lower_rate - mu - F(19500, 311040),
         lower_offset + beta - mu, 42047, F(3112823, 57386880000)),
        ('cutoff_nine_count', lower_rate - mu - F(100304, 6 * 311040),
         lower_offset + beta - mu, 747, F(478052423, 57386880000)),
    )
    for name, slope, offset, threshold, margin in cases:
        check(slope > 0 and slope * threshold - offset == margin > 0,
              'exact_sufficient_budget_thresholds')
        check(slope * (threshold - 1) - offset < 0,
              'preceding_integer_does_not_pass_the_displayed_envelope')
    check(311040 * (lower_rate - RATE) == F(2670688, 125),
          'all_charge_asymptotic_allowance')
    check(311040 * (lower_rate - mu) == F(300585374, 15375),
          'cutoff_nine_asymptotic_allowance')
    DETAILS['partition_controls'] = {
        'actual_source': {'r': 4, 'L': L, 'initial_cofactor': 13},
        'cuts': summaries,
        'scope': 'Actual guarded base prefixes only, separately cut at four indices. No future critical or central endpoint is asserted. The ledger is evaluated without a total or guard at cut+1.',
    }


def incoming_state_controls(states, totals):
    c = F(2, 3)
    samples = 0
    for h in (1, 2, 4):
        for odd_factor in (1, 5):
            incoming = (1 << h) * odd_factor - 1
            for t in sorted({max(1, h - 1), h, h + 1}):
                state, gamma = incoming, F(7, 4)
                inverse = [1 / gamma]
                word = []
                for _ in range(t):
                    numerator = 3 * state + 1
                    letter = v2(numerator)
                    word.append(letter)
                    state = numerator >> letter
                    gamma *= F(3, 1 << letter)
                    inverse.append(1 / gamma)
                jumps = [inverse[i] - c * inverse[i - 1] for i in range(1, t)]
                base = (c - c ** t) * inverse[0]
                direct = sum(inverse[1:t], F(0)) / 3
                correction = sum((jump * (1 - c ** (t - i))
                                  for i, jump in enumerate(jumps, start=1)), F(0))
                check(all(jump >= 0 for jump in jumps) and direct == base + correction,
                      'incoming_state_exact_disjoint_positive_jump_identity')
                check(word[:min(h - 1, t)] == [1] * min(h - 1, t),
                      'incoming_state_forced_ones_have_the_correct_index')
                if h < t:
                    extra = (c ** h - c ** t) * inverse[0]
                    check(word[h - 1] >= 2 and direct >= base + extra
                          and 0 < extra < c * inverse[0],
                          'forced_non_one_correction_is_positive_but_bounded')
                elif h == t:
                    M = sum(word)
                    numerator = 3 ** t * odd_factor - 1
                    check(direct == base and M > t
                          and v2(numerator) == M - t
                          and state == numerator >> (M - t),
                          'forced_one_boundary_has_zero_correction_and_exact_last_valuation')
                else:
                    check(sum(word) == t,
                          'too_long_initial_one_run_cannot_have_critical_excess_total')
                samples += 1

    anchor = 207
    Q = 1 << (totals[anchor] + 7)
    full_cofactor = closed_cofactor(totals, anchor)
    source = 3 ** (L + anchor + 2)
    check(v2(source + full_cofactor + Q) - (totals[anchor] + 7)
          == v2(states[anchor] + 1),
          'incoming_state_valuation_retains_the_actual_full_cofactor')
    DETAILS['incoming_state_controls'] = {
        'ordinary_local_instances': samples,
        'ordinary_initial_phase_power': '7/4',
        'prescribed_source_cofactor_check_index': anchor,
        'scope': 'The forced-one and positive-jump controls use ordinary small odd starts and a free coefficient phase. They are not prescribed-source trajectories or original-target survivor cases. The separate cofactor valuation identity uses the actual base prefix.',
    }


def root_selection_controls():
    check(3 ** 15 < 1 << 24 and 24 + 5 < 2 * 15,
          'fifteen_guarded_steps_from_terminal_depth_five_force_a_one')
    for scale in range(163, 171):
        n = 17 * scale // 8
        m = n - 16
        late = (scale + 2) // 3
        charge_min = 21000 * m // 100304 + 1
        ineligible = list(range(n - 14, n))
        early = list(range(16, late))
        check(len(ineligible) == 14 and ineligible[0] - 1 == n - 15,
              'fifteen_step_terminal_boundary_has_fourteen_exceptions')
        check(len(early) == late - 16 and set(early).isdisjoint(ineligible),
              'late_anchor_count_excludes_the_correct_early_indices')
        lower = charge_min - len(ineligible) - len(early)
        check(lower == 21000 * m // 100304 + 3 - late and lower > 0,
              'exact_late_anchor_lower_count')
        check(F(21000 * m, 100304) - (late - 2)
              >= F(25696 * scale - 606784, 300912) > 0,
              'uniform_late_count_rational_majorants')
        Pn = barrier(scale, n) + 8
        check(Pn < F(1297 * scale, 328) + F(171, 41) < 4 * scale,
              'terminal_precision_cap_with_rounding')
        for anchor in (late, n - 15):
            source = 3 ** (scale + anchor + 2)
            check(source > 1 << (2 * scale)
                  and (Pn + 1) // 2 <= 2 * scale,
                  'late_anchor_full_precision_box_is_below_source_power')
            check(barrier(scale, anchor + 15) - barrier(scale, anchor) <= 24,
                  'exact_source_phase_fifteen_step_barrier_bound')

    # Explicit residue pigeonhole controls use the prescribed base source
    # power at a late index. They do not assert a charged block at that index.
    anchor = (L + 2) // 3
    source = 3 ** (L + anchor + 2)
    for B in range(2, 13):
        modulus = 1 << B
        count = 1 << (B // 2)
        width = 1 << ((B + 1) // 2)
        buckets = {}
        pair = None
        for i in range(count + 1):
            residue = (source * i) % modulus
            bucket = residue // width
            if bucket in buckets:
                earlier, earlier_residue = buckets[bucket]
                pair = (i - earlier, earlier_residue - residue)
                break
            buckets[bucket] = (i, residue)
        if pair is None:
            raise AssertionError('pigeonhole pair absent')
        u, v = pair
        check(1 <= u <= count and 0 < abs(v) < width
              and (u * source + v) % modulus == 0,
              'source_power_pigeonhole_vector_exists_at_stated_box_size')
        check(u * source + v > 0,
              'late_source_pigeonhole_expression_is_nonzero')
        t = v2(u)
        check(v2(v) == t and t < B
              and ((u >> t) * source + (v // (1 << t))) % (1 << (B - t)) == 0,
              'even_coordinate_normalization_retains_only_the_lower_precision')
    DETAILS['root_selection_controls'] = {
        'floor_boundary_scales': list(range(163, 171)),
        'pigeonhole_source_r': 4,
        'pigeonhole_source_L': L,
        'late_index': anchor,
        'pigeonhole_tested_precisions': list(range(2, 13)),
        'scope': 'Floor, terminal-index and exact source-power checks. No heavy source trajectory or small-height certificate is inferred from these finite controls.',
    }


def input_integrity():
    dependencies = (
        'research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md',
        'research_directions/precision-constrained-lattice-2026-12-08/arithmetic/PRECISION_CONSTRAINED_LATTICE.md',
        'research_directions/precision-constrained-lattice-2026-12-08/geometry/ODD_COEFFICIENT_SELECTION.md',
        'research_directions/source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md',
        'research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md',
        'research_directions/entry-cutoff-envelope-2026-12-08/CUTOFF_ENVELOPE.md',
        'research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md',
    )
    files = [ROOT / path for path in dependencies]
    authored_bindings = 0
    for subdir, note, checker in (
        ('arithmetic', 'ENDPOINT_PRECISION_AND_HEIGHT.md', 'verify_endpoint_height.py'),
        ('dynamics', 'FULL_EXPOSURE_BUDGET.md', 'verify_full_exposure.py'),
    ):
        base = COMPONENT / subdir
        files.extend(base / filename for filename in (note, checker, 'report_fragment.tex', 'validation.json'))
        data = json.loads((base / 'validation.json').read_text())
        if data['status'] != 'passed':
            raise AssertionError('primary receipt did not pass')
        for relative, recorded in data['sha256'].items():
            if sha256((ROOT / relative).read_bytes()).hexdigest() != recorded:
                raise AssertionError('stale primary receipt: ' + relative)
            authored_bindings += 1
    files.extend(COMPONENT / name for name in ('NEXT_SOURCE_STEP.md', 'selection_fragment.tex'))
    files.append(COMPONENT / 'dynamics/INCOMING_STATE_COMPLETION.md')
    files.append(ROOT / 'research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md')
    for path in (COMPONENT / 'arithmetic/report_fragment.tex',
                 COMPONENT / 'dynamics/report_fragment.tex',
                 COMPONENT / 'selection_fragment.tex'):
        bad = [(offset, byte) for offset, byte in enumerate(path.read_bytes())
               if byte < 32 and byte not in (9, 10, 13)]
        check(not bad, 'report_fragments_have_no_forbidden_control_bytes')
        source_paths = re.findall(r'\\source\{([^}]+)\}', path.read_text())
        check(all('\\_' not in relative and (ROOT / relative).is_file()
                  for relative in source_paths),
              'report_source_paths_are_raw_existing_repository_files')
    return files, authored_bindings


def main():
    states, totals, word = source_data(214)
    check(tuple(word[:16]) == (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
          and totals[16] == 51,
          'actual_base_certified_prefix_reconstructed_independently')
    arithmetic_controls(states, totals)
    partition_and_budget_controls(totals)
    incoming_state_controls(states, totals)
    root_selection_controls()
    files, authored_bindings = input_integrity()
    controls = {
        'status': 'passed', 'assertions': sum(COUNTS.values()),
        'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
        'primary_receipt_bindings_verified_separately': authored_bindings,
        'scope': 'Focused independent review of arithmetic, full-exposure dynamics and root selection. The reviewer-authored strategy note and its 483 primary controls are excluded from this independent mathematical count. Canonical primary suites are not rerun or recounted.',
    }
    controls_path = HERE / 'global_controls.json'
    controls_path.write_text(json.dumps(controls, indent=2) + '\n')
    files.extend((HERE / 'GLOBAL_REVIEW.md', Path(__file__), controls_path))
    receipt = {
        'status': 'accepted_with_stated_hypotheses',
        'independent_assertions': controls['assertions'],
        'primary_receipt_bindings_verified_separately': authored_bindings,
        'sha256': {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in files},
        'scope': controls['scope'],
    }
    (HERE / 'global_review.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': receipt['status'],
                      'independent_assertions': receipt['independent_assertions'],
                      'bindings': len(receipt['sha256']),
                      'primary_receipt_bindings_verified': authored_bindings}))


if __name__ == '__main__':
    main()
