#!/usr/bin/env python3
"""Exact finite potential and sufficient-set merger-interface controls."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents
            if (parent / 'research_directions').is_dir())
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def T(value):
    return value // 2 if value % 2 == 0 else (3 * value + 1) // 2


def iterate(value, count):
    for _ in range(count):
        value = T(value)
    return value


def v2(value):
    if value <= 0:
        raise ValueError('positive argument required')
    return (value & -value).bit_length() - 1


def graph_controls():
    inverse_two = pow(2, -1, 27)
    full = {r for r in range(27) if r % 3}
    edges = {(r, b): ((r if b == 0 else 3 * r + 1) * inverse_two) % 27
             for r in full for b in (0, 1)}
    check(len(full) == 18 and all(target in full for target in edges.values()),
          'complete_pruned_mod27_graph_from_exact_branch_formulas')
    remaining = full - {20}
    for vertex in (10, 5, 16):
        incoming = [(r, b) for (r, b), target in edges.items()
                    if r in remaining and target == vertex]
        check(not incoming, 'transient_incoming_chain_after_deleting_twenty')
        remaining.remove(vertex)
    check(edges[13, 0] == edges[13, 1] == 20,
          'residue_thirteen_forces_the_selected_class')
    check(edges[26, 0] == 13 and edges[26, 1] == 26,
          'residue_twenty_six_only_has_an_odd_self_loop_when_selected_class_is_avoided')
    remaining -= {13, 26}
    potential = {1: 2, 2: 1, 4: 0, 7: 2, 8: 0, 11: 1,
                 14: 1, 17: 0, 19: 2, 22: 0, 23: 1, 25: 2}
    check(set(potential) == remaining and set(potential.values()) == {0, 1, 2},
          'complete_twelve_vertex_potential_domain')
    reduced_edges = [(r, b, target) for (r, b), target in edges.items()
                     if r in remaining and target in remaining]
    check(len(reduced_edges) == 19,
          'all_residual_colored_edges_counted')
    edge_receipt = []
    for r, b, target in sorted(reduced_edges):
        margin = potential[r] - potential[target] - (2 * b - 1)
        check(margin >= 0, 'finite_potential_inequality_for_every_colored_edge')
        edge_receipt.append({'source': r, 'parity': b, 'target': target,
                             'potential_margin': margin})
    double_red = []
    for r in sorted(remaining):
        middle = edges[r, 1]
        if middle in remaining and edges[middle, 1] in remaining:
            double_red.append([r, middle, edges[middle, 1]])
    check(double_red == [[1, 2, 17], [7, 11, 17], [19, 2, 17], [25, 11, 17]],
          'all_four_double_odd_paths_retained')
    check(edges[17, 0] == 22 and edges[22, 0] == 11
          and edges[17, 1] not in remaining and edges[22, 1] not in remaining,
          'double_odd_paths_force_two_even_edges')
    check(Fraction(3 * 3 + 1, 2 * 3) == Fraction(5, 3)
          and Fraction(5, 3) * Fraction(1, 2) == Fraction(5, 6) < 1,
          'positive_nontrivial_orbit_multiplicative_bound_contracts')
    check(T(1) == 2 and T(2) == 1
          and Fraction(T(1), 1) > Fraction(5, 3),
          'trivial_cycle_must_be_excluded_from_that_contraction_bound')
    for incoming in (1, 3, 7, 15, 53, 107, 215):
        length = v2(incoming + 1)
        values = [incoming]
        for _ in range(length):
            values.append(T(values[-1]))
        check(all(value % 2 for value in values[:-1]) and values[-1] % 2 == 0,
              'positive_odd_self_loop_cannot_continue_forever')
        check((values[-1] + 1) * (1 << length) == 3 ** length * (incoming + 1),
              'exact_initial_odd_run_formula')
    check(T(-1) == -1, 'negative_odd_fixed_point_is_outside_the_positive_domain')
    DETAILS['finite_graph_certificate'] = {
        'potential': potential,
        'edges': edge_receipt,
        'double_odd_paths': double_red,
        'uniform_path_inequality': '2*odd_steps - total_steps <= 2',
        'scope': 'An exact finite potential reconstruction of the known Monks hitting conclusion. It is not smaller-source merger coverage.',
    }


def base_and_logical_controls():
    path = [20]
    for _ in range(6):
        path.append(T(path[-1]))
    check(path == [20, 10, 5, 8, 4, 2, 1], 'least_selected_source_has_an_exact_base_certificate')
    check([1, T(1), T(T(1))] == [1, 2, 1]
          and all(value % 27 != 20 for value in (1, 2)),
          'not_every_forward_orbit_meets_twenty_mod_twenty_seven')

    # This finite map is a logical countermodel to omitting target membership.
    toy = {1: 1, 2: 1, 3: 4, 4: 3}
    selected = {2, 4}
    check(toy[2] == 1 and 2 == min(selected),
          'logical_countermodel_has_a_verified_selected_base')
    check(3 < 4 and toy[3] == 4 and 3 not in selected,
          'logical_countermodel_smaller_predecessor_is_outside_induction_set')
    check(toy[toy[4]] == 4 and {3, 4}.intersection(selected)
          and 1 not in (3, 4),
          'logical_countermodel_cycle_hits_selected_set_but_does_not_terminate')
    DETAILS['base_and_logic'] = {
        'base_path': path,
        'toy_map': toy,
        'toy_selected_set': sorted(selected),
        'scope': 'The toy map is not a Collatz trajectory or counterexample; it tests the logical necessity of membership in the induction set.',
    }


def affine_data(word):
    odd, beta, denominator = 0, 0, 1
    for bit in word:
        if bit:
            beta = 3 * beta + denominator
            odd += 1
        denominator *= 2
    return odd, beta, denominator


def apply_actual_word(value, word):
    states = [value]
    for bit in word:
        if value % 2 != bit:
            raise AssertionError('incorrect chronological parity')
        value = T(value)
        states.append(value)
    return states


def merger_interface_controls():
    # The automatic predecessor is uniformly actual and smaller but never in S.
    check(((3 * 13 + 1) // 2, 3 * 18 // 2) == (20, 27)
          and 13 % 2 == 1 and 18 % 2 == 0,
          'automatic_predecessor_affine_identity_and_parity')
    check(20 - 13 == 7 and 27 - 18 == 9,
          'automatic_predecessor_uniform_strict_size')
    check([(18 * k + 13) % 27 for k in range(3)] == [13, 4, 22]
          and (18 * 3) % 27 == 0,
          'automatic_predecessor_never_belongs_to_selected_set')
    check(20 * 2 - 1 - 20 * 3 == -21 and -21 % 27 != 0,
          'automatic_predecessor_fails_exact_selected_source_guard')

    P, Q = (0, 0, 0, 0), (0, 0, 1)
    p_odd, p_beta, p_den = affine_data(P)
    q_odd, q_beta, q_den = affine_data(Q)
    A = q_den * 3 ** p_odd
    D = p_den * 3 ** q_odd
    B = q_den * p_beta - p_den * q_beta
    check((A, D, B) == (8, 48, -64), 'uniform_merger_exact_integer_reduction_data')
    check(20 * A + B - 20 * D == 27 * (-32),
          'uniform_merger_extra_mod27_membership_guard')
    check((128 // 16, 1296 // 16) == (8, 81)
          and 128 % 16 == 1296 % 16 == 0,
          'uniform_forward_word_cylinder_and_affine_endpoint')
    check((20 // 4, 216 // 4) == (5, 54)
          and 20 % 4 == 216 % 4 == 0 and 5 % 2 == 1 and 54 % 2 == 0,
          'uniform_smaller_word_chronological_guards')
    check(((3 * 5 + 1) // 2, 3 * 54 // 2) == (8, 81),
          'uniform_smaller_word_affine_endpoint_matches')
    check(128 - 20 == 108 and 1296 - 216 == 1080,
          'uniform_selected_sources_have_strict_positive_size_margin')
    check((128 - 20) // 27 == 4 and 1296 // 27 == 48
          and 216 // 27 == 8,
          'uniform_family_has_exact_source_and_target_indices')
    guard_residues = [k for k in range(48)
                      if (27 * k + 20) % 16 == 0 and (A * k - 32) % D == 0]
    check(guard_residues == [4] and 48 % 16 == 48 % 6 == 0,
          'complete_fixed_template_index_class_is_four_mod_forty_eight')

    examples = []
    for parameter in (0, 1, 2, 37):
        x, y = 128 + 1296 * parameter, 20 + 216 * parameter
        forward = apply_actual_word(x, P)
        smaller = apply_actual_word(y, Q)
        check(x % 27 == y % 27 == 20 and 0 < y < x,
              'actual_uniform_family_selected_membership_and_strict_size')
        check(forward[-1] == smaller[-1] == 8 + 81 * parameter,
              'actual_uniform_family_merger_checkpoint')
        check((A * x + B - 20 * D) % (27 * D) == 0
              and (A * x + B) // D == y,
              'unreduced_divisibility_guard_recovers_the_same_selected_source')
        examples.append({'parameter': parameter, 'source': x, 'smaller_source': y,
                         'source_path': forward, 'smaller_path': smaller})
    path128 = [128]
    while path128[-1] != 1:
        path128.append(T(path128[-1]))
    check([value for value in path128 if value % 27 == 20] == [128],
          'valid_merger_need_not_be_a_forward_return_to_the_selected_set')
    check(iterate(128, 4) == iterate(20, 3) == 8,
          'forward_return_negative_control_has_a_valid_smaller_selected_merger')
    DETAILS['uniform_merger_class'] = {
        'source': '128+1296t', 'smaller_source': '20+216t',
        'parameter_domain': 'integer t>=0',
        'source_index_class': 'k=4 mod48', 'target_index': '8t',
        'source_word': list(P), 'smaller_word': list(Q),
        'integer_reduction_data': {'A': A, 'D': D, 'B': B},
        'examples': examples,
        'uniform_proof_is_in_note': True,
        'all_selected_sources_covered': False,
    }


def inherited_source_translation_controls():
    check(pow(2, 2, 3) == 1 and {(pow(2, residue, 3) - 1) % 3
                                 for residue in (0, 1)} == {0, 1},
          'positive_mersenne_inputs_are_outside_twenty_mod_twenty_seven')
    check(13 * pow(128, -1, 27) % 27 == 2,
          'inherited_normalized_residual_source_residue')
    prefix = (4, 3, 3, 1, 4)
    cofactor, total = 13, 0
    for letter in prefix:
        cofactor = 3 * cofactor + (1 << (total + 7))
        total += letter
    check(cofactor == 871639 and total == 15,
          'inherited_five_prefix_cofactor_computed_without_reset')
    check(cofactor * pow(1 << 21, -1, 27) % 27 == 20,
          'inherited_prefix_selected_state_has_exact_mod27_membership')
    L = 163
    z = (3 ** (L + 2) + 13) // 128
    state = z
    for expected in prefix:
        numerator = 3 * state + 1
        check(v2(numerator) == expected,
              'actual_base_control_of_the_inherited_prefix')
        state = numerator >> expected
    selected = (3 ** (L + 7) + cofactor) // (1 << 21)
    check((3 ** (L + 7) + cofactor) % (1 << 21) == 0
          and selected == 2 * state and selected % 27 == 20,
          'actual_base_control_of_the_selected_checkpoint_formula')
    check(iterate(2 * z, 15) == iterate(z, 14) == selected,
          'inherited_selected_checkpoint_preserves_the_original_shortcut_clock')
    DETAILS['inherited_source_translation'] = {
        'certified_prefix_used': list(prefix), 'total': total, 'cofactor': cofactor,
        'selected_state_formula': '(3^(L+7)+871639)/2^21',
        'time_from_two_z': 15, 'time_from_z': 14,
        'finite_source_control': {'r': 4, 'L': L},
        'uniform_prefix_dependency': 'research_directions/interior-block-phase-defects/INTERIOR_BLOCKS.md',
        'all_selected_sources_covered': False,
    }


def main():
    graph_controls()
    base_and_logical_controls()
    merger_interface_controls()
    inherited_source_translation_controls()
    files = (
        HERE / 'SUFFICIENT_SET_GLOBAL_BRIDGE.md', Path(__file__),
        HERE / 'PRIMARY_SOURCE_AUDIT.md', HERE / 'primary_source_audit.json',
        HERE / 'report_fragment.tex',
        ROOT / 'research_report/sections/trajectory_bridges.tex',
        ROOT / 'research_report/sections/arithmetic_reductions.tex',
        ROOT / 'research_directions/interior-block-phase-defects/INTERIOR_BLOCKS.md',
    )
    receipt = {
        'status': 'passed', 'assertions': sum(COUNTS.values()),
        'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
        'primary_source': {
            'title': 'Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph',
            'identifier': 'arXiv:1204.3904v2', 'version_date': '2012-04-20',
            'landing_page': 'https://arxiv.org/abs/1204.3904',
            'pdf': 'https://arxiv.org/pdf/1204.3904v2',
            'pdf_sha256': '84f8274c630c73d0886b5352dfcd261a6f9d027a9d474ab0e422234e17a78d8a',
            'directly_viewed_printed_pages': [16, 22, 23],
            'primary_audit': 'primary_source_audit.json',
            'definition_printed_page': 16,
            'theorem': '6.4', 'theorem_printed_page': 22,
            'proof_printed_pages': [22, 23],
            'accessed_date': '2026-12-08',
            'web_pdf_text_and_version_metadata_checked': True,
            'web_screenshot_placeholders_not_claimed_as_visual_inspection': True,
        },
        'sha256': {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in files},
        'scope': {
            'known_sufficient_set_theorem_reconstructed': True,
            'global_induction_bridge_proved_conditionally': True,
            'one_uniform_merger_class_proved': True,
            'all_S_merger_coverage_proved': False,
            'Collatz_proved': False,
            'negative_logical_map_is_a_Collatz_counterexample': False,
            'new_full_nonbase_residual_source_materialized': False,
        },
    }
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': receipt['status'], 'assertions': receipt['assertions'],
                      'bindings': len(receipt['sha256']),
                      'residual_vertices': 12, 'residual_colored_edges': 19,
                      'uniform_merger_class': 'k=4 mod48'}))


if __name__ == '__main__':
    main()
