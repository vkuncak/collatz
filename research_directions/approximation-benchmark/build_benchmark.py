#!/usr/bin/env python3
"""One exact finite record in tree, reconstruction, phase and carry coordinates.

No floating-point decision, infinite-tail assumption, or uniform orbit claim.
Only the frozen formal witness is input; other controls are reconstructed.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json

COUNTS = Counter()
CENTERS = (F(1), F(5), F(7), F(5, 3))
WITNESS = 'research_directions/residual-parameter-cylinders/receipt.json'
WITNESS_HASH = '9e7696fa37c729b185529f0add11af4f4a41a685a2122cd6a23f9904220fb22d'


def check(value, label):
    if not value:
        raise AssertionError(label)
    COUNTS[label] += 1


def val(x, p):
    x = F(x)
    if not x:
        return None
    def integer(a):
        a = abs(a)
        e = 0
        while a % p == 0:
            a //= p
            e += 1
        return e
    return integer(x.numerator) - integer(x.denominator)


def pack(x):
    x = F(x)
    return {'numerator': str(x.numerator), 'denominator': str(x.denominator)}


def height(x):
    x = F(x)
    return max(abs(x.numerator), x.denominator)


def positions(word):
    result = [0]
    for a in word:
        result.append(result[-1] + a)
    return result


def offset(word):
    B = S = 0
    for a in word:
        B = 3 * B + (1 << S)
        S += a
    independent = sum(3 ** (len(word) - 1 - i) * (1 << s)
                      for i, s in enumerate(positions(word)[:-1]))
    check(B == independent, 'affine_vs_weighted_numerator')
    return B


def actual_word(source, length):
    word, x = [], source
    for _ in range(length):
        a = val(3 * x + 1, 2)
        word.append(a)
        x = (3 * x + 1) >> a
    return word


def reconstruction(residue, k, known=None):
    """Certify a minimum inside the strict uniqueness window, else bounds."""
    modulus = 1 << k
    residue %= modulus
    bound = isqrt((modulus - 1) // 2)
    old_r, r, old_t, t = modulus, residue, 0, 1
    candidates = [F(residue), F(residue - modulus)]
    while r > bound:
        if t and gcd(t, modulus) == 1:
            candidates.append(F(r, t))
        q = old_r // r
        old_r, r, old_t, t = r, old_r - q * r, t, old_t - q * t
    candidate = None
    if t and abs(t) <= bound and gcd(r, t) == 1 and gcd(t, modulus) == 1:
        candidate = F(r, t)
        candidates.append(candidate)
    if known is not None:
        candidates.append(F(known))
    for x in candidates:
        check(x.denominator % 2 == 1 and
              (x.numerator - residue * x.denominator) % modulus == 0,
              'reconstruction_candidate_congruence')
    upper = min(candidates, key=lambda x: (height(x), x.denominator, x.numerator))
    if candidate is not None:
        check(height(candidate) <= bound and 2 * height(candidate) ** 2 < modulus,
              'reconstruction_strict_uniqueness')
        check(upper == candidate, 'unique_candidate_is_best_tested')
    if k <= 10:
        exhaustive = []
        for q in range(1, bound + 1, 2):
            for p in range(-bound, bound + 1):
                if gcd(p, q) == 1 and (p - residue * q) % modulus == 0:
                    exhaustive.append(F(p, q))
        check(exhaustive == ([] if candidate is None else [candidate]),
              'reconstruction_independent_primitive_pairs')
    return {
        'precision_bits': k, 'residue': str(residue),
        'strict_symmetric_budget': str(bound),
        'height_minimum_certified': candidate is not None,
        'height_lower_bound': str(height(candidate) if candidate is not None else bound + 1),
        'height_upper_bound': str(height(upper)), 'upper_witness': pack(upper),
        'unique_window_candidate': pack(candidate) if candidate is not None else None,
        'denominator_three_witness': upper.denominator in (1, 3),
        'infinite_address_identified': False,
    }


def phase_row(source, n, S, B, x, center):
    u, d = center.numerator, center.denominator
    completion = -F(d * B + u * (1 << S), d * 3 ** n)
    error = F(source) - completion
    check(error == F(1 << S, 3 ** n) * (x + center), 'phase_error_transport')
    e = val(error, 2)
    cross = source * completion.denominator - completion.numerator
    check(e is not None and e >= 0 and (1 << e) <= abs(cross),
          'cleared_height_precision_bound')
    row = {'center': pack(center), 'completion': pack(completion),
           'height': str(height(completion)), 'source_precision': e,
           'source_error': pack(error), 'cleared_source_error': str(cross)}
    if x.denominator == 1 and x.numerator % 2:
        Z = d * x.numerator + u
        eZ, vZ = val(Z, 2), val(Z, 3)
        tau = min(n, vZ)
        check(completion.denominator == d * 3 ** (n - tau),
              'phase_reduced_denominator')
        check(e == S + eZ, 'phase_full_precision')
        row.update(shifted_numerator=str(Z), shift_v2=eZ, shift_v3=vZ,
                   ternary_cancellation=tau,
                   cofactor_away_from_2_3=str(Z // ((1 << eZ) * 3 ** vZ)))
    return row


def prefix_row(name, source, target, word, require_actual, prior=None):
    n = len(word)
    pos = positions(word)
    S, B = pos[-1], offset(word)
    x = F(source)
    first_invalid, all_targets = None, x >= target
    for i, a in enumerate(word, 1):
        x = (3 * x + 1) / (1 << a)
        if first_invalid is None and (x.denominator != 1 or x.numerator % 2 != 1):
            first_invalid = i
        all_targets = all_targets and x >= target
    check(x == F(3 ** n * source + B, 1 << S), 'iterated_endpoint_vs_affine')
    actual = first_invalid is None
    if require_actual:
        check(actual, 'actual_prefix_guard')
    k = S + 1
    modulus = 1 << k
    source_residue = ((1 << S) - B) * pow(3 ** n, -1, modulus) % modulus
    check((source % modulus == source_residue) == actual,
          'full_source_congruence_iff_actual_word')
    code = sum(1 << p for p in pos)  # terminal odd bit is included
    b = (-3 * code) % modulus
    while not b or b % 3 == 0:
        b += modulus
    eta = (b + 3 * code) // modulus
    check(eta in (2, 4), 'full_odd_tree_anchor')
    xi = F(2 * eta - 1, 3)
    g = F((modulus * eta) - (3 * B + (1 << S)), 3 ** (n + 1))
    check(g == F(1 << S, 3 ** n) * xi - F(B, 3 ** n),
          'tree_shortcut_vs_odd_completion')
    check(g - source == F(1 << S, 3 ** n) * (xi - x), 'tree_source_error')
    if actual:
        check(g == source or val(g - source, 2) >= k, 'tree_complete_source_precision')
    else:
        check(g != source and val(g - source, 2) < k, 'formal_word_missing_source_bits')
    phases = [phase_row(source, n, S, B, x, c) for c in CENTERS]
    transitions = []
    if n and actual:
        oldS, oldB = pos[-2], offset(word[:-1])
        oldx = F(3 ** (n - 1) * source + oldB, 1 << oldS)
        pairs = [(c, c) for c in CENTERS] + [(F(1), F(5)), (F(5), F(7)), (F(7), F(5))]
        for c, cp in pairs:
            a = word[-1]
            r0 = F(oldB + c * (1 << oldS), 3 ** (n - 1))
            r1 = F(B + cp * (1 << S), 3 ** n)
            Delta = (c.denominator * cp.denominator
                     - 3 * c.numerator * cp.denominator
                     + (1 << a) * cp.numerator * c.denominator)
            tau0 = min(n - 1, val(c.denominator * oldx + c.numerator, 3))
            tau1 = min(n, val(cp.denominator * x + cp.numerator, 3))
            determinant = r1.numerator * r0.denominator - r0.numerator * r1.denominator
            exponent = n - 1 - tau0 - tau1
            predicted = F((1 << oldS) * Delta) * (F(3) ** exponent)
            check(determinant == predicted, 'adjacent_primitive_determinant')
            check((determinant == 0) == (Delta == 0), 'same_approximant_iff_zero_defect')
            transitions.append({'from_center': pack(c), 'to_center': pack(cp), 'a': a,
                                'integer_defect': str(Delta), 'tau_before': tau0,
                                'tau_after': tau1, 'primitive_determinant': str(determinant),
                                'approximant_changed': bool(Delta)})
    return {'name': name, 'source': str(source), 'original_target': str(target),
            'odd_steps': n, 'division_total': S, 'shortcut_precision_bits': k,
            'word': list(word), 'ordered_numerator': str(B), 'endpoint': pack(x),
            'actual_prefix': actual, 'first_invalid_odd_checkpoint': first_invalid,
            'all_odd_checkpoints_at_least_original_target': all_targets,
            'source_residue_mod_full_precision': str(source_residue),
            'tree': {'least_index': str(b), 'shortcut_anchor': eta,
                     'odd_anchor': pack(xi), 'completion': pack(g),
                     'height': str(height(g)), 'source_precision': val(g - source, 2),
                     'equals_source': g == source},
            'source_reconstruction': reconstruction(source, k, known=source) if actual else None,
            'address_reconstruction': reconstruction(code, k) if actual else None,
            'formal_word_code': str(code), 'phases': phases,
            'last_transition': transitions}


def labelled_control(name, source, word, labels):
    check(len(labels) == len(word) + 1, 'labelled_control_shape')
    x, S, B, previous = source, 0, 0, None
    completions, states, edges = set(), [source], set()
    distinct_rows, changes = [], 0
    for i, c in enumerate(labels):
        R = F(B + c * (1 << S), 3 ** i)
        check(F(source) + R == F(1 << S, 3 ** i) * (x + c),
              'labelled_completion_error')
        if previous != R:
            determinant = None if previous is None else (
                R.numerator * previous.denominator - previous.numerator * R.denominator)
            distinct_rows.append({'first_checkpoint': i, 'R': pack(R),
                                  'source_completion': pack(-R), 'height': str(height(R)),
                                  'source_precision': val(source + R, 2),
                                  'primitive_determinant_from_previous':
                                      None if determinant is None else str(determinant)})
        completions.add(R)
        if i < len(word):
            a, cp = word[i], labels[i + 1]
            xp = (3 * x + 1) >> a
            check(val(3 * x + 1, 2) == a and xp >= source,
                  'labelled_actual_original_target_guard')
            delta = 1 + (1 << a) * cp - 3 * c
            changes += bool(delta)
            edges.add((x, xp, a, c, cp))
            B, S, x = 3 * B + (1 << S), S + a, xp
            states.append(x)
        previous = R
    check(len(distinct_rows) == changes + 1, 'zero_plateaus_counted_once')
    return {'name': name, 'source': str(source), 'word': word,
            'labels': [pack(c) for c in labels], 'transition_visits': len(word),
            'nonzero_defects': changes, 'distinct_completed_rationals': len(completions),
            'distinct_labelled_state_edges': len(edges), 'distinct_states': len(set(states)),
            'completion_changes': distinct_rows,
            'all_states_at_least_original_target': True}


def residual(r, n=None):
    L = 2 * 3 ** r + 1
    N = (1 << L) - 1
    c = 13 if r % 2 == 0 else 29
    H = (3 ** (L + 2) + c) // 64
    check(64 * H == 3 ** (L + 2) + c, 'residual_integer_formula')
    b = val(H, 2)
    z = H >> b
    T0, A = L + 6 + b, L + 2
    if n is None:
        n = 17 * L // 8
    U = [(3 ** (A + i)).bit_length() - 1 - T0 for i in range(n + 1)]
    x = N
    for _ in range(T0):
        x = (3 * x + 1) // 2 if x % 2 else x // 2
        check(x >= N, 'canonical_original_target_guard')
    check(x == z, 'canonical_source_reconstruction')
    return {'r': r, 'L': L, 'N': N, 'z': z, 'T0': T0, 'A': A, 'n': n, 'U': U}


def maximum(word, U, n, s, suffix=()):
    pos = positions(word)
    p, end, terminal = len(word), n - len(suffix), s - sum(suffix)
    seq = pos + [min(U[i], terminal - end + i) for i in range(p + 1, end)] + [terminal]
    for a in suffix:
        seq.append(seq[-1] + a)
    result = [b - a for a, b in zip(seq, seq[1:])]
    check(all(a >= 1 for a in result) and all(t <= U[i] for i, t in enumerate(seq)),
          'sharp_maximum_feasibility')
    return result, offset(result)


def cells_and_certificates(data, actual, stored):
    r, n, U, N, z = (data[k] for k in ('r', 'n', 'U', 'N', 'z'))
    p, k, s = 16, 9, U[n]
    pre = actual[:p]
    t, Bpre = sum(pre), offset(pre)
    x = (3 ** p * z + Bpre) >> t
    m, u = n - p, s - t
    maxima, max_full = maximum(pre, U, n, s)
    middle_max = offset(maxima[p:])
    Lambda = F(3 ** m, 1 << u)
    Gamma = F(3 ** (data['A'] + n), 1 << (data['T0'] + s))
    A = F(middle_max, 1 << u)
    lower = 1 + Lambda
    upper = A - Gamma * F(7 * k - 1, 3)
    W = upper - lower
    check(W > 0 and m >= 7 * k + 1 and u - m >= 4 * k, 'central_band_feasibility')
    left, right = Lambda * x + lower + W / 3, Lambda * x + lower + 2 * W / 3
    first = -((-left.numerator) // left.denominator)
    last = right.numerator // right.denominator
    allowed = [Y for Y in range(first, last + 1) if Y >= N and Y % 2 and Y % 3]
    check(len(allowed) >= 3, 'central_band_has_predeclared_samples')
    chosen = [allowed[i] for i in (0, (len(allowed) - 1) // 2, len(allowed) - 1)]
    cell_rows = []
    for Y in chosen:
        backwards, Z = [], Y
        for _ in range(k):
            a = {1: 2, 2: 3, 4: 2, 5: 3, 7: 4, 8: 5}[Z % 9]
            Z = ((1 << a) * Z - 1) // 3
            backwards.append(a)
            check(Z >= Y and Z % 2 and Z % 3, 'central_cell_backward_guard')
        suffix = list(reversed(backwards))
        mm, uu = m - k, u - sum(suffix)
        D = (Z << uu) - 3 ** mm * x
        full_max_word, _ = maximum(pre, U, n, s, suffix)
        upperD = offset(full_max_word[p:n-k])
        lowerD = 3 ** mm - (1 << mm)
        check(lowerD < D < upperD, 'central_cell_fixed_suffix_retained')
        endpoint = F(3 ** k * Z + offset(suffix), 1 << sum(suffix))
        check(endpoint == Y, 'central_cell_suffix_exact_endpoint')
        cell_rows.append({'Y': str(Y), 'offset_from_linear_endpoint': pack(Y - Lambda * x),
                          'suffix': suffix, 'suffix_start': str(Z),
                          'middle_length': mm, 'middle_total': uu,
                          'required_middle_numerator': str(D),
                          'middle_lower': str(lowerD), 'middle_upper': str(upperD),
                          'all_intermediate_source_bits_verified': False,
                          'status': 'formal retained cell, not an actual joining word'})
    result = {'r': r, 'original_target': str(N), 'normalized_source': str(z),
              'n': n, 'critical_total': s, 'prefix': pre, 'prefix_total': t,
              'prefix_endpoint': str(x), 'full_prefix_source_bits': t + 1,
              'suffix_depth': k, 'Lambda': pack(Lambda), 'Gamma': pack(Gamma),
              'upper_normalized_offset': pack(A), 'central_band_width': pack(W / 3),
              'central_band_endpoints': [pack(left), pack(right)],
              'eligible_central_endpoints': len(allowed),
              'selection': 'first, lower median, last odd nonmultiple of 3 in central third',
              'cells': cell_rows}
    if r == 4:
        Y = int(stored['endpoint'])
        suffix = stored['suffix_chronological']
        required = (Y << s) - 3 ** n * z
        certificates = []
        for fixed in (suffix, []):
            for q in (16, 18, 19, 31, 32):
                maxword, upperB = maximum(actual[:q], U, n, s, fixed)
                margin = F(upperB - required, 1 << s)
                expected = q >= (19 if fixed else 32)
                check((margin < 0) == expected, 'frozen_J71_exclusion_boundary')
                baseword, baseB = maximum(actual[:16], U, n, s, fixed)
                basepos, nextpos = positions(baseword), positions(maxword)
                loss = sum(3 ** (n - 1 - i) * ((1 << basepos[i]) - (1 << nextpos[i]))
                           for i in range(n))
                check(loss == baseB - upperB and loss >= 0, 'upper_loss_vs_recomputed_maximum')
                for c in CENTERS:
                    Kmax = c.denominator * baseB + c.numerator * ((1 << s) - 3 ** n)
                    Kreq = c.denominator * required + c.numerator * ((1 << s) - 3 ** n)
                    check(Kmax - Kreq == c.denominator * (baseB - required),
                          'same_candidate_center_vs_carry_headroom')
                certificates.append({'fixed_suffix': bool(fixed), 'prefix': q,
                                     'complete_source_bits': sum(actual[:q]) + 1,
                                     'upper_endpoint_minus_Y': pack(margin),
                                     'excluded': margin < 0, 'loss_from_prefix16': pack(F(loss, 1 << s))})
        result['J71_certificates'] = certificates
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument('--output-dir', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    witness_path = args.repo / WITNESS
    check(sha256(witness_path.read_bytes()).hexdigest() == WITNESS_HASH, 'frozen_input_hash')
    archive = json.loads(witness_path.read_text())
    found = []
    def walk(value):
        if isinstance(value, dict):
            if value.get('name') == 'r4_J71_depth9_cross_branch':
                found.append(value)
            for item in value.values(): walk(item)
        elif isinstance(value, list):
            for item in value: walk(item)
    walk(archive)
    check(len(found) == 1, 'unique_frozen_formal_witness')
    formal = [a for a, count in found[0]['formal_word_rle'] for _ in range(count)]
    rows, controls, labelled = [], [], []
    def add(name, source, target, word, cuts, actual=True):
        for cut in sorted(set(cuts)):
            rows.append(prefix_row(f'{name}:n{cut}', source, target, word[:cut], actual))
    for source in (3, 5, 7, 27):
        word, x = [], source
        while x != 1:
            a = val(3 * x + 1, 2)
            word.append(a)
            x = (3 * x + 1) >> a
        add(f'small{source}', source, source, word,
            [0, 1, 2, len(word) - 1, len(word)] if len(word) >= 2 else [0, 1])
    r4, r5 = residual(4), residual(5)
    w4, w5 = actual_word(r4['z'], 32), actual_word(r5['z'], 661)
    add('r4_actual', r4['z'], r4['N'], w4, (0, 16, 18, 19, 31, 32))
    add('r5_actual', r5['z'], r5['N'], w5, (0, 16, 660, 661))
    add('r4_formal_J71', r4['z'], r4['N'], formal, (16, 17, 18, 19, len(formal)), False)
    for k in (1, 2, 4, 8):
        z = (1 << (3 * k + 1)) - 5
        word = actual_word(z, 2 * k + 1)
        check(word == [1, 2] * k + [3], 'shadow_exact_word')
        add(f'shadow{k}', z, z, word, (0, 1, 2, 2 * k, 2 * k + 1))
        labelled.append(labelled_control(f'shadow{k}', z, word[:2*k],
                         [F(5 if i % 2 == 0 else 7) for i in range(2*k+1)]))
    for k in (0, 1, 2, 4, 8):
        z = ((1 << (6 * k + 5)) - 11) // 3
        word = actual_word(z, 4 * k + 4)
        check(word == [1] + [1, 2] * (2 * k + 1) + [3], 'reset_exact_word')
        check(val(z + 1, 2) == 3 and val((3 * z + 1) // 2 + 5, 2) == 6 * k + 4,
              'reset_fixed_incoming_unbounded_outgoing')
        add(f'reset{k}', z, z, word, (0, 1, 2, 4 * k + 3, 4 * k + 4))
        labelled.append(labelled_control(f'reset{k}', z, word[:4*k+3],
                         [F(1)] + [F(5 if i % 2 == 0 else 7) for i in range(4*k+3)]))
    add('positive_cycle', 1, 1, [2] * 16, (0, 1, 2, 8, 16))
    labelled.append(labelled_control('positive_cycle', 1, [2]*16, [F(1)]*17))
    stored = json.loads((args.repo / 'research_directions/residual-prefix-suffix/r4_J71_bridge_witness.json').read_text())
    for data, word in ((r4, w4), (r5, w5)):
        controls.append(cells_and_certificates(data, word, stored))
    actual660 = next(row for row in rows if row['name'] == 'r5_actual:n660')
    actual661 = next(row for row in rows if row['name'] == 'r5_actual:n661')
    check(actual660['division_total'] == 1327 and actual660['actual_prefix'] and
          actual660['all_odd_checkpoints_at_least_original_target'], 'r5_survivor_preserved')
    check(not actual661['all_odd_checkpoints_at_least_original_target'], 'r5_following_descent')
    lastformal = next(row for row in rows if row['name'] == 'r4_formal_J71:n346')
    check(lastformal['first_invalid_odd_checkpoint'] == 17 and
          lastformal['tree']['source_precision'] == 52, 'formal_frozen_precision_preserved')
    payload = {'schema_version': 1, 'status': 'passed',
               'scope': 'Finite exact shared benchmark; retained cells are formal, not actual joins.',
               'centers': [pack(c) for c in CENTERS], 'prefix_records': rows,
               'carry_cells': controls, 'labelled_controls': labelled}
    records_path = args.output_dir / 'benchmark_records.json'
    records_path.write_text(json.dumps(payload, indent=2) + '\n')
    receipt = {'status': 'passed', 'driver_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
               'records_sha256': sha256(records_path.read_bytes()).hexdigest(),
               'input_hashes': {WITNESS: WITNESS_HASH,
                   'research_directions/residual-prefix-suffix/r4_J71_bridge_witness.json':
                   sha256((args.repo / 'research_directions/residual-prefix-suffix/r4_J71_bridge_witness.json').read_bytes()).hexdigest()},
               'arithmetic': 'Exact integers and reduced fractions only.',
               'counts': dict(sorted(COUNTS.items())), 'total_checks': sum(COUNTS.values()),
               'prefix_records': len(rows), 'predeclared_central_cells': sum(len(x['cells']) for x in controls),
               'limits': ['Finite controls only; no uniform height, source selection or descent theorem.',
                          'No primality or factorization claims for large cofactors.',
                          'Minimum height certified only inside the strict uniqueness window; otherwise bounds.',
                          'No infinite parity address inferred from finite reconstruction.',
                          'Formal controls do not receive actual-orbit reconstruction claims.']}
    (args.output_dir / 'benchmark_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({key: receipt[key] for key in ('status', 'total_checks', 'prefix_records', 'predeclared_central_cells')}, indent=2))


if __name__ == '__main__':
    main()
