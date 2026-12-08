#!/usr/bin/env python3
"""Fresh exact finite controls after workspace recovery.

The written proofs carry the uniform conclusions. Arbitrary L controls
are formal affine paths; only the r=4 replay is an actual source orbit.
No old unpublished receipt or count is reused.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASELINE = 'e731a87a42f0c29361c10958a13299b836807c8e'
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
COUNTS = Counter()


def check(condition, group):
    COUNTS[group] += 1
    assert condition, (group, COUNTS[group])


def barrier(L, i):
    # floor((L+i+2)*log_2(3)) by exact integer bit length.
    return (3 ** (L + i + 2)).bit_length() - 1 - L - 7


def formal_controls():
    records = []
    for L in (163, 201, 325, 901, 1501, 3501, 6001):
        n, p, total = 17 * L // 8, len(P), 0
        m = n - p
        d = 3 * m // 4
        q = p + d
        y = F(3 ** (L + 2) + 13, 128)
        C = 13
        for value in P:
            C = 3 * C + 2 ** (total + 7)
            total += value
            y = (3 * y + 1) / 2 ** value
        yp = y
        gp = F(3 ** (L + p + 2), 2 ** (L + 7 + total))
        ep = F(2 ** L * C, 3 ** (L + p + 2))
        check(total == 51, 'formal_prefix')
        check(yp == gp * (2 ** L + ep), 'formal_prefix')
        check(gp > 24, 'formal_prefix')
        check(barrier(L, p) - 51 >= 50, 'formal_prefix')
        check(yp > 2 ** L - 1, 'formal_prefix')
        check(n <= 3 * L - 2 and m >= 330, 'formal_prefix')
        e, g, carry = ep, gp, F(0)
        previous_delta = barrier(L, p) - 51
        for h in range(1, 97):
            e += F(1, 3) / g
            y = (3 * y + 1) / 2
            g *= F(3, 2)
            carry += F(1, 3) / g
            delta = barrier(L, p + h) - (51 + h)
            check(g == gp * F(3, 2) ** h, 'formal_affine_identities')
            check(y == F(3, 2) ** h * (yp + 1) - 1, 'formal_affine_identities')
            check(y == g * (2 ** L + e), 'formal_affine_identities')
            check(carry == F(2, 3) / gp * (1 - F(2, 3) ** h),
                  'formal_carry_identity')
            check(delta - previous_delta in (0, 1), 'formal_integer_barriers')
            check(delta >= 50 and y > 2 ** L - 1 and g > 1,
                  'formal_integer_barriers')
            previous_delta = delta
        full_carry = F(2, 3) / gp * (1 - F(2, 3) ** d)
        check(full_carry < F(1, 36) < F(m, 60), 'formal_full_cut')
        check(barrier(L, n) - (51 + m) >= 50, 'formal_full_cut')
        # Deliberately test short final truncations as well as the declared
        # full exposed cut. Every statistic uses the original partition.
        cuts = sorted(set([p, p + 1, p + 2, p + 3, p + 4,
                           min(q, p + 80), q]))
        last_stats = None
        for cut in cuts:
            a, bstar, short, count = p, 0, 0, 0
            covered = 0
            while a <= cut:
                entry = barrier(L, a) - (51 + a - p)
                stop = a + entry + 1
                b = min(stop, cut + 1)
                c = b - 1
                ell = c - a
                u = barrier(L, a) - (51 + c - p)
                check(u >= 0 and u + ell == entry >= 50,
                      'formal_renewal_data')
                check(ell + 1 >= 51 or b == cut + 1,
                      'formal_renewal_data')
                bstar += int(ell <= 3 and u + ell <= 4)
                short += int(ell + 1 <= 4)
                covered += ell + 1
                count += 1
                a = b
            check(bstar == 0, 'formal_renewal_counts')
            check(short <= 1, 'formal_renewal_counts')
            check(covered == cut - p + 1, 'formal_renewal_counts')
            if cut == q:
                last_stats = {'cut': q, 'blocks': count,
                              'expensive_blocks': bstar, 'short_blocks': short}
        records.append({'L': L, 'n': n, 'm': m, 'formal_visits_checked': 96,
                        'cut_controls': len(cuts), 'full_cut': last_stats,
                        'actual_source_claimed': False})
    return records


def base_actual_control():
    r = 4
    L = 2 * 3 ** r + 1
    znum = 3 ** (L + 2) + 13
    check(znum % 128 == 0, 'actual_base_source')
    y = znum // 128
    values = []
    for _ in range(17):
        v = 3 * y + 1
        a = (v & -v).bit_length() - 1
        values.append(a)
        if len(values) == 17:
            before = y
            formal_next = (3 * before + 1) // 2
        y = v >> a
    check(tuple(values[:16]) == P, 'actual_base_source')
    check(values[16] == 2, 'actual_base_source')
    check(formal_next == 2 * y, 'actual_base_source')
    check(formal_next % 2 == 0 and y % 2 == 1, 'actual_base_source')
    return {'r': r, 'L': L, 'actual_valuation_after_P': values[16],
            'formal_index_17_is_even': True,
            'scope': 'Only the first17 valuations are replayed here.'}


def transcription_constants():
    lam = F(211, 19440)
    weights = (100304, 79648, 58048, 44592, 20652, 12821)
    minimum_levels = [(3 ** ell).bit_length() - 1 for ell in range(4)]
    check(minimum_levels == [0, 1, 3, 4], 'terminal_transcription')
    maxima = []
    for sigma in range(10):
        candidates = [(max(F(0), (F(3, 2) ** ell - F(2, 3))
                                  / max(2 ** sigma, 3 ** ell)
                                  - lam * (ell + 1)), ell)
                      for ell in range(4) if minimum_levels[ell] <= sigma]
        value, ell = max(candidates)
        check(value == (F(weights[sigma], 311040) if sigma < 6 else 0),
              'terminal_transcription')
        if sigma < 6:
            maxima.append(ell)
    check(maxima == [0, 1, 1, 2, 2, 3], 'terminal_transcription')
    check(lam - F(65, 6144) == F(683, 2488320), 'terminal_transcription')
    slope = F(34703, 1800000) - lam * F(3, 4) - (F(1, 3) - lam) / 29
    constant = F(12194703, 1800000) + lam
    check(slope == F(3353, 176175000), 'terminal_transcription')
    check(constant == F(329784481, 48600000), 'terminal_transcription')
    check(constant / slope == F(9563749949, 26824), 'terminal_transcription')
    check(slope * 356538 - constant == F(25363, 1409400000),
          'terminal_transcription')
    check(slope * 356537 - constant < 0, 'terminal_transcription')
    wslope = F(34703, 1800000) - F(2532 + 3400, 311040)
    check(wslope == F(5053, 24300000), 'terminal_transcription')
    check(wslope * 32633 - constant == F(19, 200000), 'terminal_transcription')
    check(wslope * 32632 - constant < 0, 'terminal_transcription')
    check(17 * (2 * 3 ** 12 + 1) // 8 - 16 == 2258610,
          'terminal_transcription')
    # The fragment is checked for the exact table data as a transcription
    # control; the uniform inequalities are justified by the written proof.
    fragment = (HERE / 'terminal_depth_report_fragment.tex').read_text()
    check(all(str(w) in fragment for w in weights), 'transcription_text')
    check('356538' in fragment and '32633' in fragment, 'transcription_text')


def main():
    formal = formal_controls()
    base = base_actual_control()
    transcription_constants()
    bound = [HERE / 'PROOF_COMPLETION_CONTRACT.md',
             HERE / 'report_fragment.tex',
             HERE / 'terminal_depth_report_fragment.tex', Path(__file__),
             ROOT / 'research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md',
             ROOT / 'research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md']
    receipt = {
        'schema_version': 1, 'status': 'passed', 'date': '2026-12-08',
        'published_baseline': BASELINE,
        'recovery': 'Fresh reconstruction and run; unavailable61b44857 receipt is not reused.',
        'assertions': sum(COUNTS.values()), 'categories': dict(COUNTS),
        'formal_controls': formal, 'actual_base_control': base,
        'sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in bound},
        'scope': {
            'relative_closure_has_written_proof': True,
            'formal_carry_without_crossing_has_written_proof': True,
            'uniform_source_count_proved': False,
            'universal_coverage_proved': False,
            'collatz_conjecture_proved': False,
            'formal_paths_claimed_actual': False,
            'nonbase_source_materialized': False,
            'historical_suites_replayed': False,
            'new_lean_replay': False,
            'old_unpublished_assertion_count_reused': False,
        },
    }
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': receipt['status'], 'assertions': receipt['assertions'],
                      'categories': receipt['categories'],
                      'formal_L_cases': len(formal)}, indent=2))


if __name__ == '__main__':
    main()
