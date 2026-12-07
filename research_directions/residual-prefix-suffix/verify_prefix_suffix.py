#!/usr/bin/env python3
"""Exact experiments for prescribed-source forward/backward bridge pruning."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import argparse
import json
import time


CHECKS = Counter()


def require(test, name):
    if not test:
        raise AssertionError(name)
    CHECKS[name] += 1


def integer_hash(x):
    sign = b'-' if x < 0 else b'+'
    x = abs(x)
    return sha256(sign+x.to_bytes(max(1, (x.bit_length()+7)//8), 'big')).hexdigest()


def v2(x):
    return (x & -x).bit_length() - 1


def odd_above_ratio(num, exp):
    q = num >> exp
    return 2 * ((q + 1) // 2) + 1


class Bridge:
    def __init__(self, U, p, t, x, max_m):
        self.U = U
        self.p, self.t, self.x = p, t, x
        self.bar = [U[p+i]-t for i in range(max_m+1)]
        self.slack = [self.bar[i]-i for i in range(max_m+1)]
        self.p3 = [1]
        self.anchor = [1]
        for i in range(1, max_m+1):
            self.p3.append(3*self.p3[-1])
            self.anchor.append(3*self.anchor[-1] + (1 << self.bar[i]))

    def lower(self, m):
        return self.p3[m] - (1 << m)

    @lru_cache(maxsize=None)
    def upper(self, m, u):
        if m == 0:
            return 0
        if not (m <= u <= self.bar[m]):
            raise ValueError((m, u, self.bar[m]))
        c = u-m
        # S_0 is fixed at zero even if the coefficient barrier has slack.
        h = bisect_right(self.slack, c, 1, m)-1
        q = m-h-1
        return (self.p3[q]*self.anchor[h]
                + (1 << (c+h+1))*(self.p3[q]-(1 << q)))

    def admissible(self, m, u, D):
        if m == 0:
            return u == 0 and D == 0
        return (m <= u <= self.bar[m]
                and self.lower(m) <= D <= self.upper(m, u))

    def last_prefix_sums(self, m, u, D):
        """Exactly those final sums whose child passes both extremal bounds."""
        if m <= 1 or not self.admissible(m, u, D) or D % 3 == 0:
            return range(0)
        lo = m-1
        hi = min(u-1, self.bar[m-1])
        room = D-3*self.lower(m-1)
        if room <= 0:
            return range(0)
        hi = min(hi, room.bit_length()-1)
        if lo > hi:
            return range(0)
        # 3*upper(m-1,w)+2^w is strictly increasing in w.
        left, right = lo, hi+1
        while left < right:
            mid = (left+right)//2
            if 3*self.upper(m-1, mid)+(1 << mid) >= D:
                right = mid
            else:
                left = mid+1
        lo = left
        parity = 0 if D % 3 == 1 else 1
        lo += (parity-lo) % 2
        return range(lo, hi+1, 2)

    def search(self, m, u, D, depth, node_limit=2000000,
               first_witness=False, trace=False):
        counts = Counter()
        frontier = []
        solutions = []
        audit = []
        complete = True

        def visit(mm, uu, dd, rev):
            nonlocal complete
            record = {'reverse_valuations': list(rev), 'm': mm, 'u': uu}
            if trace:
                audit.append(record)
            counts['nodes'] += 1
            if counts['nodes'] > node_limit:
                complete = False
                record['reason'] = 'node_limit_unresolved'
                return False
            if not self.admissible(mm, uu, dd):
                counts['interval_reject'] += 1
                record['reason'] = 'outside_exact_extremal_interval'
                return False
            if mm == 0:
                solutions.append(tuple(reversed(rev)))
                record['reason'] = 'exact_solution'
                return True
            if mm == 1:
                if dd == 1:
                    solutions.append((uu,)+tuple(reversed(rev)))
                    record['reason'] = 'exact_solution'
                    return True
                else:
                    counts['one_step_reject'] += 1
                    record['reason'] = 'one_step_numerator_not_one'
                return False
            if dd % 3 == 0:
                counts['ternary_reject'] += 1
                record['reason'] = 'remaining_endpoint_divisible_by_three'
                return False
            if len(rev) == depth:
                frontier.append((mm, uu, dd, rev))
                record['reason'] = 'unresolved_middle_at_requested_depth'
                return True
            choices = self.last_prefix_sums(mm, uu, dd)
            if not choices:
                counts['last_interval_reject'] += 1
                record['reason'] = 'empty_last_sum_interval'
            else:
                record.update(reason='branch', w_start=choices.start,
                              w_stop_exclusive=choices.stop, w_step=choices.step)
            found = False
            for w in reversed(choices):
                dprev = (dd-(1 << w))//3
                found = visit(mm-1, w, dprev, rev+(uu-w,)) or found
                if not complete or (first_witness and found):
                    break
            return found

        visit(m, u, D, ())
        return {'complete': complete, 'counts': counts,
                'frontier': frontier, 'solutions': solutions, 'trace': audit}


def residual(r, n):
    L = 2*3**r+1
    N = (1 << L)-1
    c = 29 if r % 2 else 13
    H = (3**(L+2)+c)//64
    b = v2(H)
    z = H >> b
    T0 = L+6+b
    power = 3**(L+2)
    U = []
    for i in range(n+1):
        U.append(power.bit_length()-1-T0)
        power *= 3
    return L, N, b, z, U


def prefix(z, p):
    vals = []
    states = [z]
    sums = [0]
    for _ in range(p):
        w = 3*states[-1]+1
        a = v2(w)
        vals.append(a)
        sums.append(sums[-1]+a)
        states.append(w >> a)
    return vals, states, sums


def compositions(total, parts, word=()):
    if parts == 1:
        yield word+(total,)
        return
    for a in range(1, total-parts+2):
        yield from compositions(total-a, parts-1, word+(a,))


def word_numerator(word):
    B = S = 0
    for a in word:
        B = 3*B+(1 << S)
        S += a
    return B


def greedy_decode(D, m, u):
    """Unique formal numerator decoder; barriers are checked separately."""
    if m == 0:
        return () if u == 0 and D == 0 else None
    if u < m:
        return None
    word = []
    while m > 1:
        diff = D-3**(m-1)
        if diff <= 0 or diff % 2:
            return None
        a = v2(diff)
        if a < 1 or u-a < m-1:
            return None
        word.append(a)
        D = diff >> a
        m, u = m-1, u-a
    return tuple(word)+(u,) if D == 1 and u >= 1 else None


def word_obeys(word, U):
    S = 0
    for i, a in enumerate(word, 1):
        S += a
        if S > U[i]:
            return False
    return True


def exhaustive_formal_controls():
    classes = words = tested_numerators = 0
    for A in range(2, 5):
        for initial_slack in range(3):
            T0 = (3**A).bit_length()-1-initial_slack
            U = [(3**(A+i)).bit_length()-1-T0 for i in range(5)]
            bridge = Bridge(U, 0, 0, 1, 4)
            for m in range(1, 5):
                for u in range(m, min(U[m], m+3)+1):
                    represented = {}
                    for word in compositions(u, m):
                        if word_obeys(word, U):
                            D = word_numerator(word)
                            require(D not in represented, 'formal_fixed_total_numerator_injective')
                            represented[D] = word
                            words += 1
                    require(min(represented) == bridge.lower(m), 'exhaustive_exact_minimum')
                    require(max(represented) == bridge.upper(m, u), 'exhaustive_exact_maximum')
                    for D in range(1, max(represented)+3, 2):
                        decoded = greedy_decode(D, m, u)
                        if decoded is not None and not word_obeys(decoded, U):
                            decoded = None
                        require(decoded == represented.get(D), 'greedy_decoder_exact_spectrum')
                        result = bridge.search(m, u, D, m)
                        require(result['complete'], 'complete_small_search_finishes')
                        expected = [] if D not in represented else [represented[D]]
                        require(result['solutions'] == expected and not result['frontier'],
                                'complete_reverse_matches_exhaustive_spectrum')
                        if m > 1 and bridge.admissible(m, u, D):
                            slow = []
                            for w in range(m-1, min(u-1, U[m-1])+1):
                                rem = D-(1 << w)
                                if rem % 3 == 0 and bridge.admissible(m-1, w, rem//3):
                                    slow.append(w)
                            require(list(bridge.last_prefix_sums(m, u, D)) == slow,
                                    'last_sum_interval_matches_direct_enumeration')
                        tested_numerators += 1
                    classes += 1
    Bridge.upper.cache_clear()
    return {'classes': classes, 'feasible_words': words,
            'odd_numerators_tested': tested_numerators}


def survivor_controls():
    rows = []
    for r in range(4, 8):
        L = 2*3**r+1
        objective = 17*L//8
        L, N, b, z, U = residual(r, objective)
        vals, states, sums = [], [z], [0]
        B = 0
        power3 = 1
        near = []
        min_depth = None
        for n in range(1, objective+1):
            old = states[-1]
            v = 3*old+1
            a = v2(v)
            y = v >> a
            B = 3*B+(1 << sums[-1])
            power3 *= 3
            vals.append(a)
            sums.append(sums[-1]+a)
            states.append(y)
            s = sums[-1]
            require(power3*z+B == (y << s), 'actual_control_exact_source_and_oddness')
            block = v >> 1
            shortcut_survives = old >= N
            for _ in range(a):
                shortcut_survives &= block >= N
                block >>= 1
            require(shortcut_survives == (old >= N and y >= N),
                    'all_shortcut_guards_equal_odd_guards')
            if y < N:
                descent = n
                break
            require(s <= U[n], 'actual_control_original_barrier')
            depth = U[n]-s
            if min_depth is None or depth < min_depth:
                min_depth, near = depth, []
            if depth == min_depth:
                Ystar = odd_above_ratio(power3*z, s)
                J = (y-Ystar)//2
                require(y == Ystar+2*J and J >= 0, 'actual_control_terminal_carry')
                near.append((n, s, J))
        else:
            raise AssertionError('control did not descend within previously verified objective')
        require(bool(near), 'near_crossing_actual_control_exists')
        chosen = {near[-1][0]: near[-1]}
        zeros = [row for row in near if row[2] == 0]
        positives = [row for row in near if row[2] > 0]
        if zeros:
            chosen[zeros[-1][0]] = zeros[-1]
        if positives:
            chosen[positives[-1][0]] = positives[-1]
        for n, s, J in sorted(chosen.values()):
            y = states[n]
            for p in sorted({16, n//2}):
                bridge = Bridge(U, p, sums[p], states[p], n-p)
                m, u = n-p, s-sums[p]
                D = (y << u)-bridge.p3[m]*states[p]
                k = min(9, m-1)
                actual_rev = tuple(reversed(vals[n-k:n]))
                Z = audit_suffix(bridge, m, u, D, y, actual_rev, N)
                require(Z == states[n-k], 'actual_suffix_backward_lift_matches_control')
                result = bridge.search(m, u, D, k, first_witness=True)
                require(result['complete'] and (result['frontier'] or result['solutions']),
                        'actual_carry_not_falsely_excluded')
                rows.append({'r': r, 'L': L, 'n': n, 's': s, 'J': J,
                    'known_prefix_length': p, 'reverse_depth': k,
                    'actual_terminal_barrier_depth': U[n]-s,
                    'first_descent_control_n': descent,
                    'original_target_guards': True,
                    'coefficient_display_only': float(Fraction(3**(L+n+2),
                                                            1 << (L+6+b+s))),
                    'search_nodes': result['counts']['nodes']})
            # A fully closed short bridge is checked against the actual suffix.
            p = n-8
            bridge = Bridge(U, p, sums[p], states[p], 8)
            u = s-sums[p]
            D = (y << u)-3**8*states[p]
            result = bridge.search(8, u, D, 8, first_witness=True)
            require(result['complete'] and result['solutions'] == [tuple(vals[p:n])],
                    'closed_short_bridge_recovers_exact_actual_word')
            require(greedy_decode(D, 8, u) == tuple(vals[p:n]),
                    'source_greedy_decoder_replays_actual_word')
            for shift in (2, 4):
                wrong_D = D+(shift << u)
                result = bridge.search(8, u, wrong_D, 8, first_witness=True)
                require(result['complete'] and not result['solutions'] and not result['frontier'],
                        'closed_short_bridge_rejects_wrong_odd_endpoint')
        Bridge.upper.cache_clear()
    require(any(row['r'] == 5 and row['n'] == 660 and row['J'] == 0 for row in rows),
            'known_r5_zero_carry_survivor_retained')
    return rows


def rejection_certificate():
    r, n, p, J, depth = 4, 346, 16, 73, 9
    L, N, b, z, U = residual(r, n)
    s = U[n]
    vals, states, sums = prefix(z, p)
    bridge = Bridge(U, p, sums[-1], states[-1], n-p)
    Ystar = odd_above_ratio(3**n*z, s)
    Y = Ystar+2*J
    m, u = n-p, s-sums[-1]
    D = (Y << u)-3**m*states[-1]
    require(Y % 3 != 0 and bridge.admissible(m, u, D),
            'certificate_passes_interval_and_elementary_mod3')
    result = bridge.search(m, u, D, depth, trace=True)
    require(result['complete'] and not result['frontier'] and not result['solutions'],
            'certificate_excludes_carry_beyond_baselines')
    return {'status': 'rejected', 'r': r, 'n': n, 's': s, 'p': p, 'J': J,
            'depth_limit': depth, 'known_prefix_valuations': vals,
            'source': str(z), 'known_prefix_endpoint': str(states[-1]),
            'terminal_candidate': str(Y), 'required_middle_numerator': str(D),
            'counts': dict(result['counts']), 'complete_rejection_tree': result['trace']}


def audit_suffix(bridge, m, u, D, Y, rev, N):
    Z = Y
    mm, uu, dd = m, u, D
    require(bridge.admissible(mm, uu, dd), 'suffix_initial_middle_interval')
    for a in rev:
        w = uu-a
        require(w in bridge.last_prefix_sums(mm, uu, dd),
                'chosen_suffix_last_sum_in_exact_interval')
        value = (Z << a)-1
        require(value % 3 == 0, 'backward_integer_predecessor')
        Z = value//3
        require(Z > 0 and Z % 2 == 1, 'backward_positive_odd_predecessor')
        dd = (dd-(1 << w))//3
        mm, uu = mm-1, w
        require((Z << uu)-bridge.p3[mm]*bridge.x == dd,
                'backward_bridge_source_identity')
        require(bridge.admissible(mm, uu, dd), 'backward_middle_extremal_bounds')
        require(bridge.t+uu <= bridge.U[bridge.p+mm],
                'backward_original_coefficient_barrier')
        require(Z >= N, 'backward_original_target_guard')
    return Z


INVERSE_MOD9 = {1: 2, 2: 3, 4: 2, 5: 3, 7: 4, 8: 5}


def bounded_reverse_word(Y, k):
    rev = []
    Z = Y
    for _ in range(k):
        a = INVERSE_MOD9[Z % 9]
        value = (Z << a)-1
        require(value % 3 == 0, 'bounded_inverse_integer')
        previous = value//3
        require(previous > 0 and previous % 2 and previous % 3,
                'bounded_inverse_positive_odd_nonmultiple_three')
        require(previous >= Z, 'bounded_inverse_preserves_lower_height')
        rev.append(a)
        Z = previous
    return tuple(rev), Z


def symbolic_frontier_control(bridge, m, u, Ystar, max_J, N, k,
                              gamma_num, coefficient_scale, remaining):
    """Independently construct a good suffix for every candidate in the bulk."""
    require(m >= 7*k+1 and k >= 1, 'symbolic_frontier_horizon')
    require(u-m >= 4*k, 'symbolic_frontier_middle_total_feasible')
    require(3**7 > 2**11, 'symbolic_frontier_seven_step_rounding')
    upper = bridge.upper(m, u)
    bulk = []
    selected = []
    for J in range(max_J+1):
        Y = Ystar+2*J
        if Y % 3 == 0:
            continue
        D = (Y << u)-bridge.p3[m]*bridge.x
        if D < (1 << u)+bridge.p3[m]:
            continue
        if (upper-D)*3*coefficient_scale < gamma_num*(7*k-1):
            continue
        rev, Z = bounded_reverse_word(Y, k)
        v = sum(rev)
        require(2*k <= v <= 5*k, 'symbolic_frontier_suffix_total_range')
        C = word_numerator(tuple(reversed(rev)))
        require(C < 1 << v, 'symbolic_frontier_suffix_offset_below_one')
        mm, uu = m-k, u-v
        require(mm <= uu <= bridge.bar[mm], 'symbolic_frontier_middle_total_range')
        conditional_upper = (3**k*bridge.upper(mm, uu)+(C << uu))
        conditional_lower = (3**k*bridge.lower(mm)+(C << uu))
        require((upper-conditional_upper)*3*coefficient_scale
                < gamma_num*(7*k-1), 'symbolic_frontier_strict_upper_cap_loss')
        require(conditional_lower < (1 << u)+bridge.p3[m],
                'symbolic_frontier_strict_lower_cap')
        require(conditional_lower < D < conditional_upper,
                'symbolic_frontier_strict_middle_interval')
        # Monotonicity reduces the agreement check to the final coordinate.
        i = m-7*k
        require(bridge.bar[i] <= uu-mm+i,
                'symbolic_frontier_matching_extremal_coordinate')
        require(audit_suffix(bridge, m, u, D, Y, rev, N) == Z,
                'symbolic_frontier_constructed_suffix_passes_all_filters')
        require(J in remaining, 'symbolic_frontier_not_rejected_by_reverse_search')
        bulk.append(J)
        if not selected:
            selected.append({'J': J, 'suffix_chronological': list(reversed(rev)),
                             'total': v})
    return {'bulk_carry_count': len(bulk),
            'bulk_carry_min': min(bulk) if bulk else None,
            'bulk_carry_max': max(bulk) if bulk else None,
            'selected_bounded_inverse_witness': selected}


def candidate_experiment(r, p, depth=None, e=0):
    start = time.monotonic()
    Bridge.upper.cache_clear()
    L = 2*3**r+1
    n = 17*L//8
    L, N, b, z, U = residual(r, n)
    s = U[n]-e
    vals, states, sums = prefix(z, p)
    require(all(y >= N for y in states), 'candidate_known_prefix_original_guards')
    require(all(S <= U[i] for i, S in enumerate(sums)),
            'candidate_known_prefix_original_barriers')
    raw = Bridge(U, 0, 0, z, n)
    Ystar = odd_above_ratio(3**n*z, s)
    delta_num = (Ystar << s)-3**n*z
    max_J = (raw.upper(n, s)-delta_num)//(2 << s)
    if depth is None:
        depth = 0
        while 3**depth < max_J+1:
            depth += 1
    bridge = Bridge(U, p, sums[-1], states[-1], n-p)
    m, u = n-p, s-sums[-1]
    counts = Counter()
    passed = []
    exclusions = {'prefix_interval': [], 'terminal_mod3': [], 'backward_test': []}
    witnesses = []
    for J in range(max_J+1):
        Y = Ystar+2*J
        D = (Y << u)-bridge.p3[m]*states[-1]
        counts['initial_candidates'] += 1
        if not bridge.admissible(m, u, D):
            counts['prefix_interval_excluded'] += 1
            exclusions['prefix_interval'].append(J)
            continue
        counts['passed_prefix_interval'] += 1
        if Y % 3 == 0:
            counts['elementary_terminal_mod3_excluded'] += 1
            exclusions['terminal_mod3'].append(J)
            continue
        counts['passed_prefix_interval_and_terminal_mod3'] += 1
        result = bridge.search(m, u, D, depth, first_witness=True)
        counts.update(result['counts'])
        if not result['complete']:
            counts['incomplete_candidates'] += 1
        elif not result['frontier'] and not result['solutions']:
            counts['additional_backward_excluded'] += 1
            exclusions['backward_test'].append(J)
        else:
            passed.append(J)
            counts['frontier_leaves'] += len(result['frontier'])
            if result['frontier']:
                mm, uu, dd, rev = result['frontier'][0]
                Z = audit_suffix(bridge, m, u, D, Y, rev, N)
                require(dd % 3 != 0, 'frontier_endpoint_nonzero_ternary_residue')
                witnesses.append({'J': J, 'suffix_chronological': list(reversed(rev)),
                    'middle_length': mm, 'middle_total': uu,
                    'middle_numerator_sha256': integer_hash(dd),
                    'middle_endpoint_sha256': integer_hash(Z)})
    require(counts['incomplete_candidates'] == 0, 'candidate_search_no_limit_reached')
    symbolic = None
    if e == 0:
        symbolic = symbolic_frontier_control(bridge, m, u, Ystar, max_J, N,
            depth, 3**(L+n+2), 1 << (L+6+b+sums[-1]), set(passed))
    return {'r': r, 'L': L, 'n': n, 's': s, 'depth_below_barrier': e,
            'known_prefix_length': p, 'known_prefix_total': sums[-1],
            'reverse_depth': depth, 'counts': dict(counts),
            'excluded_carry_candidates': exclusions,
            'remaining_carry_candidates': passed,
            'selected_unresolved_suffix_witnesses': witnesses[:1]+witnesses[-1:],
            'symbolic_frontier': symbolic,
            'upper_cache': bridge.upper.cache_info()._asdict(),
            'runtime_seconds': time.monotonic()-start}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--r', type=int, nargs='+', default=[4])
    parser.add_argument('--p', type=int, default=16)
    parser.add_argument('--depth', type=int, default=9)
    parser.add_argument('--probe', action='store_true')
    args = parser.parse_args()
    if args.probe:
        for r in args.r:
            p = (17*(2*3**r+1)//8)//2 if args.p < 0 else args.p
            row = candidate_experiment(r, p, args.depth)
            print(json.dumps({key: row[key] for key in ('r', 'n', 'known_prefix_length',
                'reverse_depth', 'counts', 'symbolic_frontier', 'runtime_seconds')}), flush=True)
        return
    start = time.monotonic()
    formal = exhaustive_formal_controls()
    actual = survivor_controls()
    rows = []
    for e in (0, 1):
        for r in range(4, 8):
            n = 17*(2*3**r+1)//8
            for p in (16, n//2):
                row = candidate_experiment(r, p, None, e)
                rows.append(row)
                print(json.dumps({'r': r, 'p': p, 'e': e,
                    'k': row['reverse_depth'], 'counts': row['counts']}), flush=True)
    depth9 = [candidate_experiment(r, p, 9) for r in range(4, 8)
              for p in (16, (17*(2*3**r+1)//8)//2)]
    certificate = rejection_certificate()
    script = Path(__file__).resolve()
    cert_path = script.with_name('r4_J73_rejection_certificate.json')
    cert_path.write_text(json.dumps(certificate, indent=2)+'\n')
    receipt = {'status': 'passed', 'driver': script.name,
        'driver_sha256': sha256(script.read_bytes()).hexdigest(),
        'baseline': 'c4fe56e',
        'scope': 'Finite exact controls, a complete bridge criterion, and a limitation of bounded suffix interval relaxation; no uniform descent claim.',
        'checks': dict(sorted(CHECKS.items())), 'total_assertions': sum(CHECKS.values()),
        'exhaustive_formal_controls': formal, 'actual_survivor_controls': actual,
        'near_boundary_minimal_decoding_depth': rows,
        'near_boundary_depth9': depth9,
        'rejection_certificate': cert_path.name,
        'rejection_certificate_sha256': sha256(cert_path.read_bytes()).hexdigest(),
        'runtime_seconds': time.monotonic()-start}
    destination = script.with_name('prefix_suffix_receipt.json')
    destination.write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({'status': receipt['status'],
        'total_assertions': receipt['total_assertions'], 'receipt': str(destination),
        'runtime_seconds': receipt['runtime_seconds']}, indent=2))


if __name__ == '__main__':
    main()
