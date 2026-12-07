#!/usr/bin/env python3
"""Exact finite controls for the slack-profile research note.

The controls do not prove an all-index residual descent theorem.  All
arithmetic used for comparisons and assertions is integer or Fraction.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from hashlib import sha256
from pathlib import Path


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def ceil_fraction(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def barriers(L: int, T0: int, n: int) -> list[int]:
    power = 3 ** (L + 2)
    result = []
    for _ in range(n + 1):
        result.append(power.bit_length() - 1 - T0)
        power *= 3
    return result


def residual(r: int) -> dict:
    L = 2 * 3**r + 1
    c = 29 if r % 2 else 13
    H = (3 ** (L + 2) + c) // 64
    assert 64 * H == 3 ** (L + 2) + c
    b = v2(H)
    return dict(r=r, L=L, N=2**L - 1, c=c, H=H, b=b,
                z=H >> b, T0=L + 6 + b)


def numerator(S: list[int]) -> int:
    B = 0
    for cumulative in S[:-1]:
        B = 3 * B + (1 << cumulative)
    return B


def normalized_data(L: int, T0: int, U: list[int], S: list[int]):
    n, s = len(S) - 1, S[-1]
    B = numerator(S)
    Gamma = Fraction(3 ** (L + n + 2), 1 << (T0 + s))
    eta = Fraction(1 << T0, 3 ** (L + 2))
    F = Fraction(B, 1 << s)
    D = [u - t for u, t in zip(U, S)]
    Z = 3 * F / Gamma - eta
    # Independently accumulate the weighted terms at one common denominator.
    weighted = 0
    all_weights = 0
    for i in range(1, n):
        weighted = 3 * weighted + (1 << (T0 + S[i]))
        all_weights = 3 * all_weights + (1 << (T0 + U[i]))
    denominator = 3 ** (L + n + 1)
    assert Z == Fraction(weighted, denominator)
    A = Fraction(all_weights, denominator)
    return B, Gamma, eta, F, D, Z, A


def longest_run(flags: list[bool]) -> int:
    current = best = 0
    for flag in flags:
        current = current + 1 if flag else 0
        best = max(best, current)
    return best


def check_occupation(D: list[int], Z: Fraction, A: Fraction,
                     L: int, T0: int, U: list[int], levels=range(4)) -> int:
    n, assertions = len(D) - 1, 0
    assert n >= 2
    denominator = 3 ** (L + n + 1)
    for h in levels:
        near = [d <= h for d in D[1:-1]]
        count = sum(near)
        Wnum = 0
        for i, flag in enumerate(near, 1):
            Wnum = 3 * Wnum + ((1 << (T0 + U[i])) if flag else 0)
        W = Fraction(Wnum, denominator)
        rho = Fraction(1, 1 << (h + 1))
        assert Z <= rho * A + (1 - rho) * W
        assert Z >= W / (1 << h)
        assert count <= ceil_fraction((1 << (h + 1)) * Z) - 1
        lower = (Z - (n - 1) * rho) / (1 - rho)
        assert count >= max(0, lower.numerator // lower.denominator + 1)
        far = n - 1 - count
        if far:
            assert longest_run([not x for x in near]) >= (far + count) // (count + 1)
        assertions += 5
    return assertions


def formal_words(U: list[int], n: int, s: int):
    def visit(S):
        i = len(S)
        if i == n:
            if S[-1] < s <= U[n]:
                yield S + [s]
            return
        upper = min(U[i], s - (n - i))
        for value in range(S[-1] + 1, upper + 1):
            yield from visit(S + [value])
    yield from visit([0])


def minimum_binary_loss(U: list[int], max_q: int) -> dict[int, int]:
    """Exact numerator loss at critical total, by off-barrier count."""
    n = len(U) - 1
    states = {(min(U[0], 1), 0): 0}
    power3 = 3 ** (n - 2)
    for i in range(1, n):
        w = U[i] - U[i - 1]
        cost = power3 << (U[i] - 1)
        updated = {}
        for (previous, count), loss in states.items():
            for bit in (0, 1):
                if bit > previous + w - 1 or count + bit > max_q:
                    continue
                key = (bit, count + bit)
                candidate = loss + bit * cost
                if key not in updated or candidate < updated[key]:
                    updated[key] = candidate
        states = updated
        power3 //= 3
    return {q: min(loss for (_, count), loss in states.items() if count == q)
            for q in range(max_q + 1) if any(count == q for _, count in states)}


def exhaustive_controls() -> dict:
    count = occupation = clipping = dynamic = 0
    for L in (2, 3, 5):
        floor0 = (3 ** (L + 2)).bit_length() - 1
        for U0 in (0, 1, 2):
            T0 = floor0 - U0
            for n in range(2, 7):
                U = barriers(L, T0, n)
                observed_losses = {}
                maximum_numerator = numerator([0] + U[1:])
                for s in range(n, U[-1] + 1):
                    for S in formal_words(U, n, s):
                        B, Gamma, eta, F, D, Z, A = normalized_data(L, T0, U, S)
                        assert all(d >= 0 for d in D)
                        for i in range(1, n + 1):
                            w, a = U[i] - U[i - 1], S[i] - S[i - 1]
                            assert w in (1, 2) and a >= 1
                            assert D[i] - D[i - 1] == w - a
                            assert D[i] <= D[i - 1] + w - 1
                        occupation += check_occupation(D, Z, A, L, T0, U)
                        V = [0] + [min(U[i], s - n + i) for i in range(1, n + 1)]
                        maximum = Fraction(numerator(V), 1 << s)
                        assert F <= maximum
                        if s == U[n]:
                            q = sum(d > 0 for d in D[1:-1])
                            deficit = maximum - F
                            assert deficit == Gamma * (A - Z) / 3
                            if q:
                                assert deficit > Gamma * q / 12
                            clipped = [0] + [U[i] - min(D[i], 1) for i in range(1, n)] + [s]
                            assert all(clipped[i] > clipped[i - 1] for i in range(1, n + 1))
                            assert numerator(clipped) >= B
                            assert sum(U[i] > clipped[i] for i in range(1, n)) == q
                            loss = maximum_numerator - B
                            observed_losses[q] = min(observed_losses.get(q, loss), loss)
                            clipping += 1
                        count += 1
                assert observed_losses == minimum_binary_loss(U, n - 1)
                dynamic += len(observed_losses)
    return dict(formal_words=count, occupation_assertions=occupation,
                binary_slack_clipping_cases=clipping,
                sharp_binary_dynamic_program_cases=dynamic,
                scope="Small exhaustive formal barrier classes, not residual-source realization.")


def critical_controls() -> list[dict]:
    result = []
    for r in range(4, 8):
        data = residual(r)
        L, T0, z = data['L'], data['T0'], data['z']
        n = 17 * L // 8
        U = barriers(L, T0, n)
        s = U[-1]
        maximum = Fraction(numerator([0] + U[1:]), 1 << s)
        linear = Fraction(3**n * z, 1 << s)
        Y = 2 * ((linear.numerator - linear.denominator) // (2 * linear.denominator) + 1) + 1
        assert Y % 2 and linear < Y < linear + 2
        delta = Y - linear
        Gamma = Fraction(3 ** (L + n + 2), 1 << (T0 + s))
        old_count = max(0, ((maximum - delta) / 2).numerator // ((maximum - delta) / 2).denominator + 1)
        strict = (maximum - Gamma / 6 - delta) / 2
        new_count = max(0, ceil_fraction(strict))
        binary_loss = minimum_binary_loss(U, 2)[2]
        binary_cap = maximum - Fraction(binary_loss, 1 << s)
        binary_bound = (binary_cap - delta) / 2
        binary_count = max(0, binary_bound.numerator // binary_bound.denominator + 1)
        m = 0
        while 3**m < 1 << (L + 7):
            m += 1
        assert n >= 3 * m + 4
        assert 1 < Gamma < 2
        assert new_count <= old_count
        assert binary_count <= new_count
        result.append(dict(r=r, L=L, n=n, s=s, mechanical_m=m,
                           required_horizon=3 * m + 4,
                           formal_cap_candidates=old_count,
                           two_defect_cap_candidates=new_count,
                           exact_two_defect_cap_candidates=binary_count))
    return result


def actual_control(r: int, chosen_n: int | None = None) -> dict:
    data = residual(r)
    L, N, z, T0 = data['L'], data['N'], data['z'], data['T0']
    U = barriers(L, T0, 3 * L - 2)
    S, y, first_descent = [0], z, None
    checkpoints = [y]
    for i in range(1, 3 * L - 1):
        value = 3 * y + 1
        a = v2(value)
        y = value >> a
        S.append(S[-1] + a)
        checkpoints.append(y)
        if y < N:
            first_descent = i
            break
    assert first_descent is not None
    n = first_descent - 1 if chosen_n is None else chosen_n
    assert 2 <= n < first_descent
    S, U = S[:n + 1], U[:n + 1]
    B, Gamma, eta, F, D, Z, A = normalized_data(L, T0, U, S)
    assert all(checkpoints[i] >= N for i in range(n + 1))
    assert all(d >= 0 for d in D)
    assert (3**n * z + B) % (1 << (S[-1] + 1)) == 1 << S[-1]
    endpoint = checkpoints[n]
    assert Fraction(3**n * z + B, 1 << S[-1]) == endpoint
    J = F.numerator // (2 * F.denominator)
    assert 0 < F - 2 * J < 2
    assertions = check_occupation(D, Z, A, L, T0, U, range(7))
    profile = []
    for h in range(7):
        near = [d <= h for d in D[1:-1]]
        profile.append(dict(level=h, near_checkpoints=sum(near),
                            longest_excursion=longest_run([not x for x in near])))
    if r == 5 and chosen_n == 660:
        assert S[-1] == 1327 and J == 0 and F < 2
    return dict(r=r, L=L, prefix_n=n, first_odd_descent=first_descent,
                s=S[-1], terminal_slack=D[-1], carry=J,
                occupation_assertions=assertions, profile=profile,
                scope="Actual finite residual survivor, followed by recorded descent.")


def de_bruijn_bits(order: int) -> list[int]:
    a = [0] * (2 * order)
    cycle = []
    def visit(t, p):
        if t > order:
            if order % p == 0:
                cycle.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            visit(t + 1, p)
            for digit in range(a[t - p] + 1, 2):
                a[t] = digit
                visit(t + 1, t)
    visit(1, 1)
    return cycle + cycle[:order - 1]


def spike_family(r: int, source_bits: int, suffix_length: int, order: int) -> dict:
    data = residual(r)
    L, z, T0 = data['L'], data['z'], data['T0']
    n = 17 * L // 8
    U = barriers(L, T0, n)
    level = (n - 1).bit_length()
    assert source_bits + level <= U[0]
    prefix_S = [0]
    y = z
    while True:
        value = 3 * y + 1
        a = v2(value)
        if prefix_S[-1] + a >= source_bits:
            next_actual = a
            break
        prefix_S.append(prefix_S[-1] + a)
        y = value >> a
    p = len(prefix_S) - 1
    assert p + suffix_length + 1 <= n
    Sbase = prefix_S + [U[i] - level for i in range(p + 1, n)] + [U[n]]
    assert len(Sbase) == n + 1
    assert Sbase[p + 1] >= source_bits
    # Each three-transition block starts and ends at the base slack.
    block_count = (n - suffix_length - p - 1) // 3
    positions = []
    for block in range(block_count):
        first = p + 2 + 3 * block
        i = next(j for j in (first, first + 1) if U[j] - U[j - 1] == 2)
        assert i + 1 <= n - suffix_length
        positions.append(i)
    s = Sbase[-1]
    Bbase = numerator(Sbase)
    toggles = [3 ** (n - 1 - i) * (1 << (Sbase[i] - 1)) for i in positions]
    Gamma = Fraction(3 ** (L + n + 2), 1 << (T0 + s))
    assert Fraction(Bbase, 1 << s) < 2 * Gamma / 3 < Fraction(4, 3)
    assert (3**n * z + Bbase) % (1 << source_bits) == 0
    fixed_suffix = [Sbase[i] - Sbase[i - 1] for i in range(n - suffix_length + 1, n + 1)]
    controls = 0
    for mask in range(1 << min(8, block_count)):
        S = Sbase.copy()
        for j in range(min(8, block_count)):
            if mask >> j & 1:
                S[positions[j]] -= 1
        assert all(S[i] > S[i - 1] and S[i] <= U[i] for i in range(1, n + 1))
        B = numerator(S)
        assert B == Bbase - sum(toggles[j] for j in range(min(8, block_count)) if mask >> j & 1)
        assert (3**n * z + B) % (1 << source_bits) == 0
        assert (B - Bbase) % (3**suffix_length) == 0
        assert [S[i] - S[i - 1] for i in range(n - suffix_length + 1, n + 1)] == fixed_suffix
        assert Fraction(B, 1 << s) < 2
        controls += 1
    # In these finite controls the first censored valuation is deliberately
    # different from the actual one, so no complete source match is asserted.
    assert Sbase[p + 1] - Sbase[p] != next_actual
    residue_results = []
    for modulus in (5, 7, 11, 35, 55, 97):
        if modulus - 1 > block_count:
            continue
        values = {0}
        full_at = None
        for j, toggle in enumerate(toggles[:modulus - 1], 1):
            prior = len(values)
            values |= {(x - toggle) % modulus for x in values}
            assert len(values) >= min(modulus, prior + 1)
            if len(values) == modulus:
                full_at = j
                break
        assert len(values) == modulus
        residue_results.append(dict(modulus=modulus, full_after_toggles=full_at))
    bits = de_bruijn_bits(order)
    assert len(bits) <= block_count
    S = Sbase.copy()
    for bit, i in zip(bits, positions):
        S[i] -= bit
    D = [U[i] - S[i] for i in range(n + 1)]
    vals = [S[i] - S[i - 1] for i in range(1, n + 1)]
    slack_factors = set()
    valuation_factors = set()
    mechanical_factors = set()
    parity_factors = set()
    parity = [0] * (s + 1)
    for cumulative in S:
        parity[cumulative] = 1
    parity_length = (3 ** (3 * order)).bit_length() + 1
    start = p + 1
    for j in range(1 << order):
        i = start + 3 * j
        slack_factors.add(tuple(D[i + 1:i + 3 * order + 1]))
        valuation_factors.add(tuple(vals[i:i + 3 * order]))
        mechanical_factors.add(tuple(U[t] - U[t - 1] for t in range(i + 1, i + 3 * order + 1)))
        assert S[i] + parity_length <= s + 1
        parity_factors.add(tuple(parity[S[i]:S[i] + parity_length]))
    assert len(slack_factors) == 1 << order
    assert len(mechanical_factors) <= 3 * order + 1
    assert len(valuation_factors) * (3 * order + 1) >= 1 << order
    assert len(parity_factors) >= len(valuation_factors)
    return dict(r=r, L=L, n=n, source_bits=source_bits, visible_valuations=p,
                base_slack=level, fixed_suffix_length=suffix_length,
                independent_spikes=block_count, sampled_words=controls,
                all_offsets_below="4/3", residue_saturation=residue_results,
                de_bruijn_order=order, distinct_slack_factors=len(slack_factors),
                distinct_valuation_factors=len(valuation_factors),
                parity_factor_length=parity_length,
                distinct_parity_factors=len(parity_factors),
                mechanical_factor_types=len(mechanical_factors),
                scope="Formal words at the prescribed residual source; partial source bits and formal guards hold, full source realization fails in these controls.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--receipt', type=Path, default=Path(__file__).with_name('slack_profiles_receipt.json'))
    args = parser.parse_args()
    results = dict(status='passed',
                   baseline_commit='c4fe56e9e301c65a839e419c111017dfa440881a',
                   scope='Exact finite identities, formal constructions, and actual finite controls. No all-index descent or full-prefix exclusion is inferred.',
                   exhaustive=exhaustive_controls(),
                   near_extremal=critical_controls(),
                   actual=[actual_control(4), actual_control(5, 660), actual_control(6)],
                   spike_families=[spike_family(4, 32, 6, 6), spike_family(7, 128, 8, 10)])
    results['driver_sha256'] = sha256(Path(__file__).read_bytes()).hexdigest()
    args.receipt.write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps({'status': results['status'], 'receipt': str(args.receipt),
                      'formal_words': results['exhaustive']['formal_words'],
                      'spike_cases': [x['sampled_words'] for x in results['spike_families']]}))


if __name__ == '__main__':
    main()
