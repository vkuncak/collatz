#!/usr/bin/env python3
"""Exact finite controls for CROSS_COORDINATE_BRIDGES.md.

No computation assigns an infinite real limit to a finite trajectory.
Decimal strings are display aids; every assertion uses integers/Fraction.
The repository is read only. Output is written alongside this script.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd
from pathlib import Path


INPUT_RECEIPT_PATH = Path('research_directions/residual-parameter-cylinders/receipt.json')
INPUT_RECEIPT_SHA256 = '9e7696fa37c729b185529f0add11af4f4a41a685a2122cd6a23f9904220fb22d'


def find_repo() -> Path:
    """Find the containing checkout; use --repo when running the draft elsewhere."""
    for root in (Path.cwd(), *Path(__file__).resolve().parents):
        if (root / INPUT_RECEIPT_PATH).is_file():
            return root
    raise FileNotFoundError('Pass --repo with the Collatz repository checkout')


def val(a: int, p: int) -> int:
    a = abs(a)
    assert a
    e = 0
    while a % p == 0:
        e += 1
        a //= p
    return e


def val_fraction(a: F, p: int) -> int:
    return val(a.numerator, p) - val(a.denominator, p)


def decimal(a: F) -> str:
    with localcontext() as ctx:
        ctx.prec = 16
        return str(Decimal(a.numerator) / Decimal(a.denominator))


def residual(r: int) -> dict:
    L = 2 * 3**r + 1
    N = 2**L - 1
    c = 13 if r % 2 == 0 else 29
    H = (3 ** (L + 2) + c) // 64
    assert 64 * H == 3 ** (L + 2) + c
    b = val(H, 2)
    z = H >> b
    A = L + 2
    T0 = L + 6 + b
    G0 = F(3**A, 2**T0)
    beta0 = z * 2**T0 - 3**A * N
    assert beta0 == 3**A + c * 2**L > 0
    return dict(r=r, L=L, N=N, c=c, b=b, z=z, A=A, T0=T0,
                G0=G0, beta0=beta0)


def checkpoint(data: dict, n: int, S: int, B: int, x: F,
               occupation: F, correction: F) -> dict:
    z, N, G0 = data['z'], data['N'], data['G0']
    t, Q = F(2**S, 3**n), F(B, 3**n)
    G = G0 / t
    U = (3 ** (data['A'] + n)).bit_length() - 1 - data['T0']
    assert x == (z + Q) / t
    assert Q / G0 == occupation / 3
    assert F(B, 2**S) / G == Q / G0
    assert z * correction == z + Q == t * x

    plus, minus = Q + t, Q - N * t
    rho, zeta = t / G0, (z + Q) / G0 - N
    score = rho - zeta / N
    assert score == 1 - (z + minus) / (G0 * N)
    assert score == 1 - (x / N - 1) / G
    assert (score > 1) == (x < N) == (minus < -z)
    assert (plus - minus) / (N + 1) == t
    assert (N * plus + minus) / (N + 1) == Q

    row = dict(n=n, total=S, slack=U-S,
               endpoint_over_N_display=decimal(x / N),
               gamma_display=decimal(G),
               endpoint_denominator_exponent=val(x.denominator, 2),
               endpoint_is_integer=x.denominator == 1,
               endpoint_is_odd_integer=x.denominator == 1 and x.numerator % 2 == 1,
               dyadic_precision_raw=val_fraction(Q+z, 2),
               dyadic_precision_center_1=val_fraction(plus+z, 2),
               dyadic_precision_center_minus_N=val_fraction(minus+z, 2))

    if x.denominator == 1 and x.numerator % 2 and x != N:
        y = x.numerator
        shifts = [y + 1, y - N]
        eplus, eminus = (val(a, 2) for a in shifts)
        vplus, vminus = (val(a, 3) for a in shifts)
        odd_parts = [abs(shifts[0]) >> eplus, abs(shifts[1]) >> eminus]
        assert gcd(*odd_parts) == 1
        assert min(vplus, vminus) == 0
        L = data['L']
        assert ((eplus == eminus < L) or
                (eplus == L < eminus) or
                (eminus == L < eplus))
        assert plus.denominator == 3 ** (n - min(n, vplus))
        assert minus.denominator == 3 ** (n - min(n, vminus))
        assert max(plus.denominator, minus.denominator) == 3**n
        assert row['dyadic_precision_center_1'] == S + eplus
        assert row['dyadic_precision_center_minus_N'] == S + eminus
        row.update(eplus=eplus, eminus=eminus, vplus=vplus, vminus=vminus,
                   no_simultaneous_ternary_cancellation=True,
                   odd_parts_coprime=True)
    return row


def guarded_band_certificate(data: dict, n: int, S: int, B: int, x: F) -> dict:
    L, A, T0, N = (data[k] for k in ('L', 'A', 'T0', 'N'))
    D = (3 ** (A+n)).bit_length()-1-T0-S
    assert D >= 0
    assert 0 <= n <= 3*L-2
    K, t = A+n, T0+S+D+1
    assert 2 ** (t-1) < 3**K < 2**t
    beta = 3**n * data['beta0'] + 2**T0 * B
    assert 2**(T0+S) * x == 3**K * N + beta
    assert beta <= K * 3**(K-1)
    assert N * (2**t - 3**K) > K * 3**(K-1)
    assert 2**D*N < x < 2**(D+1)*N
    return dict(n=n, K=K, slack=D, appended_formal_even_count=D+1,
                last_formal_even_is_first_coefficient_crossing=True,
                exact_offset_bound_passes=True, exact_threshold_passes=True,
                exact_dyadic_target_height_equals_slack=True)


def critical_certificate(data: dict, n: int, S: int, B: int, x: F) -> dict:
    out = guarded_band_certificate(data, n, S, B, x)
    assert out['slack'] == 0
    N = data['N']
    assert N < x < 2*N
    out.update(formal_even_append_is_first_coefficient_crossing=True,
               exact_offset_bound_passes=True, exact_threshold_passes=True,
               N_lt_x_lt_2N=True)
    if x.denominator == 1 and x.numerator % 2:
        y = x.numerator
        e, v = val(y-N, 2), val(y-N, 3)
        assert 3**n > N and v < n
        # This is a lower bound for a hypothetical nonrepeating continuation,
        # not a computed approximation product for this finite control.
        lb = F(N+1, 2**e * 3**v)
        universal = F(N+1, N-1)
        assert lb >= F(N+1, y-N) >= universal > 1
        out.update(v3_shift_lt_n=True, center_minus_N_e=e, center_minus_N_v=v,
                   conditional_product_lower_bound_numerator=str(lb.numerator),
                   conditional_product_lower_bound_denominator=str(lb.denominator),
                   conditional_product_lower_bound_display=decimal(lb),
                   infinite_nonrepeating_continuation_assumed_for_product=True)
    return out


def actual_control(r: int) -> dict:
    data = residual(r)
    N, z, G0 = data['N'], data['z'], data['G0']
    n = S = B = 0
    x = F(z)
    occupation = F(0)
    correction = F(1)
    all_guards = G0 > 1
    all_survive = z >= N
    critical = []
    guarded_bands_checked = 0
    chosen = {0, 16, 17, 18, 19, 214, 215, 216, 659, 660, 661}
    rows = []
    valuations = []
    while True:
        row = checkpoint(data, n, S, B, x, occupation, correction)
        all_guards &= row['slack'] >= 0
        all_survive &= x >= N
        assert all_guards == all_survive
        assert (3**n * z + B - 2**S) % 2**(S+1) == 0
        if all_guards:
            guarded_band_certificate(data, n, S, B, x)
            guarded_bands_checked += 1
        if all_guards and row['slack'] == 0 and n:
            critical.append(critical_certificate(data, n, S, B, x))
        if n in chosen or x < N:
            rows.append(row)
        if x < N:
            break
        assert n < 3*data['L']-2
        a = val(3*x.numerator+1, 2)
        valuations.append(a)
        t, Q = F(2**S, 3**n), F(B, 3**n)
        next_t, next_Q = 2**a*t/3, Q+t/3
        for c in (1, -N, 5):
            assert (next_Q+c*next_t)-(Q+c*t) == t*(1+c*(2**a-3))/3
        occupation += t / G0
        correction *= 1 + 1/(3*x)
        B, S, x = 3*B + 2**S, S+a, (3*x+1)/2**a
        assert x.denominator == 1 and x.numerator % 2
        n += 1
    assert n == {4: 216, 5: 661}[r]
    return dict(r=r, L=data['L'], b=data['b'], first_descent=n,
                first_descent_total=S, finite_prefix_checked_count=n+1,
                guarded_height_bands_checked=guarded_bands_checked,
                first_16_valuations=valuations[:16], checkpoints=rows,
                critical_certificates=critical)


def formal_control(repo: Path) -> dict:
    source = repo/INPUT_RECEIPT_PATH
    content = source.read_bytes()
    assert sha256(content).hexdigest() == INPUT_RECEIPT_SHA256
    witness = next(w for w in json.loads(content)['witnesses']
                   if w['name'] == 'r4_J71_depth9_cross_branch')
    word = [a for a, count in witness['formal_word_rle'] for _ in range(count)]
    data = residual(4)
    N, z, G0 = data['N'], data['z'], data['G0']
    S = B = 0
    x = F(z)
    occupation, correction = F(0), F(1)
    rows = []
    for n in range(len(word)+1):
        row = checkpoint(data, n, S, B, x, occupation, correction)
        assert row['slack'] >= 0
        guarded_band_certificate(data, n, S, B, x)
        defect = 3**n*z + B - 2**S
        if n >= 17:
            assert val(defect, 2) == 52
        if n >= 18:
            assert val_fraction(x, 2) == 52-S
            assert row['dyadic_precision_raw'] == 52
            assert row['dyadic_precision_center_1'] == 52
            assert row['dyadic_precision_center_minus_N'] == 52
            for c in (F(0), F(1), F(-N), F(5), F(7, 11), F(-8, 17)):
                R = F(B, 3**n)+c*F(2**S, 3**n)
                assert val_fraction(R+z, 2) == 52
        if n in (0, 16, 17, 18, 19, len(word)):
            rows.append(row)
        if n == len(word):
            break
        a = word[n]
        old_defect = defect
        t, Q = F(2**S, 3**n), F(B, 3**n)
        for c in (1, -N, 5):
            assert ((Q+t/3)+c*(2**a*t/3))-(Q+c*t) == t*(1+c*(2**a-3))/3
        occupation += t/G0
        correction *= 1+1/(3*x)
        Bnew, Snew = 3*B+2**S, S+a
        new_defect = 3**(n+1)*z+Bnew-2**Snew
        assert new_defect == 3*old_defect+(4-2**a)*2**S
        B, S, x = Bnew, Snew, (3*x+1)/2**a
    assert n == 346 and S == 639
    assert x.denominator == 2**587
    Y = int(witness['endpoint_Y'])
    gap = x-Y
    assert F(27321, 10**6) < gap < F(27322, 10**6)
    assert gap == F(int(witness['gap_numerator_over_2_to_s']), 2**639)
    return dict(witness=witness['name'], input_receipt_sha256=sha256(content).hexdigest(),
                n=n, total=S, source_precision_frozen=52,
                guarded_height_bands_checked=n+1,
                reduced_endpoint_denominator_exponent=587,
                endpoint_gap_display=decimal(gap), checkpoints=rows,
                critical_certificate=critical_certificate(data, n, S, B, x),
                real_infinite_tail_not_assigned=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('cross_coordinate_receipt.json'))
    args = parser.parse_args()
    args.repo = args.repo or find_repo()
    result = dict(status='passed',
                  report_head='46d484dc99523c9af2bcb424ccb5f0e3d0482efb',
                  driver_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  arithmetic='integers and fractions.Fraction; decimals are display only',
                  actual_controls=[actual_control(4), actual_control(5)],
                  formal_control=formal_control(args.repo),
                  scope='No infinite limit or actual counterexample is inferred.')
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],
                          actual_first_descents=[c['first_descent'] for c in result['actual_controls']],
                          actual_critical_checkpoints=[[q['n'] for q in c['critical_certificates']]
                                                       for c in result['actual_controls']],
                          frozen_formal_precision=result['formal_control']['source_precision_frozen'],
                          output=str(args.output)), indent=2))


if __name__ == '__main__':
    main()
