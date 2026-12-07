#!/usr/bin/env python3
"""Independent read-only replay of the sibling's stored seven witnesses."""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import argparse
import json


def v2(value):
    value = abs(value)
    assert value
    return (value & -value).bit_length() - 1


def affine_data(word):
    S, B = [0], 0
    for a in word:
        assert a >= 1
        B = 3 * B + 2 ** S[-1]
        S.append(S[-1] + a)
    return S, B


def odd_ceiling(value):
    return 2 * ((value.numerator - value.denominator) // (2 * value.denominator) + 1) + 1


def checkpoint_mod(parameter, bits, epsilon):
    a, c = ((1, 13), (3, 29))[epsilon]
    modulus = 2 ** (bits + 6)
    exponent = a * pow(9, parameter, 2 ** (bits + 3))
    numerator = (27 * pow(9, exponent, modulus) + c) % modulus
    assert numerator % 64 == 0
    return numerator // 64


def main():
    here = Path(__file__).resolve().parent
    workspace = here.parents[2]
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-dir', type=Path)
    parser.add_argument('--receipt', type=Path, default=here / 'parameter_witness_review_receipt.json')
    args = parser.parse_args()
    integrated = here.parent / 'residual-parameter-cylinders'
    sibling = args.source_dir or (integrated if integrated.is_dir() else
               workspace / 'collatz-residual-parameter-cylinders/research_directions/residual-parameter-cylinders')
    source = sibling / 'receipt.json'
    receipt = json.loads(source.read_text())
    results = []
    for row in receipt['witnesses']:
        r, n, s, b, p = (row[key] for key in ('r', 'n', 's', 'b', 'p'))
        L, c = 2 * 3**r + 1, (29 if r % 2 else 13)
        N = 2**L - 1
        H = (3 ** (L + 2) + c) // 64
        assert v2(H) == b
        z, T0 = H >> b, L + 6 + b
        word = [a for a, copies in row['formal_word_rle'] for _ in range(copies)]
        assert len(word) == n == 17 * L // 8
        S, B = affine_data(word)
        assert S[-1] == s < 4 * L - b
        assert sha256(json.dumps(word, separators=(',', ':')).encode()).hexdigest() == row['formal_word_sha256']
        U = [(3 ** (L + i + 2)).bit_length() - 1 - T0 for i in range(n + 1)]
        assert s == U[n] and U[0] >= 0
        assert all(S[i] <= U[i] for i in range(n + 1))
        A, power = 0, 1
        for i in range(1, n + 1):
            A = 3 * A + 2 ** S[i - 1]
            power *= 3
            assert power * z + A >= N * 2 ** S[i]
        actual, actual_states, actual_S = [], [z], [0]
        for _ in range(n):
            a = v2(3 * actual_states[-1] + 1)
            actual.append(a)
            actual_S.append(actual_S[-1] + a)
            actual_states.append((3 * actual_states[-1] + 1) >> a)
        assert word[:p] == actual[:p] == row['prefix_valuations']
        assert min(actual_states[:p + 1]) >= N
        first_descent = next(i for i, y in enumerate(actual_states) if y < N)
        assert first_descent == row['actual_first_descent_odd_index'] < n
        first_mismatch = next(i + 1 for i, pair in enumerate(zip(word, actual)) if pair[0] != pair[1])
        assert first_mismatch == row['first_formal_actual_valuation_mismatch'] > p

        linear = Fraction(3**n * z, 2**s)
        Ystar = odd_ceiling(linear)
        Y = int(row['endpoint_Y'])
        assert Y == Ystar + 2 * row['chosen_J']
        _, Bmax = affine_data([U[1]] + [U[i] - U[i - 1] for i in range(2, n + 1)])
        Jmax = (Bmax + 3**n * z - Ystar * 2**s) // 2 ** (s + 1)
        assert Jmax == row['permitted_Jmax'] and 0 <= row['chosen_J'] <= Jmax
        gap = 3**n * z + B - Y * 2**s
        assert gap == int(row['gap_numerator_over_2_to_s'])
        assert 0 < 3 * gap < 2**s
        assert 6 * gap * 2**T0 < 3 ** (L + n + 2)
        assert row['gap_millionths_lower'] * 2**s <= 10**6 * gap < row['gap_millionths_upper'] * 2**s

        suffix = row['suffix_valuations']
        k, v = len(suffix), sum(suffix)
        assert word[-k:] == suffix and 3**k >= Jmax + 1
        suffix_S, C = affine_data(suffix)
        assert (2**v * Y - C) % 3**k == 0
        back = Y
        for a in reversed(suffix):
            value = 2**a * back - 1
            assert value % 3 == 0
            back = value // 3
            assert back >= N and back % 2 == 1
        assert back == int(row['backward_prefix_endpoint_Z'])
        m, sigma, t = n - k, s - v, S[p]
        low_S = S[:p + 1] + [t + i - p for i in range(p + 1, m)] + [sigma]
        high_S = S[:p + 1] + [min(U[i], sigma - m + i) for i in range(p + 1, m + 1)]
        def from_cumulative(cumulative):
            return affine_data([cumulative[i] - cumulative[i - 1] for i in range(1, len(cumulative))])[1]
        minimum, maximum = from_cumulative(low_S), from_cumulative(high_S)
        demanded = 2**sigma * back - 3**m * z
        prefix_B = affine_data(word[:m])[1]
        assert minimum <= demanded <= maximum
        assert demanded == int(row['required_prefix_offset_numerator'])
        assert minimum == int(row['prefix_minimum_offset_numerator'])
        assert maximum == int(row['prefix_maximum_offset_numerator'])
        assert gap == 3**k * (prefix_B - demanded)

        R = ((2**s - B) * pow(3**n, -1, 2 ** (s + 1))) % 2 ** (s + 1)
        parameter = int(row['full_parameter_representative_hex'], 16)
        depth, u = b + s + 1, r // 2
        assert checkpoint_mod(parameter, depth, r % 2) == 2**b * R
        source_bits, parameter_bits = v2(R - z), v2(parameter - u)
        assert source_bits == v2(gap) == row['source_bits_matched_exactly']
        assert parameter_bits == b + source_bits == row['parameter_bits_matched_exactly'] < depth
        assert source_bits >= S[p] + 1
        assert parameter.bit_length() == row['full_parameter_representative_bitlength']
        assert (3**n * z + B - 2**s) % 2 ** (s + 1) != 0
        results.append({key: row[key] for key in ('name', 'r', 'p', 'chosen_J',
                       'source_bits_matched_exactly', 'parameter_bits_matched_exactly',
                       'gap_millionths_lower', 'gap_millionths_upper')})
    output = dict(status='passed', witness_count=len(results),
                  scope='Independent exact replay of stored witnesses, including formal and actual guards, inverse-class forward verification, precision, and suffix/prefix intervals. No sibling file was changed.',
                  reviewed_sha256={name: sha256((sibling / name).read_bytes()).hexdigest()
                                   for name in ('PARAMETER_CYLINDERS_AND_CARRY_PRECISION.md',
                                                'verify_parameter_cylinders.py', 'receipt.json')},
                  reviewer_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  witnesses=results)
    target = args.receipt
    target.write_text(json.dumps(output, indent=2) + '\n')
    print(json.dumps({'status': output['status'], 'witness_count': len(results), 'receipt': str(target)}))


if __name__ == '__main__':
    main()
