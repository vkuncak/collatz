#!/usr/bin/env python3
"""Independent reconstruction of the shared r4/J71 formal bridge witness.

The default input is the sibling research component in an integrated tree.
Pass --receipt for an isolated exploratory worktree. No sibling module is
imported, and no sibling file is modified.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path


def v2(x):
    assert x != 0
    x = abs(x)
    return (x & -x).bit_length()-1


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--receipt', type=Path,
        default=here.parent/'residual-parameter-cylinders'/'receipt.json')
    parser.add_argument('--output', type=Path,
        default=here/'parameter_path_cross_review_receipt.json')
    args = parser.parse_args()
    source = args.receipt
    record = next(x for x in json.loads(source.read_text())['witnesses']
                  if x['name'] == 'r4_J71_depth9_cross_branch')
    word = [a for a, length in record['formal_word_rle'] for _ in range(length)]
    r = record['r']
    assert r == 4 and record['epsilon'] == 0
    L = 2*3**r+1
    N = (1 << L)-1
    H = (3**(L+2)+13)//64
    b = v2(H)
    z = H >> b
    n, s = len(word), sum(word)
    Y = int(record['endpoint_Y'])
    p, k = record['p'], record['suffix_length']
    assert (n, s, p, k) == (346, 639, 16, 9)

    B = S = 0
    power3 = 1
    all_guards = all_barriers = True
    partials = [0]
    for i, a in enumerate(word, 1):
        assert a >= 1
        B = 3*B+(1 << S)
        S += a
        partials.append(S)
        power3 *= 3
        all_guards &= power3*z+B >= N*(1 << S)
        all_barriers &= S <= (3**(L+i+2)).bit_length()-1-(L+6+b)
    assert all_guards and all_barriers

    x = z
    for a in word[:p]:
        value = 3*x+1
        assert v2(value) == a
        x = value >> a
    assert word[:p] == record['prefix_valuations']
    assert word[-k:] == record['suffix_valuations']

    gap = power3*z+B-(Y << s)
    assert gap == int(record['gap_numerator_over_2_to_s'])
    assert 0 < 3*gap < (1 << s)
    assert (record['gap_millionths_lower']*(1 << s) <= gap*10**6
            < record['gap_millionths_upper']*(1 << s))
    h = v2(gap)
    assert h == 52
    assert (power3*z+B-(1 << s)) % (1 << (s+1)) != 0

    Z = Y
    for a in reversed(word[-k:]):
        numerator = (Z << a)-1
        assert numerator % 3 == 0
        Z = numerator//3
        assert Z % 2 and Z >= N
    assert Z == int(record['backward_prefix_endpoint_Z'])

    modulus = 1 << (s+1)
    R = ((1 << s)-B)*pow(power3, -1, modulus) % modulus
    assert R % 2 and v2(R-z) == 52
    D = b+s+1
    parameter = int(record['full_parameter_representative_hex'], 16)
    assert 0 <= parameter < (1 << D) and v2(parameter-2) == 53
    checkpoint_modulus = 1 << (D+6)
    exponent = pow(9, parameter, 1 << (D+3))
    numerator = (27*pow(9, exponent, checkpoint_modulus)+13) % checkpoint_modulus
    assert numerator % 64 == 0
    checkpoint = numerator//64
    assert checkpoint == (R << b) % (1 << D)

    middle_end = n-k
    sigma = s-sum(word[-k:])
    t = partials[p]
    maximal = {i: min((3**(L+i+2)).bit_length()-1-(L+6+b),
                      sigma-middle_end+i)
               for i in range(p+1, middle_end)}
    assert sum(maximal[i]-partials[i] for i in maximal) == 134
    assert partials[19] == 120
    assert all(partials[i] == t+i-p for i in (17, 18))
    assert all(partials[i] == maximal[i] for i in range(20, middle_end))
    next_decrement = 3**(n-1-19)*(1 << (partials[19]-1))
    assert next_decrement == int(record['interpolation_stop']['next_decrement'])
    assert 0 < gap < next_decrement

    result = {'status': 'passed', 'witness': 'r4_J71_depth9_cross_branch',
        'input_receipt_sha256': sha256(source.read_bytes()).hexdigest(),
        'word_length': n, 'total': s,
        'all_formal_original_guards': all_guards,
        'all_original_barriers': all_barriers, 'actual_prefix_length': p,
        'exact_backward_suffix_length': k,
        'gap_enclosure': ['0.027321', '0.027322'],
        'exact_source_bits': h, 'exact_parameter_bits': b+h,
        'full_source_filter': False, 'coordinate_path_total_decrements': 134,
        'independently_checked_inverse_parameter_congruence': True}
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
