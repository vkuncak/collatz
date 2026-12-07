#!/usr/bin/env python3
"""Finite controls for the plan's elementary interfaces, not a Collatz proof."""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
checks = Counter()


def check(condition, category):
    assert condition, category
    checks[category] += 1


def valuation(n, prime):
    assert n != 0
    n = abs(n)
    exponent = 0
    while n % prime == 0:
        n //= prime
        exponent += 1
    return exponent


def step(x):
    """Actual rational shortcut step on an odd reduced denominator."""
    x = Fraction(x)
    assert x.denominator % 2
    return (3 * x + 1) / 2 if x.numerator % 2 else x / 2


@cache
def generator(index):
    assert index > 0 and index % 3
    if index == 1:
        return Fraction(1)
    if index % 2 == 0:
        return 2 * generator(index // 2)
    return (2 * generator((index + 3) // 2) - 1) / 3


def least_index(code, modulus):
    """Residue search, independent of the three-anchor formula."""
    candidate = (-3 * code) % modulus
    while candidate == 0 or candidate % 3 == 0:
        candidate += modulus
    return candidate


def affine_word(code, length):
    offset = odd_count = 0
    for j in range(length):
        if code >> j & 1:
            offset = 3 * offset + (1 << j)
            odd_count += 1
    return odd_count, offset


def reconstruct(residue, modulus, bound):
    """Extended Euclid with the symmetric bound 2*bound^2 < modulus."""
    assert 2 * bound * bound < modulus
    old_r, r = modulus, residue % modulus
    old_t, t = 0, 1
    while r > bound:
        quotient = old_r // r
        old_r, r = r, old_r - quotient * r
        old_t, t = t, old_t - quotient * t
    if t == 0 or abs(t) > bound or gcd(r, t) != 1 or gcd(t, modulus) != 1:
        return None
    return Fraction(r, t)


def main():
    updates = {(1, 0): (1, 1), (1, 1): (2, 0),
               (2, 0): (1, 0), (2, 1): (4, 3),
               (4, 0): (2, 0), (4, 1): (4, 1)}
    observed = set()
    for k in range(11):
        modulus = 1 << k
        for code in range(modulus):
            index = least_index(code, modulus)
            anchor = next(t for t in (1, 2, 4) if t * modulus > 3 * code)
            check(index == modulus * anchor - 3 * code, 'all_words_anchor_index')
            count, offset = affine_word(code, k)
            g = generator(index)
            check(g == Fraction(modulus * anchor - offset, 3 ** count),
                  'independent_generator_affine')
            x = g
            first_hit = 0 if x == 1 else None
            for j in range(k):
                check(x.numerator % 2 == (code >> j & 1), 'actual_rational_parities')
                x = step(x)
                if x == 1 and first_hit is None:
                    first_hit = j + 1
            check(x == anchor, 'actual_terminal_anchor')
            if anchor == 4:
                check(g.denominator == 3 ** count and count >= 1,
                      'anchor_four_no_ternary_cancellation')
            if g.denominator == 1:
                check(1 <= g <= modulus and first_hit is not None and first_hit <= k,
                      'integral_approximant_depth_and_size')
            for bit in (0, 1):
                next_index = least_index(code + bit * modulus, 2 * modulus)
                next_anchor = (next_index + 3 * (code + bit * modulus)) // (2 * modulus)
                check((next_anchor, (next_index - index) // modulus) == updates[anchor, bit],
                      'six_updates')
                observed.add((anchor, bit))
    check(observed == set(updates), 'all_update_cases_exercised')

    examples = []
    for source in range(1, 129):
        z, code, count, offset, previous_index = source, 0, 0, 0, 1
        first_hit = 0 if source == 1 else None
        for k in range(33):
            modulus = 1 << k
            index = least_index(code, modulus)
            anchor = (index + 3 * code) // modulus
            g = generator(index)
            check(index >= previous_index, 'actual_source_monotonic_indices')
            check(modulus * z == 3 ** count * source + offset, 'actual_source_affine')
            check(g - source == Fraction(modulus * (anchor - z), 3 ** count),
                  'actual_source_exact_error')
            if g != source:
                delta = anchor - z
                check(g.denominator == 3 ** max(count - valuation(delta, 3), 0),
                      'reduced_denominator_formula')
                error = g - source
                check(valuation(error.numerator, 2) == k + valuation(delta, 2),
                      'exact_dyadic_precision')
                check((1 << valuation(error.numerator, 2)) <=
                      (source + 1) * max(abs(g.numerator), g.denominator),
                      'height_precision_inequality')
            if source <= modulus:
                check((g.denominator == 1) == (g == source) ==
                      (first_hit is not None and first_hit <= k),
                      'resolved_source_integrality_equivalence')
            if source == 3 and k <= 5:
                examples.append({'k': k, 'index': index, 'value': str(g), 'anchor': anchor})
            bit = z % 2
            code += bit * modulus
            if bit:
                offset = 3 * offset + modulus
                count += 1
            z = (3 * z + 1) // 2 if bit else z // 2
            if z == 1 and first_hit is None:
                first_hit = k + 1
            previous_index = index
    check([e['index'] for e in examples] == [1, 1, 7, 7, 7, 23], 'printed_n3_indices')
    check([e['value'] for e in examples] == ['1', '1', '11/9', '11/9', '11/9', '3'],
          'printed_n3_values')

    # Exhaust all residues and all admissible primitive pairs in the
    # uniqueness window; compare to an independent Euclidean computation.
    for k in range(2, 11):
        modulus = 1 << k
        bound = isqrt((modulus - 1) // 2)
        candidates = {}
        for q in range(1, bound + 1, 2):
            for p in range(-bound, bound + 1):
                if gcd(p, q) != 1:
                    continue
                residue = p * pow(q, -1, modulus) % modulus
                check(residue not in candidates, 'reconstruction_uniqueness')
                candidates[residue] = Fraction(p, q)
        for residue in range(modulus):
            actual = reconstruct(residue, modulus, bound)
            check(actual == candidates.get(residue), 'euclid_vs_primitive_enumeration')

    receipt = {
        'status': 'passed',
        'driver_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'arithmetic': 'Exact Python integers and fractions; no floating-point comparisons.',
        'counts': dict(sorted(checks.items())), 'total_checks': sum(checks.values()),
        'limits': {
            'all_binary_words': 'Every word of lengths 0 through 10; both next bits.',
            'actual_sources': '1 through 128, unrestricted shortcut prefixes 0 through 32.',
            'rational_reconstruction': 'All residues modulo 2^k for 2 <= k <= 10, all reduced pairs in the strict symmetric uniqueness bound.',
            'not_checked_by_finite_sampling': ['Infinite stabilization equivalence',
                'Published inverse-tree counting theorem', 'Uniform residual descent',
                'Any new cofactor, real-error, or best-approximation theorem']},
        'example_n3': examples}
    (HERE / 'interface_checks.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'total_checks': receipt['total_checks'],
                      'counts': receipt['counts']}, indent=2))


if __name__ == '__main__':
    main()
