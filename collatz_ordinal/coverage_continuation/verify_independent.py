#!/usr/bin/env python3
"""Root review: no imports from the four research implementations.

Rebuild the serialized residue table from affine congruences, reconstruct
generator indices directly, and replay stored phase certificates literally.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent


def step(x):
    return x / 2 if x.numerator % 2 == 0 else (3 * x + 1) / 2


def generator(b):
    bits = []
    while b > 1:
        bits.append(b % 2)
        b = (b + 3) // 2 if b % 2 else b // 2
    value = Fraction(1)
    for bit in reversed(bits):
        value = (2 * value - 1) / 3 if bit else 2 * value
    return value, bits


def main():
    stored = json.loads((ROOT / 'generator/residue_certificate.json').read_text())
    assert stored['length'] == 8 and stored['modulus'] == 3 ** 8
    counts = [0] * (3 ** 8)
    for word in product((0, 1), repeat=8):
        odd_count, offset = 0, 0
        for position, bit in enumerate(word):
            if bit:
                odd_count += 1
                offset = 3 * offset + 2 ** position
        modulus = 3 ** odd_count
        residue = offset * pow(2 ** 8, -1, modulus) % modulus
        for y in range(residue, len(counts), modulus):
            counts[y] += 1
    assert counts == stored['counts']
    assert max(counts) == 26 and sum(counts) == 4 ** 8

    indices, integral_indices = 0, 0
    for b in range(1, 4097):
        if b % 3 == 0:
            continue
        n, bits = generator(b)
        h = (b - 1).bit_length()
        if (2 ** h - b) % 3:
            h += 1
        assert h == len(bits)
        x = n
        for i, bit in enumerate(bits):
            assert x != 1 and x.numerator % 2 == bit
            x = step(x)
        assert x == 1
        if h >= 2:
            assert bits[-2:] == [0, 0]
            assert b == 2 ** h - 3 * sum(v * 2 ** j for j, v in enumerate(bits))
        if n.denominator == 1:
            assert n > 0 and h == (b - 1).bit_length()
            if h >= 3:
                assert bits[-3:] == [0, 0, 0]
                assert b > 5 * 2 ** (h - 3)
            integral_indices += 1
        indices += 1

    files, phases, full_steps, lift_checks = 0, 0, 0, 0
    summaries = []
    for file in sorted((ROOT / 'phases/examples').glob('*.json')):
        c = json.loads(file.read_text())
        n = c['start']
        assert c['target'] == n
        current, k, a, b = n, 0, 1, 0
        first_descent = None
        for phase in c['phases']:
            assert phase['input'] == current
            x, word = current, []
            while x % 2:
                word.append(1)
                x = (3 * x + 1) // 2
            odd = len(word)
            while x % 2 == 0:
                word.append(0)
                x //= 2
            assert [odd, len(word) - odd] == [phase['odd_steps'], phase['full_even_steps']]
            assert x == phase['full_endpoint']
            assert phase['phase_guard']['bits'] == len(word) + 1
            assert current % 2 ** (len(word) + 1) == phase['phase_guard']['residue']
            used = odd + phase['used_even_steps']
            for bit in word[:used]:
                assert current % 2 == bit
                if bit:
                    a, b = 3 * a, 3 * b + 2 ** k
                    current = (3 * current + 1) // 2
                else:
                    current //= 2
                k += 1
                if current < n and first_descent is None:
                    first_descent = k
            assert current == phase['endpoint']
            full_steps += len(word)
            phases += 1
        assert [a, b, k] == [c['affine']['A'], c['affine']['B'], c['affine']['k']]
        assert current == c['endpoint'] and k == c['consumed_steps']
        assert (c['status'] == 'descent') == (first_descent is not None)
        if first_descent is not None:
            assert first_descent == k and 2 ** k > a
            for t in (1, 2, 7):
                lift = n + t * 2 ** c['guard']['bits']
                endpoint = Fraction(a * lift + b, 2 ** k)
                assert endpoint.denominator == 1 and endpoint < lift
                lift_checks += 1
        else:
            assert len(c['phases']) == c['phase_budget']
        summaries.append({'file': file.name, 'status': c['status'], 'steps': k})
        files += 1

    # Independent exact boundary replays for the whole-tail classifications.
    def v2(value):
        assert value > 0
        count = 0
        while value % 2 == 0:
            value //= 2
            count += 1
        return count

    tail_controls = []
    for exponent in (3, 5, 9, 17, 33, 65):
        q = (1 + v2(exponent - 1)) // 2
        tail_controls.append(('mersenne', exponent, 2 ** exponent - 1,
                              '1' * exponent + '0' + '10' * q, False))
    for t in (1, 3, 11, 13, 15, 17, 33):
        q = 0 if t == 1 else (1 + v2(t - 1)) // 2
        tail_controls.append(('five', t, 2 ** (3 * t) - 5,
                              '110' * t + '00' + '10' * q, t <= 13))
    for t in (1, 5, 9, 13, 17, 21, 65):
        tail_controls.append(('seventeen', t, 2 ** (11 * t) - 17,
                              '11110111000' * t + '010', t <= 13))
    for j in (1, 2, 3, 6, 38):
        q = 1 + v2(3 * j - 1) // 2
        n = (2 ** (6 * j + 2) - 13) // 9
        tail_controls.append(('reset', j, n,
                              '110' + '1' * (6 * j - 1) + '0' + '10' * q, False))
    tail_steps = 0
    for family, parameter, n, word, closes in tail_controls:
        x, least = n, n
        for character in word:
            assert x > 1 and x % 2 == int(character)
            x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
            least = min(least, x)
            tail_steps += 1
        assert (least < n) == closes
        assert (x < n) == closes
        assert x == 1 or x % 4 != 1

    result = {
        'status': 'passed', 'imports_research_implementations': False,
        'residue_table_entries_reconstructed': len(counts),
        'exact_eight_step_maximum': max(counts),
        'generator_indices_replayed': indices, 'integral_indices_checked': integral_indices,
        'phase_certificate_files': files, 'maximal_phases_replayed': phases,
        'full_phase_shortcut_steps_replayed': full_steps,
        'positive_class_lift_checks': lift_checks, 'certificate_summaries': summaries,
        'whole_tail_boundary_cases': len(tail_controls), 'whole_tail_shortcut_steps': tail_steps,
        'scope': 'finite independent reconstruction and replay; no universal coverage or Lean claim',
        'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (ROOT / 'independent_verification.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
