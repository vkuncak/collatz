#!/usr/bin/env python3
"""Finite cross-checks of exact compiler formulas; not a universal cover."""
from collections import Counter
from dataclasses import asdict
import hashlib
from itertools import product
import json
from pathlib import Path

from sequence_certificates import (affine, annulus_q_class, compile_pair,
                                   cylinder, normalized_source)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
counts = Counter()


def require(condition, category):
    if not condition:
        raise AssertionError(category)
    counts[category] += 1


def run(x, word):
    """Independent step-by-step oracle, rejecting the first wrong guard."""
    if x <= 0:
        return None
    for bit in word:
        odd = x % 2
        if odd != int(bit):
            return None
        x = (x + (2 * x + 1 if odd else 0)) // 2
    return x


def valuation(x, p):
    assert x != 0
    count = 0
    while x % p == 0:
        x //= p
        count += 1
    return count


def words(maximum):
    return [''.join(bits) for t in range(maximum + 1) for bits in product('01', repeat=t)]


def main():
    # Full residue cycles check actualness, not just the affine composition.
    for word in words(7):
        a, b, d = affine(word)
        r, modulus = cylinder(word)
        require(d == modulus and a == 3**word.count('1'), 'word_parameters')
        for x in range(1, d + 1):
            value = run(x, word)
            require((value is not None) == (x % d == r), 'complete_word_guard_residues')
            if value is not None:
                require(value * d == a * x + b, 'actual_affine_endpoints')

    pair_words = words(4)
    sources = list(range(20, 651, 27))
    endings = {(word, x): run(x, word) for word in pair_words for x in sources}
    kinds = Counter()
    genuine_example = None
    for source_word in pair_words:
        for target_word in pair_words:
            certificate = compile_pair(source_word, target_word)
            kinds['empty' if certificate is None else 'ray' if certificate.last is None else 'finite'] += 1
            for x in sources:
                for y in sources:
                    if y >= x:
                        continue
                    sx, ty = endings[source_word, x], endings[target_word, y]
                    expected = sx is not None and ty is not None and sx == ty
                    obtained = certificate is not None and certificate.contains(x, y)
                    require(expected == obtained, 'fixed_pair_bruteforce_equivalences')
            if certificate is None:
                continue
            values = [0, 1, 1000000] if certificate.last is None else sorted({0, certificate.last})
            for v in values:
                x, y = certificate.x0 + certificate.dx * v, certificate.y0 + certificate.dy * v
                require(0 < y < x and x % 27 == y % 27 == 20, 'compiled_pair_size_and_S')
                endpoint = run(x, source_word)
                require(endpoint is not None and endpoint == run(y, target_word), 'compiled_pair_actual_mergers')
            if (genuine_example is None and source_word and target_word
                    and source_word[-1] != target_word[-1]):
                genuine_example = {'source_word': source_word, 'target_word': target_word,
                                   'progression': asdict(certificate)}
    peer = compile_pair('', '101')
    require(peer is not None and asdict(peer) == {'x0': 236, 'dx': 243, 'y0': 209, 'dy': 216, 'last': None},
            'peer_one_ninth_reconstruction')
    require(genuine_example is not None, 'genuine_two_arm_control_present')
    # A target arm looping seven times around 1->2->1 yields a finite
    # solution interval. This exercises the upper-bound branch exactly.
    finite_source_word, finite_target_word = '0' * 7, '001000' + '10' * 7
    finite = compile_pair(finite_source_word, finite_target_word)
    require(finite is not None and finite.x0 == 128 and finite.y0 == 20 and finite.last == 0,
            'finite_interval_control')
    require(run(128, finite_source_word) == run(20, finite_target_word) == 1,
            'finite_interval_actual_merger')
    require(finite.y0 + finite.dy >= finite.x0 + finite.dx,
            'finite_interval_next_point_fails_size')
    finite_refined = finite.restrict_source(128, 11)
    require(finite_refined is not None and finite_refined.last == 0
            and finite_refined.x0 == 128 and finite_refined.y0 == 20
            and finite.restrict_source(129, 11) is None
            and peer.restrict_source(0, 27) is None,
            'inconsistent_and_finite_source_refinements')

    repeated_cases = 0
    for word in words(5):
        a, b, d = affine(word)
        if a <= d:
            continue
        g = a - d
        for h in range(1, 7):
            repeated = word * h
            residue, modulus = cylinder(repeated)
            # Three positive members and one deliberately wrong parity residue.
            for x in [residue + modulus, residue + 2 * modulus, residue + 101 * modulus]:
                q, remainder = divmod(g * x + b, d**h)
                value = run(x, repeated)
                require(remainder == 0 and q > 0 and value is not None, 'general_block_actualness')
                require(g * value == a**h * q - b, 'general_block_endpoint')
                repeated_cases += 1
            wrong = residue + modulus + 1
            require((g * wrong + b) % (d**h) != 0 and run(wrong, repeated) is None,
                    'general_block_wrong_guard')

    period = 8 * 3**12
    normalized = []
    for h in [1, 2, 3, 4, 15, 16, 53, 100]:
        for unit in [1, 2]:
            q0, step = annulus_q_class(h, unit)
            require(annulus_q_class(h + period, unit) == (q0, step), 'symbolic_guard_period_checks')
            for v in [0, 1, 7]:
                q = q0 + step * v
                x, middle, endpoint = normalized_source(h, q)
                require(run(x, '111100' * h) == middle and run(middle, '0000011') == endpoint,
                        'normalized_actual_stress_words')
                require((x - 20) % (3**18) == unit * 3**17 and valuation(x - 20, 3) == 17,
                        'normalized_exact_source_annulus')
                require(valuation(q, 3) == 4 and valuation(2176 * endpoint - 2135, 3) == 4 * h + 6,
                        'normalized_exact_exit_valuation')
                r = q // 81
                require((pow(64, h, 17) * r - 5) % 17 == 0
                        and (pow(81, h + 1, 128) * r - 33) % 128 == 0
                        and (pow(64, h, 3**14) * r - 5 - 17 * 3**13 * unit) % (3**14) == 0,
                        'normalized_reduced_r_guards')
                if v == 0:
                    normalized.append({'h': h, 'unit': unit, 'q0': str(q0), 'r0': str(r),
                                       'source_bits': x.bit_length(), 'exit_bits': endpoint.bit_length()})

    calibration_path = ROOT / 'research_directions/annulus-forward-mergers-2026-12-08/calibration.json'
    calibration = json.loads(calibration_path.read_text())
    reconstructed = []
    for record in calibration['records']:
        cert = compile_pair(record['source_word'], record['target_word'])
        require(cert is not None, 'calibration_pair_exists')
        cert = cert.restrict_source(20 + record['ternary_unit'] * 3**17, 3**18)
        extension = record['progression_extension']
        expected = {'x0': int(extension['source_base']), 'dx': int(extension['source_step']),
                    'y0': int(extension['target_base']), 'dy': int(extension['target_step']), 'last': None}
        require(cert is not None and asdict(cert) == expected, 'calibration_complete_pair_reconstruction')
        q, _ = annulus_q_class(record['h'], record['ternary_unit'])
        x, _, _ = normalized_source(record['h'], q)
        require(x == int(record['source']), 'calibration_normalized_least_source')
        reconstructed.append({'h': record['h'], 'unit': record['ternary_unit'],
                              'source_clock': record['source_clock'], 'q': str(q)})

    files = [HERE / 'GENERALIZED_CERTIFICATES.md', HERE / 'sequence_certificates.py',
             HERE / 'validate.py', calibration_path]
    receipt = {
        'status': 'passed', 'date': '2026-12-08',
        'scope': 'Finite independent step-oracle checks of stated formulas and exact reconstruction of six existing certificates; no uniform coverage, new trajectory sample campaign, solver proof, or Lean replay.',
        'categories': dict(sorted(counts.items())),
        'parity_words_exhausted_through_length': 7,
        'pair_words_exhausted_through_length': 4, 'pair_count': len(pair_words)**2,
        'pair_kinds': dict(kinds), 'pair_oracle_source_interval': [20, 650],
        'pair_oracle_source_count': len(sources),
        'general_expanding_block_sample_cases': repeated_cases,
        'normalized_h_values': [1, 2, 3, 4, 15, 16, 53, 100],
        'normalization_parameters_per_h_unit': [0, 1, 7],
        'guard_period': period, 'period_is_proved_in_note_not_by_sampling': True,
        'normalized_classes': normalized,
        'reconstructed_existing_calibrations': reconstructed,
        'additional_genuine_two_arm_checker_control': genuine_example,
        'new_universal_coverage_result': False,
        'sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
    }
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({k: receipt[k] for k in ['status', 'pair_count', 'pair_kinds',
          'general_expanding_block_sample_cases', 'guard_period', 'new_universal_coverage_result']}, indent=2))
    print('Reconstructed all six frozen calibrations; complete finite-word guard and pair controls passed.')


if __name__ == '__main__':
    main()
