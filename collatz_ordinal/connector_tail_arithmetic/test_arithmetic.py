from dataclasses import replace
from fractions import Fraction
import unittest

from collatz_ordinal.arithmetic.certificates import check_certificate
from collatz_ordinal.connector_tails.parser import (
    recognize as new_recognize, select_certificate as new_select,
)
from collatz_ordinal.connector_tails.program import direct_tail_family as compressed_direct
from collatz_ordinal.even_connector.parser import (
    recognize as previous_recognize, select_certificate as previous_select,
)
from collatz_ordinal.even_connector.program import Burst, make_family, materialize
from collatz_ordinal.even_connector_arithmetic.arithmetic import ladder_family
from collatz_ordinal.repeated_transfer.closure import clear_cache, resolve
from .arithmetic import (
    DIRECT_MARKER, check_direct_tail, check_variable_bridge, direct_tail_bank_exclusion,
    direct_tail_class, direct_tail_family, fresh_catalog_audit, replay_direct_tail,
    replay_uniform_tail, replay_variable_bridge, uniform_tail_density,
    uniform_tail_family, uniform_variable_bridge_density, variable_bridge_bank_exclusion,
    variable_bridge_family,
)


def minimum_q(phases):
    S, m = sum(phases), len(phases)
    for q in range(1, 2 * S + 13):
        if 3 ** (S + 6 + q) < 1 << (S + m + 9 + 2 * q):
            return q
    raise AssertionError('the independently sufficient finite q bound failed')


class ConnectorTailArithmeticTests(unittest.TestCase):
    def setUp(self):
        clear_cache()

    def test_fresh_marker_audit_does_not_require_four_pairs(self):
        audit = fresh_catalog_audit()
        self.assertEqual((audit['bank_size'], audit['odd_bank_size']), (58, 36))
        self.assertEqual(audit['direct_marker'], '11111010010')
        self.assertEqual(audit['pure_odd_even_bank_words'], ['100'])
        self.assertEqual(audit['maximum_P2_prefix_count_needing_check'], 16)
        family = direct_tail_family(3, 3)
        self.assertNotIn('10101010', family.certificate.word)
        self.assertIn(DIRECT_MARKER, family.certificate.word)
        self.assertEqual(direct_tail_bank_exclusion(family)['compatible_odd_bank_words'], [])

    def test_compact_whole_class_and_independent_compressed_check(self):
        family = direct_tail_family(3, 3)
        c = family.certificate
        self.assertEqual((c.depth, c.residue, c.lower_bound, c.steps, c.odd_steps, c.offset),
                         (24, 7571451, 17, 24, 15, 40690711))
        self.assertEqual(c, materialize(compressed_direct((2, 2, 2), 3).program))
        for lift in (0, 1, 3):
            n = c.least + (lift << c.depth)
            row = replay_direct_tail(family, n)
            self.assertTrue(check_certificate(c).accepted)
            self.assertEqual(row['connector_endpoint_mod4'], 1)
            self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, 4).selection.status, 'certified')
            self.assertEqual(previous_select(n).status, 'coverage_gap')
            self.assertEqual(new_select(n).status, 'certified')
        self.assertEqual(replay_direct_tail(family)['endpoint'], 6475573)
        # Maximal parsing may use a longer final tail than the uniform class.
        self.assertEqual(new_recognize(c.least).consumed_steps, 26)

    def test_arbitrary_preliminary_lists_and_exact_tiers(self):
        for phases in ((2, 3, 2), (3, 2, 4), (5, 3, 2, 2), (4, 5, 3)):
            q = minimum_q(phases)
            family = direct_tail_class(phases, q)
            self.assertEqual(family.certificate,
                             materialize(compressed_direct(phases, q).program))
            direct_tail_bank_exclusion(family)
            for lift in (0, 1):
                n = family.certificate.least + (lift << family.certificate.depth)
                row = replay_direct_tail(family, n)
                self.assertEqual(row['minimum_frozen_tier'], len(phases) + 1)
                self.assertEqual(resolve(n, len(phases)).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, len(phases) + 1).selection.status, 'certified')
                self.assertEqual(previous_select(n).status, 'coverage_gap')
                self.assertTrue(new_recognize(n).accepted)

    def test_fallback_boundary_is_distinct_from_raw_gap(self):
        for k in (0, 1, 2):
            family = direct_tail_family(k, minimum_q((2,) * k))
            n = family.certificate.least
            self.assertFalse(previous_recognize(n).accepted)
            self.assertEqual(resolve(n, k).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, k + 1).selection.status, 'certified')
            self.assertEqual(previous_select(n).status, 'certified')
            self.assertFalse(family.strict_cycle11_gain)

    def test_uniform_direct_tail_formula_and_unbounded_required_work(self):
        for t in (3, 4, 5, 8, 9, 18):
            family = uniform_tail_family(t)
            c = family.certificate
            self.assertEqual((c.steps, c.odd_steps), (5 * t + 13, 3 * t + 8))
            expected_cutoff = 4 if t <= 4 else 3 if t <= 8 else 2
            self.assertEqual(c.lower_bound, expected_cutoff)
            for lift in (0, 1):
                row = replay_uniform_tail(family, c.least + (lift << c.depth))
                self.assertGreater(row['after_j_final_pairs'], row['original_target'])
                self.assertEqual(row['j'], (t + 3) // 3)
                self.assertTrue(new_recognize(row['original_target']).accepted)

    def test_variable_bridge_flat_compressed_and_tier_agreement(self):
        for b in (1, 2, 3, 5, 8):
            for t, u in ((0, 0), (2, 0), (0, 2), (1, 1)):
                h = t + u + b + 2
                family = variable_bridge_family(t, u, b, h)
                old = make_family((Burst((2,) * t + (2 * b + 3,), 1),
                                   Burst((2,) * u + (h,), 2 * h)), b)
                self.assertEqual(family.certificate, materialize(old.program))
                row = replay_variable_bridge(family)
                self.assertEqual(variable_bridge_bank_exclusion(family)[
                    'number_of_00_occurrences'], b)
                n = row['original_target']
                self.assertEqual(resolve(n, t + u + 1).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, t + u + 2).selection.status, 'certified')
                self.assertTrue(previous_recognize(n).accepted)
                self.assertGreater(row['after_h_final_pairs'], n)
                self.assertGreater(n, 3 ** (2 * h))

    def test_variable_b_one_preserves_the_frozen_ladder(self):
        for t, u, h in ((0, 0, 3), (2, 0, 5), (0, 2, 5), (1, 1, 8)):
            self.assertEqual(variable_bridge_family(t, u, 1, h).certificate,
                             ladder_family(t, u, h).certificate)

    def test_uniform_direct_density_counts_disjoint_words(self):
        expected = Fraction(1, 31 * (1 << 23))
        self.assertEqual(uniform_tail_density(), expected)
        families = [uniform_tail_family(t) for t in range(3, 12)]
        for i, left in enumerate(families):
            for right in families[i + 1:]:
                self.assertNotEqual(left.certificate.residue,
                                    right.certificate.residue % (1 << left.certificate.depth))
        partial = sum((Fraction(1, 1 << f.certificate.depth) for f in families), Fraction())
        self.assertEqual(expected - partial, Fraction(1, 31 * (1 << (5 * 12 + 8))))

    def test_variable_density_is_scoped_to_the_existing_domain(self):
        self.assertEqual(uniform_variable_bridge_density(), Fraction(383, 269495894016000))
        self.assertEqual(uniform_variable_bridge_density(0), Fraction(16, 514022625))
        from collatz_ordinal.even_connector_arithmetic.arithmetic import uniform_strict_gain_density
        self.assertEqual(uniform_variable_bridge_density(),
                         uniform_strict_gain_density() * Fraction(256, 255))

    def test_parameter_validation_and_forged_certificate_rejection(self):
        bad_calls = [lambda: direct_tail_class([2, 2, 2], 3),
                     lambda: direct_tail_class((True, 2), 4),
                     lambda: direct_tail_family(True, 3),
                     lambda: direct_tail_family(3, 2),
                     lambda: direct_tail_family(3, False),
                     lambda: uniform_tail_family(2),
                     lambda: variable_bridge_family(0, 0, 0, 3),
                     lambda: variable_bridge_family(0, 0, 2, 3),
                     lambda: variable_bridge_family(0, False, 1, 3),
                     lambda: uniform_variable_bridge_density(True)]
        for call in bad_calls:
            with self.assertRaises(ValueError):
                call()
        direct = direct_tail_family(3, 3)
        self.assertFalse(check_direct_tail(replace(direct, certificate=replace(
            direct.certificate, lower_bound=2))))
        with self.assertRaises(ValueError):
            replay_direct_tail(direct, direct.certificate.least + 1)
        variable = variable_bridge_family(0, 0, 8, 10)
        self.assertFalse(check_variable_bridge(replace(variable, certificate=replace(
            variable.certificate, lower_bound=2))))
        with self.assertRaises(ValueError):
            replay_uniform_tail(direct)


if __name__ == '__main__':
    unittest.main()
