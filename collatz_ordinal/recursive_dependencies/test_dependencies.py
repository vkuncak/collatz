import itertools
import unittest
from collatz_ordinal.arithmetic.certificates import make_certificate, check_certificate, shortcut
from .guards import DyadicGuard, SourceUse, pullback, intersect, compile_chain
from .dependency import Call, check_dependency
from .ladder import (ladder_certificate, ladder_parameter, replay_ladder, lift_prefix_into_ladder,
                     MonotoneLadderFamily, compile_actual_odd_ladder, compile_nested_ladder)


P159 = '11111011111000'
P1819 = '110111111111110100111111011100101010110100101101100001'


class RecursiveDependencyTests(unittest.TestCase):
    def test_exact_guard_pullback_against_independent_iteration(self):
        targets = (DyadicGuard(0, 0, 1), DyadicGuard(2, 1, 5),
                   DyadicGuard(3, 3, 11), DyadicGuard(4, 7, 2))
        for length in range(5):
            for symbols in itertools.product('01', repeat=length):
                prefix = ''.join(symbols)
                for target in targets:
                    preimage = pullback(prefix, target)
                    for n in range(1, 81):
                        current, observed = n, ''
                        for _ in range(length):
                            observed += str(current % 2)
                            current = shortcut(current)
                        self.assertEqual(preimage.contains(n), observed == prefix and target.contains(current))

    def test_intersection_and_preserved_source_lower_bound(self):
        result = intersect(DyadicGuard(2, 3, 2), DyadicGuard(4, 7, 20))
        self.assertEqual(result, DyadicGuard(4, 7, 20))
        with self.assertRaises(ValueError):
            intersect(DyadicGuard(2, 1), DyadicGuard(3, 3))
        accepted = compile_chain('1110', (make_certificate(2, 1, '10', 10),
                                          make_certificate(1, 0, '0')), required_input=7)
        self.assertTrue(check_certificate(accepted['certificate']).accepted)
        with self.assertRaises(ValueError):
            compile_chain('1110', (make_certificate(2, 1, '10', 14),
                                  make_certificate(1, 0, '0')), required_input=7)

    def test_original_target_failures_and_clipping(self):
        with self.assertRaises(ValueError):
            compile_chain('1110', (make_certificate(2, 1, '10'),), required_input=7)
        with self.assertRaises(ValueError):
            compile_chain('11101001', (), required_input=7)
        shifted = compile_chain('11101001', ())
        self.assertEqual(shifted['guard'].lower_bound, 27)
        self.assertEqual(shifted['certificate'].least, 263)
        clipped = compile_chain('', (SourceUse(make_certificate(3, 2, '010'), 1),), required_input=2)
        self.assertEqual(clipped['certificate'].word, '0')
        self.assertTrue(check_certificate(clipped['certificate']).accepted)

    def test_input_derived_recursive_ladder(self):
        for t in range(21):
            proof = ladder_certificate(t)
            certificate = proof['certificate']
            self.assertTrue(check_certificate(certificate).accepted)
            for b in (1, 3, 19, 101):
                y = 1 + (1 << (2 * t)) * b
                self.assertEqual(ladder_parameter(y), t)
                replay = replay_ladder(y)
                self.assertEqual(replay['endpoint'], (1 + 3 ** t * b) // 2)
                self.assertEqual(len(replay['trace']), t + 1)
                current = y
                for symbol in certificate.word:
                    self.assertEqual(current % 2, int(symbol))
                    current = shortcut(current)
                self.assertEqual(current, replay['endpoint'])
                for call in replay['trace'][:-1]:
                    self.assertEqual(call['rank_after'], call['rank_before'] - 1)
        with self.assertRaises(ValueError):
            ladder_parameter(9)  # v2(9-1)=3 is outside this exact ladder domain.

    def test_symbolically_lifted_unbounded_seed_families(self):
        for prefix, least_seed, endpoint in ((P159, 159, 122), (P1819, 1819, 1067)):
            family = MonotoneLadderFamily.from_seed(prefix, least_seed)
            self.assertEqual(family.base_parameter, 3)
            self.assertIsNotNone(family.select(least_seed))
            first = lift_prefix_into_ladder(prefix, 3, required_input=least_seed)
            self.assertEqual(first['certificate'].least, least_seed)
            current = least_seed
            for _ in first['certificate'].word:
                current = shortcut(current)
            self.assertEqual(current, endpoint)
            for t in (3, 4, 6, 12):
                result = lift_prefix_into_ladder(prefix, t)
                certificate = result['certificate']
                monotone = family.certificate(t)['certificate']
                self.assertEqual((monotone.depth, monotone.residue, monotone.least),
                                 (certificate.depth, certificate.residue, certificate.least))
                for q in range(3):
                    n = certificate.least + q * (1 << certificate.depth)
                    current = n
                    for bit in certificate.word:
                        self.assertEqual(current % 2, int(bit))
                        current = shortcut(current)
                    self.assertLess(current, n)
        # Unlike padding a fixed-prefix proof, these families need unbounded
        # repeated source calls even when the original target is clipped.
        for h in (6, 7, 10, 20, 59):
            certificate = compile_actual_odd_ladder(h)['certificate']
            n = certificate.least
            current = n
            for _ in range(h + 1):
                current = shortcut(current)
            self.assertGreater(current, n)
            for _ in range(h):
                self.assertEqual(current % 4, 1)
                current = (3 * current + 1) // 4
                self.assertGreater(current, n)

    def test_typed_dependency_rank_tolerates_growth_and_rejects_cycles(self):
        resolver = Call('resolve', 3, 159)
        inherited = Call('resolve', 2, 159)
        drain = Call('drain', 3, 607, 159)
        child = Call('resolve', 2, 607)
        continuation = Call('drain', 3, 577, 159)
        for parent, next_call in ((resolver, inherited), (resolver, drain),
                                  (drain, child), (drain, continuation)):
            self.assertTrue(check_dependency(parent, next_call))
        enormous = Call('drain', 3, 1 << 1000, 159)
        self.assertTrue(check_dependency(resolver, enormous))
        self.assertFalse(check_dependency(drain, Call('resolve', 3, 607)))
        self.assertFalse(check_dependency(drain, Call('drain', 3, 608, 159)))
        self.assertFalse(check_dependency(child, continuation))  # Return is not a recursive-call edge.
        with self.assertRaises(ValueError):
            Call('drain', 0, 607, 159)

    def test_independent_nested_class_compiler(self):
        from collatz_ordinal.recursive_families.families import nested_ladder_family
        for t, h in ((0, 59), (1, 59), (2, 60), (4, 59), (60, 60)):
            certificate = compile_nested_ladder(t, h)['certificate']
            direct = nested_ladder_family(t, h).transport.certificate
            self.assertEqual((certificate.depth, certificate.residue, certificate.word,
                              certificate.least),
                             (direct.depth, direct.residue, direct.word, direct.least))
            self.assertTrue(check_certificate(certificate).accepted)
            for q in (0, 1):
                n = certificate.least + q * (1 << certificate.depth)
                current = n
                for bit in certificate.word:
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                self.assertLess(current, n)
        for args in ((-1, 59), (1, 58), (60, 59), (True, 59)):
            with self.assertRaises(ValueError):
                compile_nested_ladder(*args)


if __name__ == '__main__':
    unittest.main()
