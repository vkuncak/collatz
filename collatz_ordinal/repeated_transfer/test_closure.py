import unittest
from dataclasses import replace

from collatz_ordinal.arithmetic.certificates import (
    affine_word, check_certificate, first_descent, make_certificate, shortcut,
)
from collatz_ordinal.repeated_transfer.closure import (
    SourceUse, TransferWitness, check_witness, clear_cache, dependency_rank,
    resolve, trace_to_target,
)
from collatz_ordinal.switching_families.families import maximal_odd_even_phase
from collatz_ordinal.transport.transport import contains, make_transport


class RepeatedTransferTests(unittest.TestCase):
    def test_original_target_and_recursive_examples(self):
        expected = {
            159: (1, 122, 21), 327: (2, 250, 21),
            1819: (3, 1067, 61), 116507: (3, 59173, 104),
        }
        for n, (level, endpoint, steps) in expected.items():
            result = resolve(n, level)
            self.assertEqual(result.selection.status, "certified")
            self.assertEqual((result.level, result.checkpoints[-1], result.certificate.steps),
                             (level, endpoint, steps))
            self.assertTrue(check_witness(result.witness).accepted)
            self.assertGreaterEqual(result.checkpoints[1], n)
            self.assertTrue(all(b < a for a, b in zip(result.checkpoints[1:], result.checkpoints[2:])))
            current = n
            for char in result.certificate.word:
                self.assertEqual(current % 2, int(char))
                self.assertGreater(current, 1)
                current = shortcut(current)
            self.assertEqual(current, endpoint)

    def test_gaps_and_monotone_inheritance(self):
        for n, level, gap in ((327, 1, 415), (1819, 1, 2047), (1819, 2, 2047)):
            result = resolve(n, level)
            self.assertEqual(result.selection.status, "coverage_gap")
            self.assertEqual(result.gap_at, gap)
            self.assertGreaterEqual(gap, n)
            self.assertIsNone(result.certificate)
        self.assertEqual(resolve(703, 3).selection.status, "coverage_gap")
        self.assertEqual(resolve(927, 3).selection.status, "coverage_gap")
        first = resolve(159, 1)
        for level in (2, 3, 7):
            self.assertEqual(resolve(159, level).certificate, first.certificate)

    def test_all_lifted_guards_survive(self):
        for n, level in ((159, 1), (327, 2), (1819, 3)):
            witness = resolve(n, level).witness
            self.assertIsNotNone(witness)
            modulus = 1 << witness.transport.certificate.depth
            for lift in (0, 1, 3):
                start = n + lift * modulus
                actual = maximal_odd_even_phase(start)
                self.assertEqual((actual.odd_run, actual.even_run),
                                 (witness.phase.odd_run, witness.phase.even_run))
                current = start
                for bit in witness.phase_used:
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                for source in witness.sources:
                    self.assertTrue(contains(source.certificate, current))
                    for bit in source.used_word:
                        self.assertEqual(current % 2, int(bit))
                        current = shortcut(current)
                self.assertLess(current, start)

    def clipping_witness(self):
        phase = maximal_odd_even_phase(7)
        source = make_certificate(12, 13, "1001")
        self.assertTrue(check_certificate(source).accepted)
        use = SourceUse(0, "checked long source", 13, 5, source, "100")
        transport = make_transport(16, 7, (phase.word, use.used_word))
        return TransferWitness(7, 1, phase, phase.word, (use,), 5, transport)

    def test_clipping_detects_crossing_inside_a_source(self):
        # 13 ->20 ->10 ->5 ->8 descends below13 at its final endpoint,
        # but with original target7 the successful prefix must stop at5.
        self.assertEqual(trace_to_target(13, "1001", 7), (5, "100"))
        witness = self.clipping_witness()
        self.assertTrue(check_witness(witness, verify_provenance=False).accepted)
        # This is a sound supplied tail, but it is not the precise tail the
        # frozen level-zero selector returns at13 (which is word10).
        self.assertFalse(check_witness(witness).accepted)
        bad_source = replace(witness.sources[0], endpoint=8, used_word="1001")
        self.assertFalse(check_witness(replace(witness, sources=(bad_source,), endpoint=8)).accepted)

    def test_tampered_targets_dependencies_and_guards_are_rejected(self):
        witness = self.clipping_witness()
        mutations = [
            replace(witness, target="current_checkpoint"),
            replace(witness, anchor=13),
            replace(witness, phase=replace(witness.phase, even_run=2)),
            replace(witness, phase=replace(witness.phase, even_run=True)),
            replace(witness, sources=(replace(witness.sources[0], source_level=1),)),
            replace(witness, sources=(replace(witness.sources[0], start=17),)),
            replace(witness, sources=(replace(witness.sources[0], certificate=
                make_certificate(12, 13, "1001", lower_bound=14)),)),
            replace(witness, transport=make_transport(15, 7, (witness.phase.word, "100"))),
        ]
        for mutated in mutations:
            self.assertFalse(check_witness(mutated, verify_provenance=False).accepted)
        # The last flat certificate is sound, but it fails to preserve the
        # more restrictive source cylinder claimed by this proof object.
        self.assertTrue(check_certificate(mutations[-1].transport.certificate).accepted)
        for malformed in ((42,), None, "bad"):
            bad_transport = replace(witness.transport, blocks=malformed)
            self.assertFalse(check_witness(replace(witness, transport=bad_transport),
                                           verify_provenance=False).accepted)

    def test_phase_endpoint_bit_preserves_maximality(self):
        phase = maximal_odd_even_phase(3)
        self.assertEqual(phase.word, "11000")
        good = TransferWitness(3, 1, phase, "1100", (), 2,
                               make_transport(6, 3, ("1100",)))
        self.assertTrue(check_witness(good).accepted)
        bad = replace(good, transport=make_transport(5, 3, ("1100",)))
        self.assertTrue(check_certificate(bad.transport.certificate).accepted)
        self.assertFalse(check_witness(bad).accepted)
        self.assertEqual(maximal_odd_even_phase(35).even_run, 4)
        self.assertEqual(maximal_odd_even_phase(67).even_run, 3)

    def test_typed_dependency_rank_allows_unbounded_resets(self):
        for level in range(1, 8):
            for anchor in (3, 159, 1819):
                reset = (1 << (100 * level)) + anchor
                entry = dependency_rank("resolve", level, anchor)
                drain = dependency_rank("drain", level, reset)
                source = dependency_rank("resolve", level - 1, reset)
                continuation = dependency_rank("drain", level, reset - 1)
                self.assertLess(drain, entry)
                self.assertLess(source, drain)
                self.assertLess(continuation, drain)

    def test_relative_completeness_finite_witnesses_and_deep_levels(self):
        for n in range(2, 301):
            witness = first_descent(n, 1000)
            self.assertIsNotNone(witness)
            result = resolve(n, witness[0])
            self.assertEqual(result.selection.status, "certified")
        clear_cache()
        result = resolve(159, 1500)
        self.assertEqual(result.level, 1)
        self.assertTrue(check_witness(result.witness).accepted)

    def test_unbounded_ladder_is_not_an_orbit_step_budget(self):
        for h in (59, 60, 80):
            word = "1" * h + "0" + "10" * (2 * h)
            n = affine_word(word).residue
            self.assertEqual(resolve(n, 0).selection.status, "coverage_gap")
            result = resolve(n, 1)
            self.assertEqual(result.level, 1)
            self.assertTrue(check_witness(result.witness).accepted)
            calls = len(result.witness.sources)
            self.assertGreater(calls, (h - 2) // 2)
            self.assertLessEqual(calls, 2 * h)
            self.assertTrue(all(source.certificate.word == "10" for source in result.witness.sources))

    def test_invalid_inputs_and_terminal(self):
        for n, level in ((0, 1), (-1, 1), (True, 1), (3, -1), (3, True), (3, 1.5)):
            with self.assertRaises(ValueError):
                resolve(n, level)
        for args in ((13, "000", 7), (1, "1", 7), (13, "", 7)):
            with self.assertRaises(ValueError):
                trace_to_target(*args)
        self.assertEqual(resolve(1, 3).selection.status, "terminal")
        self.assertFalse(check_witness({}).accepted)


if __name__ == "__main__":
    unittest.main()
