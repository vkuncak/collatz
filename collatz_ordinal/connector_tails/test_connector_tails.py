"""Independent flat replay, stopped-execution guards, and coverage checks."""
from dataclasses import replace
import unittest

from collatz_ordinal.arithmetic.certificates import affine_word, check_certificate, shortcut
from collatz_ordinal.even_connector.parser import recognize as previous_raw
from collatz_ordinal.even_connector.parser import select_certificate as previous_select
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import check_transport
from .parser import recognize, select_certificate
from .program import (
    Burst, Family, TailStage, check_family, check_program, contains,
    direct_tail_family, family_nodes, make_family, make_program_certificate,
    materialize, replay_family, required_lower_bounds,
)


class ConnectorTailTests(unittest.TestCase):
    def test_compressed_words_match_independent_flat_and_stopped_replay(self):
        families = (
            make_family(Burst((2,), 1)),
            make_family(Burst((3,), 1), 1),
            make_family(Burst((3,), 1), 2),
            make_family(Burst((2,), 1), 1, TailStage((3,), 4)),
            make_family(Burst((3,), 1), 0, TailStage((3,), 4)),
            direct_tail_family((), 2),
            direct_tail_family((2, 2, 2), 3),
            direct_tail_family((2, 3, 2), 4),
        )
        for family in families:
            self.assertTrue(check_family(family))
            certificate = materialize(family.program)
            word = ''.join('1' * a + '0' for a in family.first_burst.phase_lengths)
            word += '10' * family.first_burst.tail_pairs + '0' * family.connector_length
            if family.second is not None:
                word += ''.join('1' * a + '0' for a in family.second.phase_lengths)
                word += '10' * family.second.tail_pairs
            value = affine_word(word)
            self.assertEqual(certificate.word, word)
            self.assertEqual((certificate.steps, certificate.odd_steps, certificate.offset),
                             (value.steps, value.odd_steps, value.offset))
            self.assertEqual(certificate.residue % (1 << value.steps), value.residue)
            self.assertTrue(check_certificate(certificate).accepted)
            for lift in (0, 1, 3):
                n = certificate.least + lift * (1 << certificate.depth)
                current = n
                for bit in word:
                    self.assertGreater(current, 1)
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                replay = replay_family(family, n)
                self.assertEqual(replay['endpoint'], current)
                self.assertLess(current, n)

    def test_entire_new_class_and_exact_named_tier(self):
        family = direct_tail_family((2, 2, 2), 3)
        certificate = family.program
        self.assertEqual((certificate.depth, certificate.residue, certificate.lower_bound),
                         (24, 7571451, 17))
        self.assertEqual((certificate.odd_steps, certificate.offset), (15, 40690711))
        self.assertEqual(replay_family(family)['endpoint'], 6475573)
        for lift in (0, 1, 3):
            n = certificate.least + lift * (1 << certificate.depth)
            parsed = recognize(n)
            self.assertFalse(previous_raw(n).accepted)
            self.assertEqual(previous_select(n).status, 'coverage_gap')
            self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, 4).selection.status, 'certified')
            self.assertTrue(parsed.accepted)
            self.assertEqual(parsed.stages[1].phase_lengths, ())
            self.assertGreater(parsed.tail_records[0]['endpoint'], n)
            self.assertGreater(parsed.connector['endpoint'], n)
            self.assertTrue(check_transport(select_certificate(n).transport).accepted)
        greedy = recognize(certificate.least)
        self.assertEqual((greedy.stages[-1].tail_pairs, greedy.consumed_steps,
                          greedy.endpoint), (4, 26, 4856680))

    def test_arbitrary_preliminary_phases_use_the_same_named_tier(self):
        for preliminary, q in (((3, 2, 2), 4), ((2, 3, 2), 4), ((2, 2, 3), 4)):
            family = direct_tail_family(preliminary, q)
            for lift in (0, 1):
                n = family.program.least + lift * (1 << family.program.depth)
                self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, 4).selection.status, 'certified')
                self.assertEqual(previous_select(n).status, 'coverage_gap')
                self.assertTrue(recognize(n).accepted)

    def test_uniform_tiers_and_unbounded_needed_tail_work(self):
        for t in (3, 4, 6, 9, 12):
            family = direct_tail_family((2,) * t, t + 2)
            n = family.program.least
            replay = replay_family(family)
            r = t // 3
            entry = replay['stages'][1]['tail_entry']
            partial = 1 + 3 ** r * ((entry - 1) >> (2 * r))
            self.assertGreater(partial, n)
            self.assertEqual(resolve(n, t).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, t + 1).selection.status, 'certified')
            self.assertEqual(previous_select(n).status, 'coverage_gap')
            self.assertTrue(recognize(n).accepted)

    def test_stopped_one_is_excluded_from_a_long_bare_tail_family(self):
        n = 13256071
        first, b, second = Burst((3,), 1), 24, TailStage((), 1000)
        family = make_family(first, b, second)
        bounds = required_lower_bounds(first, b, second)
        self.assertEqual(bounds['bare_tail_entry_above_one'], n + 1)
        self.assertEqual(family.program.lower_bound, n + 1)
        self.assertFalse(contains(family, n))
        self.assertGreater(family.program.steps, 39 * n.bit_length())
        # Without the stopped-entry cutoff, both affine kernels accept
        # the unrestricted word at n, which hits one before that word ends.
        nodes, root = family_nodes(first, b, second)
        unchecked_stopped = make_program_certificate(nodes, root, 1 << (b - 1))
        self.assertEqual(unchecked_stopped.least, n)
        self.assertTrue(check_program(unchecked_stopped).accepted)
        self.assertTrue(check_certificate(materialize(unchecked_stopped)).accepted)
        self.assertFalse(check_family(replace(family, program=unchecked_stopped)))
        parsed = recognize(n)
        self.assertTrue(parsed.accepted)
        self.assertEqual((parsed.endpoint, parsed.consumed_steps), (1, 30))
        self.assertEqual(len(parsed.stages), 1)
        self.assertEqual(parsed.family.program.depth, 31)
        # The next eligible high lift is a valid long stopped word.
        self.assertLess(replay_family(family)['steps'], 39 * family.program.least.bit_length())

    def test_terminal_connector_keeps_the_endpoint_guard(self):
        family = make_family(Burst((3,), 1), 1)
        self.assertEqual((family.program.steps, family.program.depth), (7, 8))
        self.assertTrue(contains(family, 7))
        self.assertFalse(contains(family, 135))
        self.assertFalse(check_family(replace(family, program=replace(family.program, depth=7))))
        parsed = recognize(135)
        self.assertTrue(parsed.accepted)
        self.assertEqual((parsed.connector['length'], parsed.endpoint), (2, 43))
        # A following bare tail supplies the endpoint odd bit itself.
        direct = direct_tail_family((2, 2, 2), 3)
        self.assertEqual(direct.program.depth, direct.program.steps)
        self.assertIsNone(direct.program.endpoint_parity)

    def test_original_bit_cap_and_entire_prior_public_fallback(self):
        for a in (3, 4, 5):
            b = 3 ** a - 3
            n = (1 << a) * ((1 << (3 ** a)) + 1) // (3 ** (a + 1)) - 1
            parsed = recognize(n)
            self.assertEqual(parsed.accepted, a < 5)
            if a < 5:
                self.assertEqual(parsed.endpoint, 1)
            else:
                self.assertIn('bit-length guard', parsed.reason)
                self.assertEqual(previous_select(n).status, 'certified')
                self.assertEqual(select_certificate(n).status, 'certified')
        for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963,
                  9709639, 878598139, 10444635, 46435143,
                  77304607, 112449563, 128776443):
            prior, current = previous_select(n), select_certificate(n)
            self.assertIn(prior.status, ('certified', 'terminal'))
            self.assertEqual(prior.status, current.status)
        self.assertFalse(recognize(10444635).accepted)

    def test_finite_generated_family_completeness_and_earlier_success(self):
        cases = earlier = 0
        for phases in ((2,), (3,), (5,), (2, 5), (3, 2, 5)):
            for first_q in (1, 2):
                for b in (1, 2, 3):
                    for q in range(1, 7):
                        try:
                            family = make_family(Burst(phases, first_q), b, TailStage((), q))
                        except ValueError:
                            continue  # An expanding full slope supplies no descent family.
                        for lift in (0, 1):
                            n = family.program.least + lift * (1 << family.program.depth)
                            replay_family(family, n)
                            parsed = recognize(n)
                            self.assertTrue(parsed.accepted)
                            self.assertLess(parsed.consumed_steps, 39 * n.bit_length())
                            cases += 1
                            earlier += len(parsed.stages) == 1
        self.assertEqual((cases, earlier), (344, 264))

    def test_finite_reset_residuals_are_not_silently_accepted(self):
        for j, q, even in ((6, 1, True), (14, 1, False), (22, 1, True), (30, 3, True)):
            n = ((1 << (6 * j + 2)) - 13) // 9
            old, new = previous_raw(n), recognize(n)
            self.assertFalse(old.accepted)
            self.assertIn('cannot begin', old.reason)
            self.assertFalse(new.accepted)
            self.assertEqual(new.stages[1], TailStage((), q))
            self.assertGreater(new.tail_records[1]['endpoint'], n)
            self.assertEqual(new.tail_records[1]['endpoint'] % 2 == 0, even)
            self.assertIn('another even connector' if even else 'another stage', new.reason)
        self.assertEqual(select_certificate(703).status, 'coverage_gap')

    def test_uniform_reset_subclass_requires_another_connector(self):
        for j in (6, 38, 70, 102):
            n = ((1 << (6 * j + 2)) - 13) // 9
            parsed = recognize(n)
            self.assertFalse(parsed.accepted)
            self.assertEqual(parsed.stages[1], TailStage((), 1))
            entry = parsed.connector['endpoint']
            endpoint = parsed.tail_records[1]['endpoint']
            self.assertEqual(entry % 16, 13)
            self.assertEqual(endpoint, (3 ** (6 * j + 1) + 13) // 64)
            self.assertEqual(endpoint % 4, 2)
            self.assertGreater(endpoint // 2, n)
            self.assertIn('another even connector', parsed.reason)

    def test_raw_preservation_and_natural_budget(self):
        for n in tuple(range(2, 1501)) + (77304607, 112449563, 128776443, 7571451):
            prior, parsed = previous_raw(n), recognize(n)
            if prior.accepted:
                self.assertTrue(parsed.accepted)
                self.assertEqual(parsed.endpoint, prior.endpoint)
                self.assertEqual(parsed.consumed_steps, prior.consumed_steps)
                self.assertEqual([s.as_dict() for s in parsed.stages],
                                 [s.as_dict() for s in prior.bursts])
            self.assertLessEqual(parsed.consumed_steps, parsed.bit_budget)
            self.assertLessEqual(parsed.phase_reads, parsed.bit_budget // 3 + 1)
            self.assertTrue(all(0 <= after < before for before, after in parsed.dependency_trace))

    def test_malformed_grammar_and_mutated_guards_are_rejected(self):
        family = direct_tail_family((2, 2, 2), 3)
        for change in (
            replace(family, connector_length=0),
            replace(family, program=replace(family.program, offset=family.program.offset + 1)),
            replace(family, program=replace(family.program, residue=family.program.residue ^ 1)),
            replace(family, program=replace(family.program, lower_bound=2)),
            Family(42, 1, TailStage((), 3), family.program),
        ):
            self.assertFalse(check_family(change))
        for phases, q in (((), 0), ((), True), ((1,), 1), ([2], 1)):
            with self.assertRaises(ValueError):
                TailStage(phases, q)
        with self.assertRaises(ValueError):
            make_family(Burst((3,), 1), 0, TailStage((), 3))
        for b in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                make_family(Burst((3,), 1), b)
        for n in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                recognize(n)
        with self.assertRaises(ValueError):
            replay_family(family, family.program.least + 1)


if __name__ == '__main__':
    unittest.main()
