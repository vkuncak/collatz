"""Flat exact certificates, fresh source exclusions, and a bridge family.

Generic connector certificates make no hierarchy-tier claim. The named
bridge uses P5 T1 0, which expands its original input, before a final
terminal-ladder group. Its one 00 block requires a new frozen-bank proof.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re

from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, check_certificate, make_certificate,
)
from collatz_ordinal.recursive_families.families import replay_tail
from collatz_ordinal.switching_families.families import maximal_odd_even_phase, seed_suffix_transfers
from collatz_ordinal.transport.transport import SEED_TAIL, contains, valuation_two
from collatz_ordinal.two_burst_arithmetic.arithmetic import BurstSpec


@dataclass(frozen=True)
class FlatFamily:
    bursts: tuple[BurstSpec, ...]
    connector_length: int
    certificate: Certificate

    @property
    def phase_bits(self) -> int:
        return sum(burst.phase_bits for burst in self.bursts)

    @property
    def tail_pairs(self) -> int:
        return sum(burst.tail_pairs for burst in self.bursts)

    def as_dict(self) -> dict:
        return {'bursts': [burst.as_dict() for burst in self.bursts],
                'connector_length': self.connector_length,
                'certificate': self.certificate.as_dict()}


@dataclass(frozen=True)
class BridgeFamily:
    first_prefix: tuple[int, ...]
    second_prefix: tuple[int, ...]
    h: int
    q: int
    flat: FlatFamily

    @property
    def certificate(self) -> Certificate:
        return self.flat.certificate

    @property
    def minimum_tier(self) -> int:
        return len(self.first_prefix) + len(self.second_prefix) + 2

    def as_dict(self) -> dict:
        return {'family': 'expanding_P5_T1_even_bridge',
                'first_prefix': list(self.first_prefix),
                'second_prefix': list(self.second_prefix), 'h': self.h, 'q': self.q,
                'minimum_frozen_tier': self.minimum_tier, 'flat': self.flat.as_dict()}


@dataclass(frozen=True)
class LadderFamily:
    t: int
    s: int
    h: int
    bridge: BridgeFamily

    @property
    def certificate(self) -> Certificate:
        return self.bridge.certificate

    @property
    def minimum_tier(self) -> int:
        return self.t + self.s + 2

    def as_dict(self) -> dict:
        return {'family': 'uniform_even_bridge_ladder', 't': self.t,
                's': self.s, 'h': self.h, 'bridge': self.bridge.as_dict()}


def flat_family(bursts: tuple[BurstSpec, ...], connector_length: int = 0) -> FlatFamily:
    if (type(bursts) is not tuple or not 1 <= len(bursts) <= 2
            or any(not isinstance(burst, BurstSpec) for burst in bursts)):
        raise ValueError('require one or two valid bursts')
    if type(connector_length) is not int or connector_length < 0:
        raise ValueError('connector length must be a nonnegative integer')
    word = bursts[0].word + '0' * connector_length
    if len(bursts) == 2:
        word += bursts[1].word
    affine = affine_word(word)
    delta = (1 << affine.steps) - 3 ** affine.odd_steps
    if delta <= 0:
        raise ValueError('the complete original-target slope does not contract')
    cutoff = max(2, affine.offset // delta + 1,
                 (1 << (connector_length - 1)) if connector_length else 2)
    depth, residue = affine.steps, affine.residue
    if connector_length and len(bursts) == 1:
        # The full maximal even run ends odd, even if this closes the target.
        depth += 1
        residue = (((1 << affine.steps) - affine.offset)
                   * pow(3 ** affine.odd_steps, -1, 1 << depth)) % (1 << depth)
    certificate = make_certificate(depth, residue, word, cutoff)
    if not check_certificate(certificate).accepted:
        raise AssertionError('the full original-target cutoff failed')
    return FlatFamily(bursts, connector_length, certificate)


def check_flat_family(family: FlatFamily) -> bool:
    if not isinstance(family, FlatFamily):
        return False
    try:
        return family == flat_family(family.bursts, family.connector_length)
    except (TypeError, ValueError, AttributeError):
        return False


def bridge_family(first_prefix: tuple[int, ...], second_prefix: tuple[int, ...],
                  h: int, q: int) -> BridgeFamily:
    if (any(type(values) is not tuple or any(type(a) is not int or a < 2 for a in values)
            for values in (first_prefix, second_prefix))
            or type(h) is not int or h < 3 or type(q) is not int or q < 4):
        raise ValueError('require phase tuples with runs>=2, terminal h>=3, and q>=4')
    flat = flat_family((BurstSpec(first_prefix + (5,), 1),
                        BurstSpec(second_prefix + (h,), q)), 1)
    return BridgeFamily(first_prefix, second_prefix, h, q, flat)


def check_bridge(family: BridgeFamily) -> bool:
    if not isinstance(family, BridgeFamily):
        return False
    try:
        return family == bridge_family(family.first_prefix, family.second_prefix, family.h, family.q)
    except (TypeError, ValueError, AttributeError):
        return False


def ladder_family(t: int, s: int, h: int) -> LadderFamily:
    if (any(type(value) is not int for value in (t, s, h))
            or t < 0 or s < 0 or h < t + s + 3):
        raise ValueError('require t,s>=0 and h>=t+s+3')
    bridge = bridge_family((2,) * t, (2,) * s, h, 2 * h)
    if (bridge.certificate.steps, bridge.certificate.odd_steps) != (
            3 * (t + s) + 5 * h + 10, 2 * (t + s) + 3 * h + 6):
        raise AssertionError('uniform ladder word counts disagree')
    return LadderFamily(t, s, h, bridge)


def check_ladder(family: LadderFamily) -> bool:
    if not isinstance(family, LadderFamily):
        return False
    try:
        return family == ladder_family(family.t, family.s, family.h)
    except (TypeError, ValueError, AttributeError):
        return False


def replay_family(family: FlatFamily, n: int | None = None) -> dict:
    if not check_flat_family(family):
        raise ValueError('invalid flat family')
    certificate = family.certificate
    n = certificate.least if n is None else n
    if not contains(certificate, n):
        raise ValueError('input violates a residue, cutoff, or endpoint guard')
    current, rows, connector = n, [], None
    b = family.connector_length
    if b > n.bit_length():
        raise AssertionError('the original-input connector bound failed')
    for index, burst in enumerate(family.bursts):
        start = current
        for a in burst.phase_lengths:
            phase = maximal_odd_even_phase(current)
            if (phase.odd_run, phase.even_run) != (a, 1) or phase.endpoint <= current:
                raise AssertionError('actual expanding-phase guards failed')
            current = phase.endpoint
        entry = current
        maximum = valuation_two(entry - 1) // 2
        current = replay_tail(entry, burst.tail_pairs, False).endpoint
        if not entry ** 3 < current ** 4:
            raise AssertionError('the independent tail inequality failed')
        rows.append({'start': start, 'phase_lengths': list(burst.phase_lengths),
                     'tail_entry': entry, 'tail_pairs': burst.tail_pairs,
                     'maximal_tail_pairs': maximum, 'endpoint': current,
                     'below_original_target': current < n})
        if index == 0 and b:
            before = current
            if maximum != burst.tail_pairs or valuation_two(current) != b:
                raise AssertionError('maximal first-tail or even-connector guard failed')
            current >>= b
            if current % 2 != 1:
                raise AssertionError('the maximal even endpoint is not odd')
            connector = {'before': before, 'length': b, 'endpoint': current,
                         'below_original_target': current < n}
        if index + 1 < len(family.bursts):
            if maximum != burst.tail_pairs or current % 4 != 3:
                raise AssertionError('the second burst lacks its maximal odd-start guard')
    expected = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
    if current != expected or not 1 <= current < n:
        raise AssertionError('the complete original target was not closed')
    ell, pairs, bits = family.phase_bits, family.tail_pairs, n.bit_length()
    if not 2 * ell < 15 * pairs + 36 * b:
        raise AssertionError('the complete slope bound failed')
    if len(rows) == 2:
        first, last = rows[0]['endpoint'], rows[1]['endpoint']
        if not (3 ** (3 * pairs) < first ** 3 * last ** 3 < (1 << (3 * b)) * n ** 7
                and 19 * pairs < 12 * b + 28 * bits):
            raise AssertionError('the two-tail endpoint bound failed')
        precise_bound = 14 * bits + 25 * b
    else:
        if not (3 ** pairs < rows[0]['endpoint'] < (1 << b) * n
                and 19 * pairs < 12 * b + 12 * bits):
            raise AssertionError('the immediate-connector/one-tail bound failed')
        precise_bound = 6 * bits + 25 * b
    if not certificate.steps < precise_bound <= 39 * bits:
        raise AssertionError('the proved original-input length budget failed')
    return {'original_target': n, 'bursts': rows, 'connector': connector,
            'endpoint': current, 'input_bit_length': bits,
            'phase_bits': ell, 'tail_pairs': pairs, 'full_word_length': certificate.steps,
            'precise_length_bound': precise_bound, 'complete_length_budget': 39 * bits}


def replay_bridge(family: BridgeFamily, n: int | None = None) -> dict:
    if not check_bridge(family):
        raise ValueError('invalid named bridge')
    result = replay_family(family.flat, n)
    original = result['original_target']
    if (result['bursts'][0]['endpoint'] <= original
            or result['connector']['endpoint'] <= original
            or result['bursts'][0]['maximal_tail_pairs'] != 1):
        raise AssertionError('the whole expanding bridge must leave the original target open')
    result.update(minimum_frozen_tier=family.minimum_tier,
                  cycle10_raw_status='coverage_gap',
                  cycle10_gap_reason='first maximal tail ends even above the original target')
    return result


def ladder_endpoint(family: LadderFamily, n: int) -> Fraction:
    if not check_ladder(family) or type(n) is not int or n < 1:
        raise ValueError('require a checked ladder and positive integer input')
    nu, mu = Fraction(9, 8), Fraction(729, 512)
    beta = Fraction(1, 2) * Fraction(27, 32) ** family.h
    gamma = Fraction(3, 4) ** (2 * family.h)
    return (beta * mu * nu ** (family.t + family.s) * (n + 5) + 1
            - beta * (Fraction(97, 128) * nu ** family.s + 4)
            - Fraction(3, 2) * gamma)


def replay_ladder(family: LadderFamily, n: int | None = None) -> dict:
    if not check_ladder(family):
        raise ValueError('invalid uniform bridge ladder')
    result = replay_bridge(family.bridge, n)
    n = result['original_target']
    if ladder_endpoint(family, n) != result['endpoint']:
        raise AssertionError('the independent closed endpoint disagrees with the word')
    entry = result['bursts'][-1]['tail_entry']
    midway = replay_tail(entry, family.h, False).endpoint
    if not midway > n or not n > 3 ** (2 * family.h):
        raise AssertionError('the uniform unbounded-work or input-size bound failed')
    result.update(t=family.t, s=family.s, h=family.h,
                  after_h_final_pairs=midway,
                  after_h_final_pairs_above_original=True)
    return result


def fresh_catalog_audit() -> dict:
    words = [transfer.transport.certificate.word for transfer in seed_suffix_transfers()]
    odd = [word for word in words if word.startswith('1')]
    if not all(word.endswith('00') for word in odd):
        raise AssertionError('the frozen bank endpoint premise changed')
    if any('10101010' in word for word in words):
        raise AssertionError('the frozen bank alternating-prefix premise changed')
    if not all(3 ** affine_word(word).odd_steps < 1 << len(word) for word in odd):
        raise AssertionError('a supposedly descending bank word lacks contracting slope')
    seed_zero_blocks = len(re.findall('0{2,}', SEED_TAIL))
    if seed_zero_blocks < 2 or '10101010' in '110' * 3 + SEED_TAIL + '00':
        raise AssertionError('the whole pumped-family premises changed')
    pure = [word for word in odd if re.fullmatch('10{2,}', word)]
    return {'bank_size': len(words), 'odd_bank_size': len(odd),
            'odd_bank_words_end_00': True, 'odd_bank_words_contract': True,
            'bank_avoids_four_pairs': True, 'pure_odd_even_bank_words': pure,
            'seed_separated_multi_zero_blocks': seed_zero_blocks,
            'all_pumped_words_have_at_least_two_separated_multi_zero_blocks': True,
            'all_pumped_words_avoid_four_pairs': True}


def bridge_bank_exclusion_audit(family: BridgeFamily) -> dict:
    if not check_bridge(family):
        raise ValueError('require a checked named bridge')
    fresh_catalog_audit()
    word = family.certificate.word
    positions = [i for i in range(len(word) - 1) if word[i:i + 2] == '00']
    if len(positions) != 1 or '10101010' not in word:
        raise AssertionError('the new single-00-block exclusion hypotheses fail')
    prefix = word[:positions[0] + 2]
    affine = affine_word(prefix)
    if not 3 ** affine.odd_steps > 1 << affine.steps:
        raise AssertionError('the only prefix ending00 must expand')
    compatible = []
    for transfer in seed_suffix_transfers():
        bank = transfer.transport.certificate.word
        if bank.startswith('1') and (word.startswith(bank) or bank.startswith(word)):
            compatible.append(bank)
    if compatible:
        raise AssertionError('a supposedly excluded bank word is prefix-compatible')
    return {'single_00_position_one_based': positions[0] + 1,
            'prefix_ending_00_steps': affine.steps,
            'prefix_ending_00_multiplier': 3 ** affine.odd_steps,
            'prefix_ending_00_denominator': 1 << affine.steps,
            'compatible_odd_bank_words': compatible}


def uniform_strict_gain_density() -> Fraction:
    """Exact W density for t+s>=2,h>=t+s+3; not a full-domain density."""
    return Fraction(383, 31 * 65025 * (1 << 27))


def three_cylinder_density() -> Fraction:
    return Fraction(3, 1 << 27)


def even_reset_connector(j: int) -> dict:
    """Even-index reset family, including a remaining uniform raw gap."""
    if type(j) is not int or j < 2 or j % 2:
        raise ValueError('require an even integer j>=2')
    n = ((1 << (6 * j + 2)) - 13) // 9
    first = maximal_odd_even_phase(n)
    second = maximal_odd_even_phase(first.endpoint)
    h = 6 * j - 1
    entry = (3 ** h - 1) // 2
    end = (3 ** (6 * j) - 1) // 8
    b = valuation_two(j)
    after = end >> b
    if ((first.odd_run, first.even_run, first.endpoint) != (2, 1, (1 << h) - 1)
            or (second.odd_run, second.even_run, second.endpoint) != (h, 1, entry)
            or valuation_two(entry - 1) != 2 or valuation_two(end) != b
            or replay_tail(entry, 1, False).endpoint != end
            or not end > after > n or not b <= n.bit_length() == 6 * j - 1):
        raise AssertionError('the even reset and connector identities failed')
    if j % 8 == 6 and (after % 4 != 1 or valuation_two(after + 1) != 1):
        raise AssertionError('the uniform second-run-one obstruction failed')
    return {'j': j, 'original_start': n, 'first_phase_lengths': [2, h],
            'first_tail_pairs': 1, 'first_tail_endpoint': end,
            'connector_length': b, 'connector_endpoint': after,
            'connector_within_original_bit_budget': True,
            'connector_endpoint_above_original': True,
            'next_odd_run': valuation_two(after + 1),
            'raw_status_proved': ('coverage_gap_second_run_one' if j % 8 == 6
                                  else 'not_decided_by_this_lemma')}


def long_connector_exception(a: int) -> dict:
    """A true b>B guard exception that the old structural fallback accepts.

    For a>=5, k=3^a and b=k-3, the actual P_a T1 ends at2^b and its
    maximal even run reaches1, but the original input has bitlength<b.
    """
    if type(a) is not int or a < 5:
        raise ValueError('require an integer a>=5')
    k = 3 ** a
    cofactor, remainder = divmod((1 << k) + 1, 3 ** (a + 1))
    if remainder or cofactor % 2 == 0 or cofactor % 3 == 0:
        raise AssertionError('the exact 3-adic divisibility premise failed')
    n = (cofactor << a) - 1
    b = k - 3
    phase = maximal_odd_even_phase(n)
    entry = ((1 << (b + 2)) - 1) // 3
    if ((phase.odd_run, phase.even_run, phase.endpoint) != (a, 1, entry)
            or valuation_two(entry - 1) != 2
            or replay_tail(entry, 1, False).endpoint != 1 << b
            or not n < (1 << (b - 1)) or not n.bit_length() < b):
        raise AssertionError('the long-connector obstruction identities failed')
    return {'a': a, 'k': k, 'original_start': n, 'original_bit_length': n.bit_length(),
            'phase_odd_run': a, 'first_tail_pairs': 1,
            'first_tail_endpoint': 1 << b, 'connector_length': b,
            'maximal_connector_endpoint': 1,
            'connector_exceeds_original_bit_budget': True,
            'full_descent_steps': a + 3 + b,
            'scope': 'raw connector-cap exclusion; old interrupted-family fallback accepts'}
