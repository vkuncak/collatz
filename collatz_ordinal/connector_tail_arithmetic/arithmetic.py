"""Exact whole-class certificates and scoped frozen-tier theorems.

Direct tails after the expanding bridge P5 T1 0 are new beyond the
Cycle-11 public grammar when there are at least three preliminary phases.
The separate variable-b uniform family is already admitted by Cycle 11;
its contribution here is a stronger theorem, not a new coverage claim.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re

from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, check_certificate, make_certificate,
)
from collatz_ordinal.switching_families.families import (
    maximal_odd_even_phase, seed_suffix_transfers,
)
from collatz_ordinal.transport.transport import SEED_TAIL, contains, valuation_two


BRIDGE = '111110100'
DIRECT_MARKER = BRIDGE + '10'


def _phase_lengths(values: tuple[int, ...]) -> None:
    if (type(values) is not tuple
            or any(type(a) is not int or a < 2 for a in values)):
        raise ValueError('phase lengths must be a tuple of integers at least two')


def _certificate(word: str, connector_length: int) -> Certificate:
    affine = affine_word(word)
    delta = (1 << affine.steps) - 3 ** affine.odd_steps
    if delta <= 0:
        raise ValueError('the complete original-target slope must contract')
    cutoff = max(2, affine.offset // delta + 1, 1 << (connector_length - 1))
    certificate = make_certificate(affine.steps, affine.residue, word, cutoff)
    if not check_certificate(certificate).accepted:
        raise AssertionError('the exact original-target certificate failed')
    return certificate


@dataclass(frozen=True)
class DirectTailFamily:
    phase_lengths: tuple[int, ...]
    q: int
    certificate: Certificate

    @property
    def minimum_tier(self) -> int:
        return len(self.phase_lengths) + 1

    @property
    def strict_cycle11_gain(self) -> bool:
        return len(self.phase_lengths) >= 3

    def as_dict(self) -> dict:
        return {'family': 'expanding_bridge_then_direct_tail',
                'phase_lengths': list(self.phase_lengths), 'tail_pairs': self.q,
                'minimum_frozen_tier': self.minimum_tier,
                'strict_cycle11_public_gain': self.strict_cycle11_gain,
                'certificate': self.certificate.as_dict()}


@dataclass(frozen=True)
class VariableBridgeFamily:
    t: int
    u: int
    b: int
    h: int
    certificate: Certificate

    @property
    def bridge_odd_run(self) -> int:
        return 2 * self.b + 3

    @property
    def final_tail_pairs(self) -> int:
        return 2 * self.h

    @property
    def minimum_tier(self) -> int:
        return self.t + self.u + 2

    def as_dict(self) -> dict:
        return {'family': 'uniform_variable_even_bridge',
                't': self.t, 'u': self.u, 'b': self.b, 'h': self.h,
                'bridge_odd_run': self.bridge_odd_run,
                'final_tail_pairs': self.final_tail_pairs,
                'minimum_frozen_tier': self.minimum_tier,
                'scope': 'strengthened theorem for classes already admitted by Cycle 11',
                'certificate': self.certificate.as_dict()}


def direct_tail_class(phase_lengths: tuple[int, ...], q: int) -> DirectTailFamily:
    """General preliminary list, followed by A=P5 T1 0 and a direct Tq.

The marker audit, not a four-pair hypothesis, permits every q>=1 whose
complete affine slope contracts. The tail entry expands the original
input, so the generic bare-tail entry>1 guard holds automatically.
"""
    _phase_lengths(phase_lengths)
    if type(q) is not int or q < 1:
        raise ValueError('the final tail must have a positive integer pair count')
    word = ''.join('1' * a + '0' for a in phase_lengths) + BRIDGE + '10' * q
    certificate = _certificate(word, 1)
    return DirectTailFamily(phase_lengths, q, certificate)


def direct_tail_family(k: int, q: int) -> DirectTailFamily:
    """The P2^k specialization of direct_tail_class."""
    if type(k) is not int or k < 0:
        raise ValueError('k must be a nonnegative integer')
    return direct_tail_class((2,) * k, q)


def check_direct_tail(family: DirectTailFamily) -> bool:
    if not isinstance(family, DirectTailFamily):
        return False
    try:
        return family == direct_tail_class(family.phase_lengths, family.q)
    except (TypeError, ValueError, AttributeError):
        return False


def uniform_tail_family(t: int) -> DirectTailFamily:
    if type(t) is not int or t < 3:
        raise ValueError('the strict-gain uniform family requires t>=3')
    return direct_tail_family(t, t + 2)


def variable_bridge_family(t: int, u: int, b: int, h: int) -> VariableBridgeFamily:
    if (any(type(x) is not int for x in (t, u, b, h))
            or t < 0 or u < 0 or b < 1 or h < t + u + b + 2):
        raise ValueError('require t,u>=0, b>=1, and h>=t+u+b+2')
    H = 2 * b + 3
    word = ('110' * t + '1' * H + '0' + '10' + '0' * b
            + '110' * u + '1' * h + '0' + '10' * (2 * h))
    certificate = _certificate(word, b)
    if (certificate.steps, certificate.odd_steps) != (
            3 * (t + u) + 3 * b + 5 * h + 7,
            2 * (t + u) + 2 * b + 3 * h + 4):
        raise AssertionError('the uniform variable-bridge counts disagree')
    return VariableBridgeFamily(t, u, b, h, certificate)


def check_variable_bridge(family: VariableBridgeFamily) -> bool:
    if not isinstance(family, VariableBridgeFamily):
        return False
    try:
        return family == variable_bridge_family(family.t, family.u, family.b, family.h)
    except (TypeError, ValueError, AttributeError):
        return False


def fresh_catalog_audit() -> dict:
    """Finite premises for the new marker proof and variable-b proof.

Four pump repetitions and ten appended zeros contain every length-eleven
boundary window in every pumped word, as well as its shorter windows.
"""
    words = [x.transport.certificate.word for x in seed_suffix_transfers()]
    odd = [word for word in words if word.startswith('1')]
    pump_window = '110' * 4 + SEED_TAIL + '0' * 10
    if not all(word.endswith('00') for word in odd):
        raise AssertionError('an odd bank word no longer ends00')
    if not all(3 ** affine_word(word).odd_steps < 1 << len(word) for word in odd):
        raise AssertionError('an odd bank word no longer contracts')
    if any(DIRECT_MARKER in word for word in words) or DIRECT_MARKER in pump_window:
        raise AssertionError('the new direct-tail marker exclusion failed')
    if any(word.startswith('10010') for word in words):
        raise AssertionError('a longer bank source can cross the bridge-child block')
    pure = [word for word in odd if re.fullmatch('10{2,}', word)]
    if pure != ['100']:
        raise AssertionError('the pure odd/even bank inventory changed')
    separated = len(re.findall('0{2,}', SEED_TAIL))
    if separated < 2:
        raise AssertionError('the pumped seed lacks two separated zero blocks')
    if any('10101010' in word for word in words) or '10101010' in pump_window:
        raise AssertionError('the variable-bridge four-pair exclusion failed')
    maximum = max(map(len, odd))
    max_k = max(0, (maximum - len(BRIDGE)) // 3)
    if any(word.startswith('110' * k + BRIDGE)
           for word in odd for k in range(max_k + 1)):
        raise AssertionError('a P2-only bridge prefix unexpectedly enters the bank')
    return {'bank_size': len(words), 'odd_bank_size': len(odd),
            'maximum_odd_bank_steps': maximum,
            'odd_bank_words_end_00_and_contract': True,
            'direct_marker': DIRECT_MARKER,
            'all_bank_words_avoid_direct_marker': True,
            'all_pumped_words_avoid_direct_marker': True,
            'pump_boundary_window': pump_window,
            'no_bank_word_starts_10010': True,
            'pure_odd_even_bank_words': pure,
            'seed_separated_multi_zero_blocks': separated,
            'bank_and_pumps_avoid_four_pairs': True,
            'maximum_P2_prefix_count_needing_check': max_k,
            'P2_bridge_bank_extensions': []}


def direct_tail_bank_exclusion(family: DirectTailFamily) -> dict:
    if not check_direct_tail(family):
        raise ValueError('require a checked direct-tail family')
    fresh_catalog_audit()
    word = family.certificate.word
    occurrences = [i for i in range(len(word) - 1) if word[i:i + 2] == '00']
    if len(occurrences) != 1 or DIRECT_MARKER not in word:
        raise AssertionError('the one-block marker hypotheses failed')
    prefix = affine_word(word[:occurrences[0] + 2])
    if not 3 ** prefix.odd_steps > 1 << prefix.steps:
        raise AssertionError('the only prefix ending00 must expand')
    odd = [x.transport.certificate.word for x in seed_suffix_transfers()
           if x.transport.certificate.word.startswith('1')]
    if any(word.startswith(bank) or bank.startswith(word) for bank in odd):
        raise AssertionError('an odd bank word is prefix-compatible')
    return {'single_00_position_one_based': occurrences[0] + 1,
            'expanding_prefix_steps': prefix.steps,
            'expanding_prefix_odd_steps': prefix.odd_steps,
            'direct_marker_present': True, 'compatible_odd_bank_words': []}


def variable_bridge_bank_exclusion(family: VariableBridgeFamily) -> dict:
    if not check_variable_bridge(family):
        raise ValueError('require a checked variable-bridge family')
    fresh_catalog_audit()
    word = family.certificate.word
    blocks = list(re.finditer('0{2,}', word))
    if len(blocks) != 1 or len(blocks[0].group()) != family.b + 1:
        raise AssertionError('the unique contiguous zero-block guard failed')
    prefix = affine_word(word[:blocks[0].end()])
    if not 3 ** prefix.odd_steps > 1 << prefix.steps or '10101010' not in word:
        raise AssertionError('the variable-b bank-exclusion hypotheses failed')
    for transfer in seed_suffix_transfers():
        bank = transfer.transport.certificate.word
        if bank.startswith('1') and (word.startswith(bank) or bank.startswith(word)):
            raise AssertionError('a variable-b word is compatible with an odd bank word')
    return {'multi_zero_block_length': family.b + 1,
            'number_of_00_occurrences': family.b,
            'full_bridge_prefix_steps': prefix.steps,
            'full_bridge_prefix_odd_steps': prefix.odd_steps,
            'all_prefixes_ending_inside_block_expand': True,
            'compatible_odd_bank_words': []}


def _phase(n: int, a: int) -> int:
    phase = maximal_odd_even_phase(n)
    if (phase.odd_run, phase.even_run) != (a, 1) or not phase.endpoint > n > 1:
        raise AssertionError('an actual maximal expanding phase guard failed')
    return phase.endpoint


def _tail(entry: int, q: int) -> int:
    if type(entry) is not int or entry <= 1 or entry % 2 == 0:
        raise AssertionError('a stopped alternating tail must start odd above one')
    if valuation_two(entry - 1) < 2 * q:
        raise AssertionError('the alternating tail guard failed')
    endpoint = 1 + 3 ** q * ((entry - 1) >> (2 * q))
    if not 3 ** q < endpoint < entry or not entry ** 3 < endpoint ** 4:
        raise AssertionError('the exact alternating-tail endpoint bounds failed')
    return endpoint


def _endpoint(certificate: Certificate, n: int) -> int:
    endpoint, remainder = divmod(3 ** certificate.odd_steps * n + certificate.offset,
                                1 << certificate.steps)
    if remainder or not 1 <= endpoint < n:
        raise AssertionError('the full affine word does not close the original target')
    return endpoint


def _budget(n: int, ell: int, pairs: int, b: int, first: int, last: int,
            steps: int) -> dict:
    bits = n.bit_length()
    if not b <= bits:
        raise AssertionError('the original-input connector cap failed')
    if not 2 * ell < 15 * pairs + 36 * b:
        raise AssertionError('the complete slope inequality failed')
    if not (3 ** (3 * pairs) < first ** 3 * last ** 3 < (1 << (3 * b)) * n ** 7
            and 19 * pairs < 12 * b + 28 * bits):
        raise AssertionError('the complete two-tail bound failed')
    if not steps < 14 * bits + 25 * b <= 39 * bits:
        raise AssertionError('the complete original-input length budget failed')
    return {'input_bit_length': bits, 'phase_bits': ell, 'tail_pairs': pairs,
            'full_word_length': steps, 'precise_length_bound': 14 * bits + 25 * b,
            'complete_length_budget': 39 * bits}


def replay_direct_tail(family: DirectTailFamily, n: int | None = None) -> dict:
    if not check_direct_tail(family):
        raise ValueError('invalid direct-tail family')
    c = family.certificate
    n = c.least if n is None else n
    if not contains(c, n):
        raise ValueError('input violates the exact class guard')
    current = n
    for a in family.phase_lengths:
        current = _phase(current, a)
    bridge_start = current
    entry = _phase(bridge_start, 5)
    if valuation_two(entry - 1) != 2:
        raise AssertionError('the first maximal tail must have exactly one pair')
    first = _tail(entry, 1)
    if valuation_two(first) != 1:
        raise AssertionError('the maximal even connector must have length one')
    after = first // 2
    if not first > after > n or after % 4 != 1:
        raise AssertionError('the direct-tail entry must remain above the original target')
    if Fraction(after) != Fraction(729 * bridge_start + 697, 512):
        raise AssertionError('the independent bridge formula disagrees')
    endpoint = _tail(after, family.q)
    if endpoint != _endpoint(c, n):
        raise AssertionError('the independent final tail and complete word disagree')
    ell = sum(a + 1 for a in family.phase_lengths) + 6
    budget = _budget(n, ell, 1 + family.q, 1, first, endpoint, c.steps)
    return {'original_target': n, 'phase_lengths': list(family.phase_lengths),
            'bridge_start': bridge_start, 'first_tail_entry': entry,
            'first_maximal_tail_pairs': 1, 'first_tail_endpoint': first,
            'connector_length': 1, 'connector_endpoint': after,
            'connector_endpoint_above_original': True,
            'connector_endpoint_mod4': 1, 'bare_tail_entry_above_one': True,
            'final_tail_pairs': family.q,
            'maximal_final_tail_pairs': valuation_two(after - 1) // 2,
            'endpoint': endpoint, 'minimum_frozen_tier': family.minimum_tier,
            'cycle11_raw_status_proved': 'coverage_gap',
            'cycle11_public_status_proved': ('coverage_gap' if family.strict_cycle11_gain
                                             else 'certified_by_S3_fallback'),
            **budget}


def uniform_tail_endpoint(t: int, n: int) -> Fraction:
    if type(t) is not int or t < 3 or type(n) is not int or n < 1:
        raise ValueError('require t>=3 and a positive integer input')
    nu, gamma = Fraction(9, 8), Fraction(3, 4) ** (t + 2)
    return 1 + gamma * (nu ** (t + 3) * (n + 5) - Fraction(865, 128))


def replay_uniform_tail(family: DirectTailFamily, n: int | None = None) -> dict:
    if (not check_direct_tail(family) or len(family.phase_lengths) < 3
            or any(a != 2 for a in family.phase_lengths)
            or family.q != len(family.phase_lengths) + 2):
        raise ValueError('require a member of the uniform W_t family')
    result = replay_direct_tail(family, n)
    t, n = len(family.phase_lengths), result['original_target']
    if (family.certificate.steps, family.certificate.odd_steps) != (5 * t + 13, 3 * t + 8):
        raise AssertionError('the uniform direct-tail word counts disagree')
    if uniform_tail_endpoint(t, n) != result['endpoint']:
        raise AssertionError('the independent uniform endpoint formula disagrees')
    j = (t + 3) // 3
    midpoint = _tail(result['connector_endpoint'], j)
    if not midpoint > n:
        raise AssertionError('the proved necessary final-tail work failed')
    result.update(t=t, after_j_final_pairs=midpoint, j=j,
                  j_final_pairs_still_above_original=True)
    return result


def variable_bridge_endpoint(family: VariableBridgeFamily, n: int) -> Fraction:
    if not check_variable_bridge(family) or type(n) is not int or n < 1:
        raise ValueError('require a checked variable bridge and positive integer input')
    nu = Fraction(9, 8)
    mu, epsilon = nu ** (family.b + 2), Fraction(1, 1 << (family.b + 3))
    beta = Fraction(1, 2) * Fraction(27, 32) ** family.h
    gamma = Fraction(3, 4) ** (2 * family.h)
    correction = (4 * mu + epsilon - 5) * nu ** family.u + 4
    return (beta * mu * nu ** (family.t + family.u) * (n + 5)
            + 1 - beta * correction - Fraction(3, 2) * gamma)


def replay_variable_bridge(family: VariableBridgeFamily, n: int | None = None) -> dict:
    if not check_variable_bridge(family):
        raise ValueError('invalid variable-bridge family')
    c = family.certificate
    n = c.least if n is None else n
    if not contains(c, n):
        raise ValueError('input violates the exact variable-bridge class guard')
    current = n
    for _ in range(family.t):
        current = _phase(current, 2)
    bridge_start = current
    entry = _phase(current, family.bridge_odd_run)
    if valuation_two(entry - 1) != 2:
        raise AssertionError('the first maximal tail must have one pair')
    first = _tail(entry, 1)
    if valuation_two(first) != family.b:
        raise AssertionError('the actual maximal connector length disagrees')
    after = current = first >> family.b
    mu = Fraction(9, 8) ** (family.b + 2)
    if (Fraction(after) != mu * (bridge_start + 1) - Fraction(1, 1 << (family.b + 3))
            or not first > after > n or after % 4 != 3):
        raise AssertionError('the expanding variable bridge formula or guard failed')
    for _ in range(family.u):
        current = _phase(current, 2)
    final_entry = _phase(current, family.h)
    midway = _tail(final_entry, family.h)
    endpoint = _tail(final_entry, 2 * family.h)
    if endpoint != _endpoint(c, n) or variable_bridge_endpoint(family, n) != endpoint:
        raise AssertionError('the independent variable-bridge endpoint formulas disagree')
    if not midway > n > 3 ** (2 * family.h) > 1 << family.b or n < 7:
        raise AssertionError('the necessary tail work or automatic connector cap failed')
    ell = 3 * (family.t + family.u) + family.bridge_odd_run + family.h + 2
    budget = _budget(n, ell, 1 + 2 * family.h, family.b, first, endpoint, c.steps)
    return {'original_target': n, 't': family.t, 'u': family.u, 'b': family.b,
            'h': family.h, 'bridge_odd_run': family.bridge_odd_run,
            'bridge_start': bridge_start, 'first_tail_entry': entry,
            'first_maximal_tail_pairs': 1, 'first_tail_endpoint': first,
            'connector_length': family.b, 'connector_endpoint': after,
            'connector_endpoint_above_original': True,
            'final_tail_entry': final_entry, 'final_tail_pairs': 2 * family.h,
            'maximal_final_tail_pairs': valuation_two(final_entry - 1) // 2,
            'after_h_final_pairs': midway, 'h_final_pairs_still_above_original': True,
            'automatic_connector_cap_from_n_gt_3_pow_2h': True,
            'endpoint': endpoint, 'minimum_frozen_tier': family.minimum_tier,
            'cycle11_raw_status_proved': 'recognized',
            'scope': 'new theorem for an existing Cycle-11 family', **budget}


def uniform_tail_density() -> Fraction:
    """Exact natural density of W_t=P2^t A T_(t+2), t>=3."""
    return Fraction(1, 31 * (1 << 23))


def uniform_variable_bridge_density(minimum_preliminary_count: int = 2) -> Fraction:
    """Density of the variable-b uniform family, not an additional C12 gain.

The default t+u>=2 portion has exact frozen tier at least four. Every
member, including b>1, was already admitted by Cycle 11.
"""
    if type(minimum_preliminary_count) is not int or minimum_preliminary_count < 0:
        raise ValueError('minimum preliminary count must be a nonnegative integer')
    m, r = minimum_preliminary_count, Fraction(1, 256)
    weighted_tail = r ** m * ((m + 1) - m * r) / (1 - r) ** 2
    return weighted_tail / (31 * (1 << 12) * 255)
