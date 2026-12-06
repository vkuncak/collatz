"""Flat, exact arithmetic for one or two guarded expanding-phase bursts.

This is independent of the compressed two_burst program constructor and
parser.  Every certificate keeps the ORIGINAL input as its target.  The
uniform subfamily below additionally forces the first maximal tail to
fail, so the second burst is necessary for this proof.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, check_certificate, make_certificate,
)
from collatz_ordinal.recursive_families.families import replay_tail
from collatz_ordinal.sharpened_families.families import bank_exclusion_audit
from collatz_ordinal.switching_families.families import maximal_odd_even_phase
from collatz_ordinal.transport.transport import SEED_TAIL, contains, valuation_two


@dataclass(frozen=True)
class BurstSpec:
    phase_lengths: tuple[int, ...]
    tail_pairs: int

    def __post_init__(self):
        if (type(self.phase_lengths) is not tuple or not self.phase_lengths
                or any(type(a) is not int or a < 2 for a in self.phase_lengths)):
            raise ValueError("a burst requires a nonempty tuple of integer runs>=2")
        if type(self.tail_pairs) is not int or self.tail_pairs < 1:
            raise ValueError("a burst requires a positive integer tail length")

    @property
    def word(self) -> str:
        return "".join("1" * a + "0" for a in self.phase_lengths) + "10" * self.tail_pairs

    @property
    def phase_bits(self) -> int:
        return sum(self.phase_lengths) + len(self.phase_lengths)

    def as_dict(self) -> dict:
        return {"phase_lengths": list(self.phase_lengths), "tail_pairs": self.tail_pairs}


@dataclass(frozen=True)
class FlatFamily:
    bursts: tuple[BurstSpec, ...]
    certificate: Certificate

    @property
    def phase_bits(self) -> int:
        return sum(burst.phase_bits for burst in self.bursts)

    @property
    def tail_pairs(self) -> int:
        return sum(burst.tail_pairs for burst in self.bursts)

    def as_dict(self) -> dict:
        return {"bursts": [burst.as_dict() for burst in self.bursts],
                "certificate": self.certificate.as_dict()}


@dataclass(frozen=True)
class UniformFamily:
    repetitions: int
    h: int
    flat: FlatFamily

    @property
    def certificate(self) -> Certificate:
        return self.flat.certificate

    @property
    def minimum_tier(self) -> int:
        return self.repetitions + 1

    def as_dict(self) -> dict:
        return {"family": "failed_first_tail_then_second_burst",
                "t": self.repetitions, "h": self.h,
                "minimum_frozen_tier": self.minimum_tier,
                "flat": self.flat.as_dict()}


@dataclass(frozen=True)
class DelayedTerminalFamily:
    phase_lengths: tuple[int, ...]
    h: int
    q: int
    flat: FlatFamily

    @property
    def certificate(self) -> Certificate:
        return self.flat.certificate

    @property
    def minimum_tier(self) -> int:
        return len(self.phase_lengths) + 2

    def as_dict(self) -> dict:
        return {"family": "P3_T1_then_terminal_group",
                "phase_lengths": list(self.phase_lengths), "h": self.h, "q": self.q,
                "minimum_frozen_tier": self.minimum_tier, "flat": self.flat.as_dict()}


def flat_family(bursts: tuple[BurstSpec, ...]) -> FlatFamily:
    """Derive the exact strict original-target cutoff from a flat word."""
    if (type(bursts) is not tuple or not 1 <= len(bursts) <= 2
            or any(not isinstance(burst, BurstSpec) for burst in bursts)):
        raise ValueError("require a tuple containing one or two valid bursts")
    word = "".join(burst.word for burst in bursts)
    affine = affine_word(word)
    delta = (1 << affine.steps) - 3 ** affine.odd_steps
    if delta <= 0:
        raise ValueError("the whole original-target slope does not contract")
    cutoff = max(2, affine.offset // delta + 1)
    certificate = make_certificate(len(word), affine.residue, word, cutoff)
    if not check_certificate(certificate).accepted:
        raise AssertionError("the exact strict cutoff failed certificate checking")
    return FlatFamily(bursts, certificate)


def check_family(family: FlatFamily) -> bool:
    if not isinstance(family, FlatFamily):
        return False
    try:
        expected = flat_family(family.bursts)
    except (ValueError, TypeError, AttributeError):
        return False
    return family == expected and check_certificate(family.certificate).accepted


def replay_family(family: FlatFamily, n: int | None = None) -> dict:
    """Check actual phase/tail guards and the input-derived length bound.

    An internal tail endpoint can lie above its burst entry's ORIGINAL
    input.  It is never silently substituted as the final descent target.
    """
    if not check_family(family):
        raise ValueError("malformed or changed flat family")
    certificate = family.certificate
    n = certificate.least if n is None else n
    if not contains(certificate, n):
        raise ValueError("input violates the residue or exact original-target cutoff")
    current = n
    records = []
    for index, burst in enumerate(family.bursts):
        start = current
        phases = []
        for a in burst.phase_lengths:
            phase = maximal_odd_even_phase(current)
            if (phase.odd_run, phase.even_run) != (a, 1) or phase.endpoint <= current:
                raise AssertionError("the maximal expanding-phase guard failed")
            phases.append(phase.as_dict())
            current = phase.endpoint
        entry = current
        maximum = valuation_two(entry - 1) // 2
        tail = replay_tail(entry, burst.tail_pairs, False)
        current = tail.endpoint
        if index + 1 < len(family.bursts):
            if maximum != burst.tail_pairs or current % 4 != 3:
                raise AssertionError("the first tail is not maximal with an odd continuation")
        if not entry ** 3 < current ** 4:
            raise AssertionError("the tail growth inequality failed")
        records.append({"start": start, "phase_lengths": list(burst.phase_lengths),
                        "phases": phases, "tail_entry": entry,
                        "tail_pairs": burst.tail_pairs, "maximal_tail_pairs": maximum,
                        "endpoint": current, "below_original_target": current < n,
                        "tail_source_guards_checked": len(tail.sources)})
    expected = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
    if current != expected or not 1 <= current < n:
        raise AssertionError("the whole original target was not closed")
    ell, pairs, bits = family.phase_bits, family.tail_pairs, n.bit_length()
    if not 2 * ell < 15 * pairs:
        raise AssertionError("global phase-amplitude bound failed")
    factor = 6 if len(family.bursts) == 1 else 14
    if not certificate.steps < factor * bits:
        raise AssertionError("the proved original-input length bound failed")
    if len(records) == 1:
        if not (3 ** pairs < n and 19 * pairs < 12 * bits):
            raise AssertionError("one-burst tail-count bound failed")
    else:
        x1, x2 = (row["endpoint"] for row in records)
        if not (3 ** (3 * pairs) < x1 ** 3 * x2 ** 3 < n ** 7
                and 19 * pairs < 28 * bits):
            raise AssertionError("two-burst tail-count bound failed")
    return {"original_target": n, "bursts": records, "endpoint": current,
            "phase_bits": ell, "tail_pairs": pairs, "full_word_length": certificate.steps,
            "input_bit_length": bits, "proved_length_bound": factor * bits,
            "genuine_two_burst_trace": len(records) == 2 and records[0]["endpoint"] >= n}


def uniform_family(t: int, h: int) -> UniformFamily:
    """V_(t,h)=(110)^t 1^h0 10 110 (10)^(2h), h>=max(3,t)."""
    if type(t) is not int or t < 0 or type(h) is not int or h < max(3, t):
        raise ValueError("require integers t>=0 and h>=max(3,t)")
    family = flat_family((BurstSpec((2,) * t + (h,), 1), BurstSpec((2,), 2 * h)))
    if (family.certificate.steps, family.certificate.odd_steps) != (3 * t + 5 * h + 6, 2 * t + 3 * h + 3):
        raise AssertionError("uniform family counts failed")
    return UniformFamily(t, h, family)


def check_uniform_family(family: UniformFamily) -> bool:
    if not isinstance(family, UniformFamily):
        return False
    try:
        expected = uniform_family(family.repetitions, family.h)
    except (TypeError, ValueError):
        return False
    return family == expected and check_family(family.flat)


def uniform_endpoint(family: UniformFamily, n: int) -> Fraction:
    """Independent closed affine endpoint, without expanding the word."""
    if not check_uniform_family(family) or type(n) is not int or n < 1:
        raise ValueError("require a checked uniform family and a positive input")
    h, t = family.h, family.repetitions
    gamma = Fraction(3, 4) ** (2 * h)
    alpha = Fraction(27, 64) * Fraction(27, 32) ** h
    return alpha * Fraction(9, 8) ** t * (n + 5) + 1 - 4 * alpha - Fraction(33, 64) * gamma


def replay_uniform_family(family: UniformFamily, n: int | None = None) -> dict:
    if not check_uniform_family(family):
        raise ValueError("invalid uniform family")
    result = replay_family(family.flat, n)
    n = result["original_target"]
    first, second = result["bursts"]
    if (first["maximal_tail_pairs"] != 1 or first["endpoint"] <= n
            or second["tail_pairs"] != 2 * family.h):
        raise AssertionError("the first-failed-tail theorem failed")
    if uniform_endpoint(family, n) != result["endpoint"]:
        raise AssertionError("closed uniform endpoint disagrees with the flat checker")
    midway = replay_tail(second["tail_entry"], family.h, False).endpoint
    if family.h >= 8 and midway <= n:
        raise AssertionError("the unbounded necessary final-tail work theorem failed")
    result.update({"t": family.repetitions, "h": family.h,
                   "minimum_frozen_tier": family.minimum_tier,
                   "after_h_final_pairs": midway,
                   "after_h_final_pairs_above_target": midway > n,
                   "raw_cycle7_status": "coverage_gap"})
    return result


def uniform_bank_and_pump_audit() -> dict:
    """Finite premise of the frozen-S0 exclusion and its h=5 edge case."""
    audit = bank_exclusion_audit()
    h5 = "1" * 5 + "0" + "10" + "110" + "10" * 10
    first_mismatch = next(index + 1 for index, pair in enumerate(zip(h5, SEED_TAIL)) if pair[0] != pair[1])
    if first_mismatch != 13:
        raise AssertionError("the h=5 pumped-seed mismatch changed")
    return {"bank_size": audit["bank_size"], "odd_bank_size": audit["odd_bank_size"],
            "every_odd_bank_word_ends_00": audit["every_odd_word_ends_00"],
            "no_bank_word_contains_four_10_pairs": audit["no_bank_word_contains_10101010"],
            "h5_pumped_seed_first_mismatch_position": first_mismatch,
            "h5_family_prefix": h5[:first_mismatch], "h5_seed_prefix": SEED_TAIL[:first_mismatch]}


def strict_gain_subfamily_density() -> Fraction:
    """Exact density of V_(t,h) for t>=3,h>=t, not of the whole selector."""
    return Fraction(1, 31 * 255 * (1 << 17))


def delayed_terminal_family(phases: tuple[int, ...], h: int, q: int) -> DelayedTerminalFamily:
    """P3 T1 followed by a complete Cycle-7 terminal group.

    The full exact endpoint cutoff is retained; no claim is made for a
    slope which fails to contract.  The first burst expands on every
    positive input.  The exact minimum frozen tier is len(phases)+2.
    """
    if (type(phases) is not tuple or any(type(a) is not int or a < 2 for a in phases)
            or type(h) is not int or h < 3 or type(q) is not int or q < 4):
        raise ValueError("require phase lengths>=2, h>=3, and q>=4")
    family = flat_family((BurstSpec((3,), 1), BurstSpec(phases + (h,), q)))
    return DelayedTerminalFamily(phases, h, q, family)


def guaranteed_public_gain_density() -> Fraction:
    """A disjoint proven subunion, not the density of the entire C9 gain."""
    fixed = delayed_terminal_family((2, 2), 3, 4)
    if fixed.certificate.steps != 24 or fixed.certificate.residue != 9709639:
        raise AssertionError("the fixed strict-gain cylinder changed")
    return Fraction(1, 1 << fixed.certificate.depth) + strict_gain_subfamily_density()


def reset_first_tail(j: int) -> dict:
    """A fresh two-burst obstruction, uniform when v2(3j-1) is even.

    Odd valuations leave a possible second burst; this function makes no
    membership claim for that branch.  Each formula is exact integer
    arithmetic and the all-j target inequality is independently proved.
    """
    if type(j) is not int or j < 1:
        raise ValueError("j must be a positive integer")
    n = ((1 << (6 * j + 2)) - 13) // 9
    h = 6 * j - 1
    u = (3 ** h - 1) // 2
    valuation = valuation_two(3 * j - 1)
    pairs = (2 + valuation) // 2
    first = maximal_odd_even_phase(n)
    second = maximal_odd_even_phase(first.endpoint)
    if ((first.odd_run, first.even_run, first.endpoint) != (2, 1, (1 << h) - 1)
            or (second.odd_run, second.even_run, second.endpoint) != (h, 1, u)
            or valuation_two(u - 1) != 2 + valuation
            or pairs > 2 * j or u - 1 <= 3 ** (6 * j - 2)):
        raise AssertionError("the reset identities or uniform bounds failed")
    endpoint = replay_tail(u, pairs, False).endpoint
    if endpoint <= n or bool(endpoint % 2) != bool(valuation % 2):
        raise AssertionError("the reset original-target or endpoint-parity theorem failed")
    result = {"j": j, "original_start": n, "first_phase_lengths": [2, h],
            "valuation_3j_minus_1": valuation, "first_tail_pairs": pairs,
            "first_tail_entry": u, "first_tail_endpoint": endpoint,
            "margin_above_original": endpoint - n,
            "second_burst_can_start": bool(endpoint % 2),
            "raw_two_burst_status": "coverage_gap" if valuation % 2 == 0 else "not_decided_by_this_lemma",
            "reason": "first tail remains above original target; an even endpoint forbids the next burst"}
    if j % 2 == 0:
        trailing_even_run = valuation_two(j)
        odd_endpoint = endpoint >> trailing_even_run
        if (endpoint != (3 ** (6 * j) - 1) // 8
                or valuation_two(endpoint) != trailing_even_run
                or odd_endpoint <= n):
            raise AssertionError("the even-j connector identities or target obstruction failed")
        result.update({"following_even_run": trailing_even_run,
                       "after_following_even_run": odd_endpoint,
                       "after_even_run_still_above_original": True})
    return result
