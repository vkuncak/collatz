"""Independent flat certificates for finite burst languages.

Generic flat certificates have no claimed tier.  The named subclass
requires each burst's last odd run>=3, nonfinal tails exactly one pair,
and final tail>=4.  Its exact minimum frozen tier is its total phase
count, and its exact minimum raw burst count is its number of bursts.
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
from collatz_ordinal.two_burst_arithmetic.arithmetic import BurstSpec


@dataclass(frozen=True)
class FlatFamily:
    bursts: tuple[BurstSpec, ...]
    certificate: Certificate

    @property
    def phase_count(self) -> int:
        return sum(len(burst.phase_lengths) for burst in self.bursts)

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
class GuardedPhaseFamily:
    phase_lists: tuple[tuple[int, ...], ...]
    final_pairs: int
    flat: FlatFamily

    @property
    def certificate(self) -> Certificate:
        return self.flat.certificate

    @property
    def minimum_bursts(self) -> int:
        return len(self.phase_lists)

    @property
    def minimum_tier(self) -> int:
        return sum(map(len, self.phase_lists))

    def as_dict(self) -> dict:
        return {"family": "expanding_burst_boundaries_then_terminal_tail",
                "phase_lists": [list(values) for values in self.phase_lists],
                "final_pairs": self.final_pairs, "minimum_bursts": self.minimum_bursts,
                "minimum_frozen_tier": self.minimum_tier, "flat": self.flat.as_dict()}


@dataclass(frozen=True)
class LadderFamily:
    t: int
    bursts: int
    h: int
    guarded: GuardedPhaseFamily

    @property
    def certificate(self) -> Certificate:
        return self.guarded.certificate

    @property
    def minimum_bursts(self) -> int:
        return self.bursts

    @property
    def minimum_tier(self) -> int:
        return self.t + self.bursts

    def as_dict(self) -> dict:
        return {"family": "uniform_burst_ladder", "t": self.t,
                "bursts": self.bursts, "h": self.h, "guarded": self.guarded.as_dict()}


def flat_family(bursts: tuple[BurstSpec, ...]) -> FlatFamily:
    if (type(bursts) is not tuple or not bursts
            or any(not isinstance(burst, BurstSpec) for burst in bursts)):
        raise ValueError("require a nonempty finite tuple of valid bursts")
    word = "".join(burst.word for burst in bursts)
    affine = affine_word(word)
    delta = (1 << affine.steps) - 3 ** affine.odd_steps
    if delta <= 0:
        raise ValueError("the complete original-target slope does not contract")
    cutoff = max(2, affine.offset // delta + 1)
    certificate = make_certificate(len(word), affine.residue, word, cutoff)
    if not check_certificate(certificate).accepted:
        raise AssertionError("the exact original-target cutoff failed")
    return FlatFamily(bursts, certificate)


def check_flat_family(family: FlatFamily) -> bool:
    if not isinstance(family, FlatFamily):
        return False
    try:
        return family == flat_family(family.bursts) and check_certificate(family.certificate).accepted
    except (TypeError, ValueError, AttributeError):
        return False


def phase_delimited_family(phase_lists: tuple[tuple[int, ...], ...], final_pairs: int) -> GuardedPhaseFamily:
    """Named exact-tier subclass; no sufficient amplitude restriction.

    Every phase>=2; each burst's final phase>=3; every nonfinal tail=T1;
    final tail>=4. Only the complete exact original-target cutoff is used.
    """
    if (type(phase_lists) is not tuple or not phase_lists
            or any(type(values) is not tuple or not values
                   or any(type(a) is not int or a < 2 for a in values)
                   or values[-1] < 3 for values in phase_lists)):
        raise ValueError("nonempty phase lists must have all runs>=2 and last run>=3")
    if type(final_pairs) is not int or final_pairs < 4:
        raise ValueError("the final alternating tail must have at least four pairs")
    bursts = tuple(BurstSpec(values, final_pairs if index + 1 == len(phase_lists) else 1)
                   for index, values in enumerate(phase_lists))
    return GuardedPhaseFamily(phase_lists, final_pairs, flat_family(bursts))


def check_guarded_family(family: GuardedPhaseFamily) -> bool:
    if not isinstance(family, GuardedPhaseFamily):
        return False
    try:
        return family == phase_delimited_family(family.phase_lists, family.final_pairs)
    except (TypeError, ValueError, AttributeError):
        return False


def delayed_terminal_family(delays: int, preliminary_phases: tuple[int, ...], h: int, q: int) -> GuardedPhaseFamily:
    """Q**delays then preliminary P_a phases, P_h, T_q; Q=P3 T1."""
    if type(delays) is not int or delays < 0:
        raise ValueError("delays must be a nonnegative integer")
    if (type(preliminary_phases) is not tuple
            or any(type(a) is not int or a < 2 for a in preliminary_phases)
            or type(h) is not int or h < 3):
        raise ValueError("preliminary phases>=2 and terminal h>=3 are required")
    return phase_delimited_family(((3,),) * delays + (preliminary_phases + (h,),), q)


def ladder_family(t: int, bursts: int, h: int) -> LadderFamily:
    """P2**t (P3 T1)**(R-1) P_h T_(2h), h>=max(3,t+2(R-1))."""
    if (type(t) is not int or t < 0 or type(bursts) is not int or bursts < 1
            or type(h) is not int or h < max(3, t + 2 * (bursts - 1))):
        raise ValueError("require t>=0,R>=1,h>=max(3,t+2(R-1))")
    if bursts == 1:
        lists = ((2,) * t + (h,),)
    else:
        lists = ((2,) * t + (3,),) + ((3,),) * (bursts - 2) + ((h,),)
    guarded = phase_delimited_family(lists, 2 * h)
    if (guarded.certificate.steps, guarded.certificate.odd_steps) != (
            3 * t + 6 * (bursts - 1) + 5 * h + 1,
            2 * t + 4 * (bursts - 1) + 3 * h):
        raise AssertionError("uniform ladder counts disagree")
    return LadderFamily(t, bursts, h, guarded)


def check_ladder(family: LadderFamily) -> bool:
    if not isinstance(family, LadderFamily):
        return False
    try:
        return family == ladder_family(family.t, family.bursts, family.h)
    except (TypeError, ValueError, AttributeError):
        return False


def length_budget(n: int, bursts: int) -> Fraction:
    if type(n) is not int or n <= 1 or type(bursts) is not int or bursts < 1:
        raise ValueError("require input>1 and a positive burst count")
    return 18 * (Fraction(4, 3) ** bursts - 1) * n.bit_length()


def replay_family(family: FlatFamily, n: int | None = None) -> dict:
    if not check_flat_family(family):
        raise ValueError("invalid flat family")
    certificate = family.certificate
    n = certificate.least if n is None else n
    if not contains(certificate, n):
        raise ValueError("input violates the full-word residue or original-target cutoff")
    current = n
    rows = []
    for index, burst in enumerate(family.bursts):
        start = current
        for a in burst.phase_lengths:
            phase = maximal_odd_even_phase(current)
            if (phase.odd_run, phase.even_run) != (a, 1) or phase.endpoint <= current:
                raise AssertionError("actual maximal expanding-phase guard failed")
            current = phase.endpoint
        entry = current
        maximum = valuation_two(entry - 1) // 2
        tail = replay_tail(entry, burst.tail_pairs, False)
        current = tail.endpoint
        if index + 1 < len(family.bursts) and (maximum != burst.tail_pairs or current % 4 != 3):
            raise AssertionError("a nonfinal tail is not maximal and odd")
        if not entry ** 3 < current ** 4:
            raise AssertionError("tail growth inequality failed")
        rows.append({"start": start, "phase_lengths": list(burst.phase_lengths),
                     "tail_entry": entry, "tail_pairs": burst.tail_pairs,
                     "maximal_tail_pairs": maximum, "endpoint": current,
                     "below_original_target": current < n})
    expected = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
    if current != expected or not 1 < current < n:
        raise AssertionError("full endpoint failed to close the original target")
    budget = length_budget(n, len(family.bursts))
    if not (2 * family.phase_bits < 15 * family.tail_pairs and certificate.steps < budget):
        raise AssertionError("the independently proved input-derived length bound failed")
    return {"original_target": n, "bursts": rows, "endpoint": current,
            "phase_bits": family.phase_bits, "tail_pairs": family.tail_pairs,
            "full_word_length": certificate.steps,
            "budget_numerator": budget.numerator, "budget_denominator": budget.denominator,
            "first_tail_below_original": next(i + 1 for i, row in enumerate(rows) if row["below_original_target"])}


def replay_guarded_family(family: GuardedPhaseFamily, n: int | None = None) -> dict:
    if not check_guarded_family(family):
        raise ValueError("invalid exact-tier subclass")
    result = replay_family(family.flat, n)
    for row in result["bursts"][:-1]:
        if row["maximal_tail_pairs"] != 1 or row["endpoint"] <= row["start"]:
            raise AssertionError("a nonfinal burst did not uniformly expand")
    if result["first_tail_below_original"] != family.minimum_bursts:
        raise AssertionError("the exact minimum burst count failed")
    if result["original_target"].bit_length() < family.minimum_bursts + 2:
        raise AssertionError("the named-subclass input-derived burst bound failed")
    if family.minimum_tier + family.minimum_bursts > 2 * result["original_target"].bit_length() - 3:
        raise AssertionError("the named-subclass input-derived dependency bound failed")
    result.update(minimum_bursts=family.minimum_bursts, minimum_frozen_tier=family.minimum_tier,
                  phase_and_burst_bound=2 * result["original_target"].bit_length() - 3,
                  input_derived_burst_cap=max(3, result["original_target"].bit_length()))
    return result


def ladder_endpoint(family: LadderFamily, n: int) -> Fraction:
    if not check_ladder(family) or type(n) is not int or n < 1:
        raise ValueError("require a checked ladder and a positive input")
    m = family.bursts - 1
    mu, nu = Fraction(81, 64), Fraction(9, 8)
    beta = Fraction(1, 2) * Fraction(27, 32) ** family.h
    gamma = Fraction(3, 4) ** (2 * family.h)
    return (beta * mu ** m * nu ** family.t * (n + 5) + 1
            - beta * (Fraction(12, 17) * mu ** m + Fraction(56, 17))
            - Fraction(3, 2) * gamma)


def replay_ladder(family: LadderFamily, n: int | None = None) -> dict:
    if not check_ladder(family):
        raise ValueError("invalid uniform ladder")
    result = replay_guarded_family(family.guarded, n)
    n = result["original_target"]
    if ladder_endpoint(family, n) != result["endpoint"]:
        raise AssertionError("independent closed endpoint differs from the flat word")
    if not n > 3 ** (2 * family.h):
        raise AssertionError("the terminal-tail lower bound failed")
    if family.bursts >= 2 and not n.bit_length() > family.bursts:
        raise AssertionError("the input-derived burst-cap theorem failed")
    entry = result["bursts"][-1]["tail_entry"]
    midway = replay_tail(entry, family.h, False).endpoint
    if family.h >= 6 and midway <= n:
        raise AssertionError("the unbounded final-tail work theorem failed")
    result.update(t=family.t, R=family.bursts, h=family.h,
                  after_h_final_pairs=midway,
                  after_h_final_pairs_above_original=midway > n,
                  input_derived_burst_cap=max(3, n.bit_length()))
    return result


def frozen_catalog_audit() -> dict:
    """Finite premises excluding the whole variable pumped-seed family.

    P2 repetition has no four alternating pairs. Any length-eight window
    crossing its junction with the fixed seed occurs in three copies of
    P2 followed by the seed. Appending zeros cannot create the pattern.
    """
    bank = bank_exclusion_audit()
    pattern = "10101010"
    if (pattern in "110" * 3 or pattern in "110" * 3 + SEED_TAIL + "00"
            or not SEED_TAIL.startswith("11111") or not SEED_TAIL.endswith("00")):
        raise AssertionError("the frozen pump's finite pattern premise changed")
    return {"bank_size": bank["bank_size"], "odd_bank_size": bank["odd_bank_size"],
            "odd_bank_words_end_00": bank["every_odd_word_ends_00"],
            "bank_avoids_four_pairs": bank["no_bank_word_contains_10101010"],
            "every_pumped_word_ends_00": True,
            "every_pumped_word_avoids_four_pairs": True,
            "checked_periodic_boundary": "110" * 3 + SEED_TAIL + "00"}


def ladder_strict_gain_density(bursts: int) -> Fraction:
    """Exact W-subfamily density new over public cap R-1, at a fixed R>=2."""
    if type(bursts) is not int or bursts < 2:
        raise ValueError("strict burst-count gain requires R>=2")
    threshold = max(0, 4 - bursts)
    exponent = 16 * bursts + 8 * threshold - 28
    return Fraction(1, 7905 * (1 << exponent))


def default_three_gain_density() -> Fraction:
    fixed = delayed_terminal_family(2, (2,), 3, 4)
    if (fixed.certificate.depth, fixed.certificate.residue) != (27, 46435143):
        raise AssertionError("the fixed three-burst gain class changed")
    # The W strict-gain classes for R=3 startP2; the fixed class startsP3.
    return Fraction(1, 1 << 27) + ladder_strict_gain_density(3)


def adaptive_gain_over_three_density() -> Fraction:
    """Exact density of the disjoint W union with R>=4, all missed by cap3."""
    return Fraction(1, 7905 * 65535 * (1 << 20))
