"""Sharper guarded phase-list families, using an exact finite bank audit.

The h>=3 threshold is sharp for the exact minimum-tier theorem.  The
certificate construction retains the original target and actual phases;
the unchanged hierarchy is used only to interpret the proved tier claim.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Mapping, Sequence

from collatz_ordinal.adaptive_families.families import phase_cost
from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.recursive_families.families import replay_tail
from collatz_ordinal.switching_families.families import (
    maximal_odd_even_phase, seed_suffix_transfers,
)
from collatz_ordinal.transport.transport import (
    TransportCertificate, check_transport, contains, make_transport,
)


@dataclass(frozen=True)
class SharpenedFamily:
    phase_lengths: tuple[int, ...]
    h: int
    transport: TransportCertificate

    @property
    def successful_level(self) -> int:
        return len(self.phase_lengths) + 1

    @property
    def total_odd_prefix(self) -> int:
        return sum(self.phase_lengths)

    @property
    def prefix_steps(self) -> int:
        return self.total_odd_prefix + len(self.phase_lengths)

    @property
    def budget(self) -> Fraction:
        total = self.total_odd_prefix
        return Fraction(3 ** (total + 3 * self.h),
                        1 << (total + len(self.phase_lengths) + 5 * self.h))

    def as_dict(self) -> dict:
        return {
            "family": "sharpened_phase_list_ladder",
            "parameters": {"phase_lengths": list(self.phase_lengths),
                           "h": self.h, "successful_level": self.successful_level},
            "transport": self.transport.as_dict(),
        }


@dataclass(frozen=True)
class FamilyCheck:
    accepted: bool
    reason: str
    successful_level: int | None = None


@lru_cache(maxsize=1)
def _bank_words() -> tuple[str, ...]:
    words = tuple(item.transport.certificate.word for item in seed_suffix_transfers())
    odd = tuple(word for word in words if word.startswith("1"))
    if len(words) != 58 or len(odd) != 36:
        raise AssertionError("the frozen suffix-bank size changed")
    if any(not word.endswith("00") for word in odd):
        raise AssertionError("an odd bank word no longer ends00")
    if any("10101010" in word for word in words):
        raise AssertionError("the frozen bank now contains four alternating pairs")
    return words


def bank_exclusion_audit() -> dict:
    """Replay the complete finite premise of the two-way prefix exclusion."""
    words = _bank_words()
    odd = tuple(word for word in words if word.startswith("1"))
    longest = 0
    for word in odd:
        length = 0
        for index, bit in enumerate(word):
            if bit != str(1 - index % 2):
                break
            length += 1
        longest = max(longest, length)
    return {"bank_size": len(words), "odd_bank_size": len(odd),
            "every_odd_word_ends_00": True,
            "no_bank_word_contains_10101010": True,
            "longest_initial_alternating_prefix": longest,
            "words": list(words)}


def _phase_tuple(phase_lengths: Sequence[int]) -> tuple[int, ...]:
    if not isinstance(phase_lengths, (tuple, list)):
        raise ValueError("phase lengths must be a finite tuple or list")
    phases = tuple(phase_lengths)
    if any(type(a) is not int or a < 2 for a in phases):
        raise ValueError("preliminary odd runs must be integers at least two")
    return phases


def phase_ladder_family(phase_lengths: Sequence[int], h: int) -> SharpenedFamily:
    """Construct the exact cylinder with minimum frozen-hierarchy tier t+1."""
    phases = _phase_tuple(phase_lengths)
    if type(h) is not int or h < 3:
        raise ValueError("the sharp terminal-run threshold is h>=3")
    total = sum(phases)
    if 3 ** (total + 3 * h) >= 1 << (total + len(phases) + 5 * h):
        raise ValueError("the exact amplitude budget fails")
    _bank_words()
    return _construct(phases, h)


@lru_cache(maxsize=1024)
def _construct(phases: tuple[int, ...], h: int) -> SharpenedFamily:
    words = tuple("1" * a + "0" for a in phases) + ("1" * h + "0",) + ("10",) * (2 * h)
    word = "".join(words)
    transport = make_transport(len(word), affine_word(word).residue, words)
    if not check_transport(transport).accepted:
        raise AssertionError("proved sharpened original-target descent failed")
    return SharpenedFamily(phases, h, transport)


def repeated_phase_family(a: int, repetitions: int, h: int) -> SharpenedFamily:
    if type(a) is not int or a < 2 or type(repetitions) is not int or repetitions < 0:
        raise ValueError("require a>=2 and a nonnegative repetition count")
    return phase_ladder_family((a,) * repetitions, h)


def recommended_tail(phase_lengths: Sequence[int]) -> int:
    phases = _phase_tuple(phase_lengths)
    return max(3, sum(phase_cost(a) for a in phases))


def check_sharpened_family(data: SharpenedFamily | Mapping[str, object]) -> FamilyCheck:
    if isinstance(data, SharpenedFamily):
        item = data.as_dict()
    elif isinstance(data, Mapping):
        item = dict(data)
    else:
        return FamilyCheck(False, "expected a sharpened-family mapping")
    if set(item) != {"family", "parameters", "transport"} or item["family"] != "sharpened_phase_list_ladder":
        return FamilyCheck(False, "unknown or malformed sharpened family")
    parameters = item["parameters"]
    if not isinstance(parameters, Mapping) or set(parameters) != {"phase_lengths", "h", "successful_level"}:
        return FamilyCheck(False, "incorrect parameter fields")
    try:
        phases = _phase_tuple(parameters["phase_lengths"])
    except ValueError as error:
        return FamilyCheck(False, str(error))
    h, level = parameters["h"], parameters["successful_level"]
    if type(h) is not int or h < 3 or type(level) is not int or level != len(phases) + 1:
        return FamilyCheck(False, "invalid terminal threshold or claimed hierarchy level")
    total = sum(phases)
    if 3 ** (total + 3 * h) >= 1 << (total + len(phases) + 5 * h):
        return FamilyCheck(False, "exact amplitude budget fails")
    if not isinstance(item["transport"], Mapping):
        return FamilyCheck(False, "transport must be a JSON-compatible mapping")
    checked = check_transport(item["transport"])
    if not checked.accepted:
        return FamilyCheck(False, "affine transport failed: " + checked.reason)
    certificate = item["transport"]["certificate"]
    word = "".join("1" * a + "0" for a in phases) + "1" * h + "0" + "10" * (2 * h)
    if certificate["word"] != word or certificate["depth"] != len(word):
        return FamilyCheck(False, "word or precision differs from the actual-phase grammar")
    if certificate["lower_bound"] != 2:
        return FamilyCheck(False, "the original lower-bound guard was changed")
    try:
        _bank_words()
    except AssertionError as error:
        return FamilyCheck(False, str(error))
    return FamilyCheck(True, "sharp grammar, bank premise, original target, and exact tier verified", level)


def replay_family(family: SharpenedFamily, n: int | None = None) -> dict:
    checked = check_sharpened_family(family)
    if not checked.accepted:
        raise ValueError(checked.reason)
    certificate = family.transport.certificate
    if n is None:
        n = certificate.least
    if not contains(certificate, n):
        raise ValueError("input violates the original cylinder guard")
    current = n
    phases = []
    for a in family.phase_lengths + (family.h,):
        phase = maximal_odd_even_phase(current)
        if (phase.odd_run, phase.even_run) != (a, 1) or phase.endpoint <= current:
            raise AssertionError("actual expanding-phase guard failed")
        phases.append(phase.as_dict())
        current = phase.endpoint
    tail = replay_tail(current, 2 * family.h, False)
    endpoint = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
    if tail.endpoint != endpoint or not 1 <= endpoint < n:
        raise AssertionError("sharpened tail did not close the original target")
    if len(family.phase_lengths) >= 2 * family.h or not n + 5 > 2 * 9 ** family.h:
        raise AssertionError("proved input-size parser bound failed")
    return {"original_target": n, "phases": phases, "tail": tail.as_dict(),
            "endpoint": endpoint, "original_target_closed": True,
            "successful_level": family.successful_level,
            "input_prefix_bit_bound": 2 * (n + 5).bit_length()}


def admitted_phase_lists(h: int):
    """Enumerate all finite phase lists at a FIXED h, for exact finite audits.

    This is not a point or orbit search.  The theorem proves t<2h and
    sum(a_i+1)<6h, so the explicit parameter bounds are exhaustive.
    """
    if type(h) is not int or h < 3:
        raise ValueError("h must be an integer at least three")
    stack = [()]
    while stack:
        phases = stack.pop()
        yield phases
        total = sum(phases)
        if len(phases) + 1 >= 2 * h:
            continue
        for a in range(2, 6 * h):
            if total + a + len(phases) + 1 >= 6 * h:
                break
            if 3 ** (total + a + 3 * h) >= 1 << (total + a + len(phases) + 1 + 5 * h):
                break
            stack.append(phases + (a,))


def least_representative_above_tier(tier: int = 3) -> dict:
    """An exhaustive finite parameter proof of the least newly covered input.

    The search terminates independently: an explicit all-2 family with
    h>=tier is an initial witness, and n+5>2*9^h excludes all sufficiently
    large h from improving it.  No Collatz trajectory supplies this bound.
    """
    if type(tier) is not int or tier < 0:
        raise ValueError("tier must be a nonnegative integer")
    seed = phase_ladder_family((2,) * tier, max(3, tier))
    best = seed
    candidate_count = 0
    h = 3
    inspected = []
    while 2 * 9 ** h < best.transport.certificate.least + 5:
        inspected.append(h)
        for phases in admitted_phase_lists(h):
            if len(phases) < tier:
                continue
            candidate_count += 1
            family = phase_ladder_family(phases, h)
            if family.transport.certificate.least < best.transport.certificate.least:
                best = family
        h += 1
    return {"tier": tier, "least_input": best.transport.certificate.least,
            "phase_lengths": list(best.phase_lengths), "h": best.h,
            "minimum_successful_level": best.successful_level,
            "inspected_h": inspected, "candidate_families_checked": candidate_count,
            "first_excluded_h": h, "excluded_input_lower_bound_plus_five": 2 * 9 ** h,
            "certificate": best.transport.certificate.as_dict()}


def reset_obstruction(j: int) -> dict:
    """The same exact reset obstruction holds after sharpening to h>=3."""
    if type(j) is not int or j < 1:
        raise ValueError("j must be a positive integer")
    n = ((1 << (6 * j + 2)) - 13) // 9
    first = maximal_odd_even_phase(n)
    second = maximal_odd_even_phase(first.endpoint)
    h, y = 6 * j - 1, second.endpoint
    m = 3 * j - 1
    valuation = (m & -m).bit_length() - 1
    actual = ((y - 1) & -(y - 1)).bit_length() - 1
    if ((first.odd_run, first.even_run, first.endpoint) != (2, 1, (1 << h) - 1)
            or (second.odd_run, second.even_run, y) != (h, 1, (3 ** h - 1) // 2)
            or actual != 2 + valuation or actual >= 4 * h or y % 4 != 1):
        raise AssertionError("reset obstruction identity failed")
    return {"j": j, "start": n, "phase_lengths_before_one_run": [2, h],
            "candidate_terminal_entry": y, "actual_tail_valuation": actual,
            "required_tail_valuation": 4 * h, "next_odd_run": 1,
            "family_status": "coverage_gap",
            "reason": "initial run2 fails h>=3; the next run fails the tail guard"}
