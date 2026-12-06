"""Uniform phase-list ladders with an input-derived successful hierarchy tier.

All listed phases have at least two odd steps and exactly one even step.
An exact multiplier budget, followed by a guarded 1-mod-4 ladder, proves
descent below the original start.  No trajectory or tier search constructs
these certificates.  The separately implemented parser supplies parameters.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Mapping, Sequence

from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.recursive_families.families import replay_tail
from collatz_ordinal.switching_families.families import maximal_odd_even_phase
from collatz_ordinal.transport.transport import (
    TransportCertificate, check_transport, contains, make_transport,
)


@dataclass(frozen=True)
class AdaptiveFamily:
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
        """Twice the full composite slope; the theorem requires this <1."""
        total = self.total_odd_prefix
        return Fraction(3 ** (total + 3 * self.h),
                        1 << (total + len(self.phase_lengths) + 5 * self.h))

    def as_dict(self) -> dict:
        return {
            "family": "phase_list_ladder",
            "parameters": {"phase_lengths": list(self.phase_lengths),
                           "h": self.h, "successful_level": self.successful_level},
            "transport": self.transport.as_dict(),
        }


@dataclass(frozen=True)
class AdaptiveCheck:
    accepted: bool
    reason: str
    successful_level: int | None = None


def _phase_tuple(phase_lengths: Sequence[int]) -> tuple[int, ...]:
    if not isinstance(phase_lengths, (tuple, list)):
        raise ValueError("phase lengths must be a finite tuple or list")
    phases = tuple(phase_lengths)
    if any(type(a) is not int or a < 2 for a in phases):
        raise ValueError("each preliminary odd run must be an integer at least two")
    return phases


def phase_ladder_family(phase_lengths: Sequence[int], h: int) -> AdaptiveFamily:
    """Construct Π_i(1^a_i 0) 1^h 0 (10)^(2h), subject to the exact budget.

    For the frozen base and repeated-transfer hierarchy the entire cylinder
    has exact minimum successful tier len(phase_lengths)+1.  This does not
    impose a corresponding lower bound on other selectors or proof methods.
    """
    phases = _phase_tuple(phase_lengths)
    if type(h) is not int or h < 59:
        raise ValueError("the separating terminal odd run must have h>=59")
    total = sum(phases)
    if 3 ** (total + 3 * h) >= 1 << (total + len(phases) + 5 * h):
        raise ValueError("the exact amplitude budget fails")
    return _construct(phases, h)


@lru_cache(maxsize=512)
def _construct(phases: tuple[int, ...], h: int) -> AdaptiveFamily:
    words = tuple("1" * a + "0" for a in phases) + ("1" * h + "0",) + ("10",) * (2 * h)
    word = "".join(words)
    residue = affine_word(word).residue
    transport = make_transport(len(word), residue, words)
    if not check_transport(transport).accepted:
        raise AssertionError("proved adaptive original-target descent failed")
    return AdaptiveFamily(phases, h, transport)


def repeated_phase_family(a: int, repetitions: int, h: int) -> AdaptiveFamily:
    if type(a) is not int or a < 2 or type(repetitions) is not int or repetitions < 0:
        raise ValueError("require a>=2 and a nonnegative repetition count")
    return phase_ladder_family((a,) * repetitions, h)


@lru_cache(maxsize=512, typed=True)
def phase_cost(a: int) -> int:
    """Least symbolic tail cost c with λ_a(27/32)^c<1.

    The bounded search c<=3a is justified by
    (3/2)*(27/32)^3=59049/65536<1.  This searches arithmetic parameters,
    not a Collatz trajectory or successful hierarchy tiers.
    """
    if type(a) is not int or a < 2:
        raise ValueError("a must be an integer at least two")
    for cost in range(1, 3 * a + 1):
        if 3 ** (a + 3 * cost) < 1 << (a + 1 + 5 * cost):
            return cost
    raise AssertionError("proved phase-cost bound failed")


def recommended_tail(phase_lengths: Sequence[int]) -> int:
    phases = _phase_tuple(phase_lengths)
    return max(59, sum(phase_cost(a) for a in phases))


def repeated_three_density() -> Fraction:
    """Exact density of the explicit subfamily a=3,t>=1,h>=max(59,4t).

    This is a density of this subfamily alone, not a sum added to any
    existing selector domain.  RESULTS.md proves disjointness and the
    vanishing-tail justification for the natural-density calculation.
    """
    first = Fraction((1 << 56) - 1, 465 * (1 << 347))
    second = Fraction(1, 31 * (1 << 332) * ((1 << 24) - 1))
    return first + second


def check_adaptive_family(data: AdaptiveFamily | Mapping[str, object]) -> AdaptiveCheck:
    """Check parameters, the exact amplitude budget, and all affine guards."""
    if isinstance(data, AdaptiveFamily):
        item = data.as_dict()
    elif isinstance(data, Mapping):
        item = dict(data)
    else:
        return AdaptiveCheck(False, "expected an adaptive-family mapping")
    if set(item) != {"family", "parameters", "transport"} or item["family"] != "phase_list_ladder":
        return AdaptiveCheck(False, "unknown or malformed adaptive family")
    parameters = item["parameters"]
    if not isinstance(parameters, Mapping) or set(parameters) != {"phase_lengths", "h", "successful_level"}:
        return AdaptiveCheck(False, "incorrect parameter fields")
    try:
        phases = _phase_tuple(parameters["phase_lengths"])
    except ValueError as error:
        return AdaptiveCheck(False, str(error))
    h, level = parameters["h"], parameters["successful_level"]
    if type(h) is not int or h < 59 or type(level) is not int or level != len(phases) + 1:
        return AdaptiveCheck(False, "invalid terminal guard or claimed hierarchy level")
    total = sum(phases)
    if 3 ** (total + 3 * h) >= 1 << (total + len(phases) + 5 * h):
        return AdaptiveCheck(False, "exact amplitude budget fails")
    if not isinstance(item["transport"], Mapping):
        return AdaptiveCheck(False, "transport must be a JSON-compatible mapping")
    checked = check_transport(item["transport"])
    if not checked.accepted:
        return AdaptiveCheck(False, "affine transport failed: " + checked.reason)
    certificate = item["transport"]["certificate"]
    expected = "".join("1" * a + "0" for a in phases) + "1" * h + "0" + "10" * (2 * h)
    if certificate["word"] != expected or certificate["depth"] != len(expected):
        return AdaptiveCheck(False, "word or precision differs from the guarded phase grammar")
    if certificate["lower_bound"] != 2:
        return AdaptiveCheck(False, "the original family lower bound was changed")
    return AdaptiveCheck(True, "phase guards, amplitude budget, original target, and tier verified", level)


def replay_family(family: AdaptiveFamily, n: int | None = None) -> dict:
    """Independently check actual maximal phases and recursive source guards."""
    checked = check_adaptive_family(family)
    if not checked.accepted:
        raise ValueError(checked.reason)
    certificate = family.transport.certificate
    if n is None:
        n = certificate.least
    if not contains(certificate, n):
        raise ValueError("input violates the original class guard")
    current = n
    records = []
    for odd_run in family.phase_lengths + (family.h,):
        phase = maximal_odd_even_phase(current)
        if phase.odd_run != odd_run or phase.even_run != 1 or phase.endpoint <= current:
            raise AssertionError("actual expanding-phase guard failed")
        records.append(phase.as_dict())
        current = phase.endpoint
    tail = replay_tail(current, 2 * family.h, False)
    endpoint = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
    if tail.endpoint != endpoint or not 1 <= endpoint < n:
        raise AssertionError("adaptive tail did not close the original target")
    if len(family.phase_lengths) >= 2 * family.h or not n + 5 > 2 * 9 ** family.h:
        raise AssertionError("proved independent parser size bound failed")
    return {
        "original_target": n, "phase_lengths": list(family.phase_lengths),
        "terminal_run": family.h, "successful_level": family.successful_level,
        "phases": records, "tail": tail.as_dict(), "endpoint": endpoint,
        "original_target_closed": True,
        "initial_input_bit_length": n.bit_length(),
        "phase_count_bound": n.bit_length(),
    }


def reset_obstruction(j: int) -> dict:
    """Exact obstruction to this grammar for every reset-index input n_j.

    This is nonmembership in this proved family, not a divergent-orbit claim.
    Its next actual odd run has length one, ending the allowed prefix grammar.
    """
    if type(j) is not int or j < 1:
        raise ValueError("j must be a positive integer")
    n = ((1 << (6 * j + 2)) - 13) // 9
    first = maximal_odd_even_phase(n)
    second = maximal_odd_even_phase(first.endpoint)
    h = 6 * j - 1
    y = (3 ** h - 1) // 2
    value = 3 * j - 1
    valuation = (value & -value).bit_length() - 1
    actual_tail_valuation = ((y - 1) & -(y - 1)).bit_length() - 1
    if (first.odd_run, first.even_run, first.endpoint) != (2, 1, (1 << h) - 1):
        raise AssertionError("reset first-phase identity failed")
    if (second.odd_run, second.even_run, second.endpoint) != (h, 1, y):
        raise AssertionError("reset second-phase identity failed")
    if actual_tail_valuation != 2 + valuation or actual_tail_valuation >= 4 * h or y % 4 != 1:
        raise AssertionError("reset terminal-tail obstruction failed")
    return {
        "j": j, "start": n, "phase_lengths_before_one_run": [2, h],
        "candidate_terminal_entry": y, "actual_tail_valuation": actual_tail_valuation,
        "required_tail_valuation": 4 * h, "next_odd_run": 1,
        "family_status": "coverage_gap",
        "reason": "initial run2 fails h>=59; the next run fails the guarded ladder",
    }
