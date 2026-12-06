"""Independent flat certificates and bounded parameter minimization.

The root terminal_ladders module builds compressed programs.  This module
recomputes the full parity-word affine map and its exact original-target
cutoff, and enumerates finite parameter sets without searching input orbits.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, check_certificate, make_certificate,
)
from collatz_ordinal.recursive_families.families import replay_tail
from collatz_ordinal.switching_families.families import maximal_odd_even_phase
from collatz_ordinal.transport.transport import contains


@dataclass(frozen=True)
class FlatFamily:
    phase_lengths: tuple[int, ...]
    h: int
    q: int
    certificate: Certificate

    @property
    def successful_level(self) -> int:
        return len(self.phase_lengths) + 1

    @property
    def phase_bits(self) -> int:
        return sum(self.phase_lengths) + len(self.phase_lengths) + self.h + 1

    def as_dict(self) -> dict:
        return {"phase_lengths": list(self.phase_lengths), "h": self.h, "q": self.q,
                "successful_level": self.successful_level,
                "certificate": self.certificate.as_dict()}


def _phases(values: Sequence[int]) -> tuple[int, ...]:
    if not isinstance(values, (list, tuple)):
        raise ValueError("supply a finite list or tuple of phase lengths")
    phases = tuple(values)
    if any(type(a) is not int or a < 2 for a in phases):
        raise ValueError("every preliminary phase must have at least two odd steps")
    return phases


def flat_family(phase_lengths: Sequence[int], h: int, q: int) -> FlatFamily:
    """Independently derive the exact cutoff class from its flat parity word."""
    phases = _phases(phase_lengths)
    if type(h) is not int or h < 3 or type(q) is not int or q < 4:
        raise ValueError("require integers h>=3 and q>=4")
    word = "".join("1" * a + "0" for a in phases) + "1" * h + "0" + "10" * q
    value = affine_word(word)
    delta = (1 << value.steps) - 3 ** value.odd_steps
    if delta <= 0:
        raise ValueError("the exact affine slope does not contract")
    cutoff = max(2, value.offset // delta + 1)
    certificate = make_certificate(len(word), value.residue, word, lower_bound=cutoff)
    if not check_certificate(certificate).accepted:
        raise AssertionError("exact strict cutoff did not certify descent")
    return FlatFamily(phases, h, q, certificate)


def replay_family(family: FlatFamily, n: int | None = None) -> dict:
    """Check actual maximal phases and every retained-target source guard."""
    if not isinstance(family, FlatFamily) or family != flat_family(family.phase_lengths, family.h, family.q):
        raise ValueError("malformed or changed flat family")
    certificate = family.certificate
    if n is None:
        n = certificate.least
    if not contains(certificate, n):
        raise ValueError("input violates the exact cutoff or residue")
    current = n
    phases = []
    for a in family.phase_lengths + (family.h,):
        phase = maximal_odd_even_phase(current)
        if (phase.odd_run, phase.even_run) != (a, 1) or phase.endpoint <= current:
            raise AssertionError("actual expanding-phase guard failed")
        phases.append(phase.as_dict())
        current = phase.endpoint
    tail = replay_tail(current, family.q, False)
    expected = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
    if tail.endpoint != expected or not 1 <= expected < n:
        raise AssertionError("the supplied terminal tail lost its original target")
    valuation = ((current - 1) & -(current - 1)).bit_length() - 1
    qmax = valuation // 2
    maximum = replay_tail(current, qmax, False)
    bits = n.bit_length()
    if not (n > 3 ** family.q and 2 * family.phase_bits < 15 * family.q
            and 19 * family.q < 12 * bits and certificate.steps < 6 * bits
            and family.phase_bits < 5 * bits):
        raise AssertionError("independent finite parsing bounds failed")
    return {"original_target": n, "phases": phases, "tail": tail.as_dict(),
            "endpoint": expected, "maximal_tail_pairs": qmax,
            "maximal_tail_endpoint": maximum.endpoint,
            "phase_bit_length": family.phase_bits, "full_word_length": certificate.steps,
            "input_bit_length": bits, "parser_phase_budget": 5 * bits,
            "original_target_closed": True}


def parameter_lists(q: int, minimum_prefix_count: int = 0):
    """All contracting (phase_list,h) pairs at a fixed finite q.

    Let L include every one-even phase.  The independent theorem gives
    2L<15q.  A contracting prefix's children increase its multiplier, so
    exact slope failure safely prunes all larger runs and descendants.
    """
    if type(q) is not int or q < 4 or type(minimum_prefix_count) is not int or minimum_prefix_count < 0:
        raise ValueError("require q>=4 and a nonnegative minimum prefix count")
    maximum_phase_bits = (15 * q - 1) // 2
    for h in range(3, maximum_phase_bits):
        if 3 ** (h + q) >= 1 << (h + 1 + 2 * q):
            break
        stack = [((), 0)]
        while stack:
            phases, total = stack.pop()
            if len(phases) >= minimum_prefix_count:
                yield phases, h
            phase_bits = total + len(phases) + h + 1
            for a in range(2, maximum_phase_bits - phase_bits):
                if 3 ** (total + a + h + q) >= 1 << (total + a + len(phases) + h + 2 + 2 * q):
                    break
                stack.append((phases + (a,), total + a))


def least_member_outside_tier(tier: int = 3) -> dict:
    """An exhaustive parameter proof, with no positive-input/orbit scan.

    An initial all-2 witness exists with q<=2*sum(all phase lengths),
    because (3/2)*(3/4)^2=27/32<1.  Any improvement n satisfies3^q<n,
    which independently bounds all remaining q once a witness is known.
    """
    if type(tier) is not int or tier < 0:
        raise ValueError("tier must be a nonnegative integer")
    seed_phases, seed_h = (2,) * tier, 3
    seed = None
    for q in range(4, 2 * (2 * tier + seed_h) + 1):
        try:
            seed = flat_family(seed_phases, seed_h, q)
        except ValueError:
            continue
        break
    if seed is None:
        raise AssertionError("proved finite initial witness bound failed")
    best = seed
    counts = []
    q = 4
    while 3 ** q < best.certificate.least:
        count, h_values = 0, set()
        for phases, h in parameter_lists(q, tier):
            count += 1
            h_values.add(h)
            family = flat_family(phases, h, q)
            if family.certificate.least < best.certificate.least:
                best = family
        counts.append({"q": q, "candidate_families": count, "h_values": sorted(h_values)})
        q += 1
    return {"tier": tier, "least_input": best.certificate.least,
            "phase_lengths": list(best.phase_lengths), "h": best.h, "q": best.q,
            "minimum_successful_level": best.successful_level,
            "q_audits": counts, "candidate_families_checked": sum(row["candidate_families"] for row in counts),
            "first_excluded_q": q, "excluded_q_input_lower_bound": 3 ** q,
            "certificate": best.certificate.as_dict()}


def reset_obstruction(j: int) -> dict:
    """Even the maximal actual terminal tail stays ABOVE the original n_j."""
    if type(j) is not int or j < 1:
        raise ValueError("j must be positive")
    n = ((1 << (6 * j + 2)) - 13) // 9
    first = maximal_odd_even_phase(n)
    second = maximal_odd_even_phase(first.endpoint)
    h = 6 * j - 1
    u = (3 ** h - 1) // 2
    m = 3 * j - 1
    valuation = (m & -m).bit_length() - 1
    q = (2 + valuation) // 2
    actual_q = (((u - 1) & -(u - 1)).bit_length() - 1) // 2
    if ((first.odd_run, first.even_run, first.endpoint) != (2, 1, (1 << h) - 1)
            or (second.odd_run, second.even_run, second.endpoint) != (h, 1, u)
            or q != actual_q or q > 2 * j or u - 1 <= 3 ** (6 * j - 2)):
        raise AssertionError("reset identity or uniform tail bound failed")
    replay = replay_tail(u, q, False)
    if replay.endpoint <= n:
        raise AssertionError("the proved reset target obstruction failed")
    return {"j": j, "original_start": n, "phase_lengths_before_tail": [2, h],
            "tail_entry": u, "maximal_tail_pairs": q,
            "maximal_tail_endpoint": replay.endpoint,
            "margin_above_original": replay.endpoint - n,
            "family_status": "coverage_gap",
            "reason": "even the maximal actual terminal ladder remains above the original start"}
