"""Exact affine certificates for first descent of the shortcut Collatz map.

This is an executable checker, not a proof of coverage of all positive inputs.
All arithmetic is integral.  The independent arguments are in RESULTS.md.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Mapping


@dataclass(frozen=True)
class AffineWord:
    steps: int
    odd_steps: int
    offset: int
    residue: int


@dataclass(frozen=True)
class Certificate:
    depth: int
    residue: int
    word: str
    steps: int
    odd_steps: int
    offset: int
    least: int
    lower_bound: int = 2

    def as_dict(self) -> dict:
        return asdict(self)


@dataclass(frozen=True)
class CheckResult:
    accepted: bool
    reason: str
    multiplier: int | None = None
    denominator: int | None = None
    margin: int | None = None


def shortcut(n: int) -> int:
    """The unrestricted shortcut C, on positive Python integers."""
    if type(n) is not int or n < 1:
        raise ValueError("the carrier is the positive integers")
    return (3 * n + 1) // 2 if n & 1 else n // 2


def affine_word(word: str) -> AffineWord:
    """Compute both affine constants and the unique compatible dyadic residue.

    The first character is the first chronological parity: 0 even, 1 odd.
    The residue calculation uses the two lifts at each depth, not a sampled
    starting integer or an assumed Collatz termination result.
    """
    if type(word) is not str or any(c not in "01" for c in word):
        raise ValueError("a parity word is a string over {0,1}")
    steps = odd_steps = offset = residue = 0
    multiplier = 1
    denominator = 1
    for character in word:
        numerator = multiplier * residue + offset
        if numerator % denominator:
            raise AssertionError("internal affine integrality invariant failed")
        if (numerator // denominator) % 2 != int(character):
            residue += denominator
        if character == "1":
            offset = 3 * offset + denominator
            odd_steps += 1
            multiplier *= 3
        steps += 1
        denominator *= 2
    return AffineWord(steps, odd_steps, offset, residue)


def least_representative(residue: int, depth: int, lower_bound: int = 2) -> int:
    modulus = 1 << depth
    return residue + max(0, (lower_bound - residue + modulus - 1) // modulus) * modulus


def make_certificate(
    depth: int, residue: int, word: str, lower_bound: int = 2
) -> Certificate:
    affine = affine_word(word)
    return Certificate(
        depth=depth,
        residue=residue,
        word=word,
        steps=affine.steps,
        odd_steps=affine.odd_steps,
        offset=affine.offset,
        least=least_representative(residue, depth, lower_bound),
        lower_bound=lower_bound,
    )


def check_certificate(data: Certificate | Mapping[str, object]) -> CheckResult:
    """Check every field, including the least eligible representative.

    lower_bound=1 is supported so the n=1 endpoint is a genuine negative
    regression test.  Production descent certificates use lower_bound=2.
    """
    if isinstance(data, Certificate):
        item = data.as_dict()
    elif isinstance(data, Mapping):
        item = dict(data)
    else:
        return CheckResult(False, "certificate must be a mapping")
    required = {
        "depth", "residue", "word", "steps", "odd_steps", "offset", "least", "lower_bound"
    }
    if set(item) != required:
        return CheckResult(False, "missing or unknown field")
    for key in required - {"word"}:
        if type(item[key]) is not int:
            return CheckResult(False, f"{key} must be an integer, not a Boolean or float")
    if item["depth"] < 1 or item["steps"] < 1 or item["steps"] > item["depth"]:
        return CheckResult(False, "require 1 <= steps <= depth")
    if item["lower_bound"] < 1:
        return CheckResult(False, "lower bound must be positive")
    if not 0 <= item["residue"] < 1 << item["depth"]:
        return CheckResult(False, "residue is not normalized")
    if type(item["word"]) is not str or len(item["word"]) != item["steps"]:
        return CheckResult(False, "word length disagrees with steps")
    try:
        affine = affine_word(item["word"])
    except ValueError as error:
        return CheckResult(False, str(error))
    if item["odd_steps"] != affine.odd_steps or item["offset"] != affine.offset:
        return CheckResult(False, "claimed affine constants are incorrect")
    if item["residue"] % (1 << affine.steps) != affine.residue:
        return CheckResult(False, "residue is inconsistent with the parity word")
    least = least_representative(item["residue"], item["depth"], item["lower_bound"])
    if item["least"] != least:
        return CheckResult(False, "claimed least representative is incorrect")
    multiplier = 3 ** affine.odd_steps
    denominator = 1 << affine.steps
    if denominator <= multiplier:
        return CheckResult(False, "affine slope is not contracting", multiplier, denominator)
    margin = (denominator - multiplier) * least - affine.offset
    if margin <= 0:
        return CheckResult(False, "strict inequality fails at least representative", multiplier, denominator, margin)
    return CheckResult(True, "verified for every eligible integer in this residue class", multiplier, denominator, margin)


def first_descent(n: int, max_steps: int = 10000) -> tuple[int, int, str] | None:
    if type(n) is not int or n <= 1:
        raise ValueError("first descent starts at an integer greater than one")
    if type(max_steps) is not int or max_steps < 1:
        raise ValueError("max_steps must be a positive integer")
    current = n
    word: list[str] = []
    for step in range(1, max_steps + 1):
        word.append(str(current % 2))
        current = shortcut(current)
        if current < n:
            return step, current, "".join(word)
    return None


def certify_input(n: int, max_steps: int = 10000) -> Certificate | None:
    """Bounded search; returns None if the bound is exhausted.

    Given a first-descent witness, refining the residue to 2^depth > n
    makes n the least eligible representative.  This construction never
    asserts that the bounded or unbounded search succeeds for every n.
    """
    witness = first_descent(n, max_steps)
    if witness is None:
        return None
    steps, _, word = witness
    certificate = make_certificate(max(steps, n.bit_length()), n, word)
    if not check_certificate(certificate).accepted:
        raise AssertionError("witness-to-certificate construction failed")
    return certificate


def odd_run_family(h: int) -> tuple[int, int, Certificate]:
    """An unconditional family of arbitrarily long certified odd blocks.

    For h>=2 let q be least with 2^q(2^h-1)>3^h-1, and let r be the
    inverse of 3^h modulo 2^q.  The returned certificate covers
        n == 2^h*r - 1 (mod 2^(h+q)).
    It uses h odd shortcut steps followed by q even steps.
    The search for q is independently bounded by h; no orbit is searched.
    """
    if type(h) is not int or h < 2:
        raise ValueError("h must be an integer at least two")
    two_h = 1 << h
    three_h = 3 ** h
    q = 1
    while (1 << q) * (two_h - 1) <= three_h - 1:
        q += 1
        if q > h:
            raise AssertionError("proved q <= h bound violated")
    r = pow(three_h, -1, 1 << q)
    residue = two_h * r - 1
    certificate = make_certificate(h + q, residue, "1" * h + "0" * q)
    if not check_certificate(certificate).accepted:
        raise AssertionError("uniform family proof invariant failed")
    return q, r, certificate


def select_known_certificate(n: int) -> Certificate | None:
    """A total arithmetic selector; None honestly exposes a coverage gap.

    It performs no Collatz trajectory search.  Its domain is exactly the
    union of the even class, 1 mod 4 above 1, and odd_run_family(h), h>=2.
    """
    if type(n) is not int or n < 1:
        raise ValueError("the carrier is the positive integers")
    if n == 1:
        return None
    if n % 2 == 0:
        return make_certificate(1, 0, "0")
    if n % 4 == 1:
        return make_certificate(2, 1, "10")
    h = ((n + 1) & -(n + 1)).bit_length() - 1
    _, _, certificate = odd_run_family(h)
    if n % (1 << certificate.depth) == certificate.residue:
        return certificate
    return None


def enumerate_prefix_certificates(max_depth: int) -> dict:
    """Finite prefix-free cover search, retaining earlier contracting prefixes.

    If a node has a contracting prefix with a threshold too large for its
    current least representative, a dyadic child can still close using that
    earlier prefix.  Discarding earlier prefixes would lose completeness of
    the refinement strategy.  The unresolved cylinders remain explicit.
    """
    if type(max_depth) is not int or max_depth < 1:
        raise ValueError("max_depth must be positive")
    # node: residue, odd count, offset, chronological word,
    #       best threshold, best prefix word
    pending = [(0, 0, 0, "", None, None)]
    closed_by_depth = []
    sample_certificates: list[dict] = []
    carried_prefix_closures = 0
    for depth in range(1, max_depth + 1):
        denominator_previous = 1 << (depth - 1)
        denominator = 1 << depth
        next_pending = []
        closed = 0
        for residue, odd_count, offset, word, threshold, best_word in pending:
            multiplier = 3 ** odd_count
            parity0 = ((multiplier * residue + offset) // denominator_previous) % 2
            for lift in (0, 1):
                child_residue = residue + lift * denominator_previous
                parity = parity0 ^ lift
                child_word = word + str(parity)
                child_odd = odd_count + parity
                child_offset = 3 * offset + denominator_previous if parity else offset
                child_multiplier = multiplier * (3 if parity else 1)
                child_threshold, child_best_word = threshold, best_word
                if child_multiplier < denominator:
                    candidate = child_offset // (denominator - child_multiplier) + 1
                    if child_threshold is None or candidate < child_threshold:
                        child_threshold, child_best_word = candidate, child_word
                least = least_representative(child_residue, depth)
                if child_threshold is not None and least >= child_threshold:
                    certificate = make_certificate(depth, child_residue, child_best_word)
                    if not check_certificate(certificate).accepted:
                        raise AssertionError("prefix cover proposed an invalid certificate")
                    closed += 1
                    carried_prefix_closures += len(child_best_word) < depth
                    if len(sample_certificates) < 100:
                        sample_certificates.append(certificate.as_dict())
                else:
                    next_pending.append((child_residue, child_odd, child_offset, child_word,
                                         child_threshold, child_best_word))
        pending = next_pending
        closed_by_depth.append({
            "depth": depth,
            "new_closed_cylinders": closed,
            "unresolved_cylinders": len(pending),
            "denominator": denominator,
            "covered_density_numerator": denominator - len(pending),
        })
    all_odd_residue = (1 << max_depth) - 1
    return {
        "max_depth": max_depth,
        "levels": closed_by_depth,
        "closures_using_earlier_prefix": carried_prefix_closures,
        "all_odd_cylinder_unresolved": any(node[0] == all_odd_residue for node in pending),
        "sample_certificates": sample_certificates,
    }
