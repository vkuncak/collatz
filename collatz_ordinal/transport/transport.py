"""Exact composition and independently total symbolic Collatz selectors.

The checker never replaces the original descent target by an intermediate
value.  A finite fallback search reports coverage_gap when exhausted.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from functools import lru_cache
from typing import Mapping, Sequence

from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, certify_input, check_certificate, make_certificate,
    select_known_certificate,
)


@dataclass(frozen=True)
class Block:
    word: str
    steps: int
    odd_steps: int
    offset: int


@dataclass(frozen=True)
class TransportCertificate:
    certificate: Certificate
    blocks: tuple[Block, ...]
    target: str = "original_start"

    def as_dict(self) -> dict:
        return {
            "target": self.target,
            "certificate": self.certificate.as_dict(),
            "blocks": [asdict(block) for block in self.blocks],
        }


@dataclass(frozen=True)
class TransportCheck:
    accepted: bool
    reason: str
    steps: int | None = None
    multiplier: int | None = None
    offset: int | None = None
    original_target_margin: int | None = None


@dataclass(frozen=True)
class FamilyInstance:
    family: str
    parameters: dict[str, int]
    transport: TransportCertificate

    def as_dict(self) -> dict:
        return {"family": self.family, "parameters": self.parameters,
                "transport": self.transport.as_dict()}


@dataclass(frozen=True)
class Selection:
    status: str
    source: str
    transport: TransportCertificate | None
    fallback_steps: int

    @property
    def certificate(self) -> Certificate | None:
        return self.transport.certificate if self.transport is not None else None

    def as_dict(self) -> dict:
        return {"status": self.status, "source": self.source,
                "fallback_steps": self.fallback_steps,
                "transport": self.transport.as_dict() if self.transport else None}


def block(word: str) -> Block:
    if not word:
        raise ValueError("blocks must be nonempty")
    value = affine_word(word)
    return Block(word, value.steps, value.odd_steps, value.offset)


def make_transport(
    depth: int, residue: int, words: Sequence[str], lower_bound: int = 2,
) -> TransportCertificate:
    if not words or any(not word for word in words):
        raise ValueError("supply at least one nonempty block")
    return TransportCertificate(
        make_certificate(depth, residue, "".join(words), lower_bound),
        tuple(block(word) for word in words),
    )


def wrap_certificate(certificate: Certificate) -> TransportCertificate:
    return TransportCertificate(certificate, (block(certificate.word),))


def check_transport(data: TransportCertificate | Mapping[str, object]) -> TransportCheck:
    """Validate block data, composition, and descent below the ORIGINAL n."""
    if isinstance(data, TransportCertificate):
        item = data.as_dict()
    elif isinstance(data, Mapping):
        item = dict(data)
    else:
        return TransportCheck(False, "transport certificate must be a mapping")
    if set(item) != {"target", "certificate", "blocks"}:
        return TransportCheck(False, "missing or unknown transport field")
    if item["target"] != "original_start":
        return TransportCheck(False, "target must remain the original start")
    if not isinstance(item["certificate"], Mapping):
        return TransportCheck(False, "affine certificate must be a mapping")
    if not isinstance(item["blocks"], (tuple, list)) or not item["blocks"]:
        return TransportCheck(False, "at least one block is required")
    total_steps = total_odd = total_offset = 0
    words = []
    for entry in item["blocks"]:
        if not isinstance(entry, Mapping) or set(entry) != {"word", "steps", "odd_steps", "offset"}:
            return TransportCheck(False, "malformed affine block")
        if any(type(entry[key]) is not int for key in ("steps", "odd_steps", "offset")):
            return TransportCheck(False, "block constants must be integers")
        if type(entry["word"]) is not str or not entry["word"]:
            return TransportCheck(False, "block word must be nonempty")
        try:
            recomputed = affine_word(entry["word"])
        except ValueError as error:
            return TransportCheck(False, str(error))
        if (entry["steps"], entry["odd_steps"], entry["offset"]) != (
            recomputed.steps, recomputed.odd_steps, recomputed.offset
        ):
            return TransportCheck(False, "block constants disagree with its word")
        # If F(n)=(A*n+b)/2^k and G(x)=(M*x+c)/2^j, then
        # G(F(n))=(M*A*n+M*b+2^k*c)/2^(k+j).
        total_offset = 3 ** recomputed.odd_steps * total_offset + (1 << total_steps) * recomputed.offset
        total_steps += recomputed.steps
        total_odd += recomputed.odd_steps
        words.append(entry["word"])
    claimed = item["certificate"]
    if claimed.get("word") != "".join(words):
        return TransportCheck(False, "block concatenation disagrees with certificate word")
    if (claimed.get("steps"), claimed.get("odd_steps"), claimed.get("offset")) != (
        total_steps, total_odd, total_offset
    ):
        return TransportCheck(False, "composed affine constants disagree with certificate")
    result = check_certificate(claimed)
    return TransportCheck(result.accepted, result.reason, total_steps, 3 ** total_odd,
                          total_offset, result.margin)


def contains(certificate: Certificate, n: int) -> bool:
    return type(n) is int and n >= certificate.lower_bound and n % (1 << certificate.depth) == certificate.residue


def append_even_extension(prefix: str) -> tuple[int, Certificate]:
    """A checked descent subcylinder of any nonempty parity cylinder.

    Search only 0 <= q <= len(prefix)+1.  The endpoint bound proving
    success at the final value is independent of any Collatz trajectory.
    This does not say that a specified input lies in the chosen subcylinder.
    """
    if type(prefix) is not str or not prefix:
        raise ValueError("a nonempty parity prefix is required")
    affine_word(prefix)  # validate before entering the independently bounded loop
    for q in range(len(prefix) + 2):
        word = prefix + "0" * q
        residue = affine_word(word).residue
        certificate = make_certificate(len(word), residue, word)
        if check_certificate(certificate).accepted:
            return q, certificate
    raise AssertionError("proved finite even-extension bound violated")


@lru_cache(maxsize=None, typed=True)
def odd_even_odd_family(h: int) -> FamilyInstance:
    """The disjoint new family 1^h 0 1 0^q, with a proved q<=h bound."""
    if type(h) is not int or h < 2:
        raise ValueError("h must be an integer at least two")
    multiplier = 3 ** (h + 1)
    for q in range(1, h + 1):
        inverse = pow(multiplier, -1, 1 << (q + 2))
        residue = (1 << h) * inverse - 1
        transport = make_transport(h + q + 2, residue, ("1" * h, "0", "1", "0" * q))
        if check_transport(transport).accepted:
            return FamilyInstance("odd_even_odd", {"h": h, "q": q, "inverse": inverse}, transport)
    raise AssertionError("proved q<=h bound violated")


PUMP = "110"
SEED_TAIL = "11111010110111011110100111011011111100111100010101000100"


@lru_cache(maxsize=None, typed=True)
def pumped_seed_family(t: int) -> FamilyInstance:
    """Prefix-free family (110)^t V 0^q, including n=27 when t=1.

    V is a fixed 56-bit word, validated by the same symbolic checker.
    No trajectory search is performed by this constructor.
    """
    if type(t) is not int or t < 1:
        raise ValueError("t must be a positive integer")
    prefix = PUMP * t + SEED_TAIL
    q, certificate = append_even_extension(prefix)
    words = [PUMP] * t + [SEED_TAIL]
    if q:
        words.append("0" * q)
    transport = TransportCertificate(certificate, tuple(block(word) for word in words))
    if not check_transport(transport).accepted:
        raise AssertionError("generated transport failed composition check")
    return FamilyInstance("pumped_seed", {"t": t, "q": q}, transport)


def valuation_two(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError("valuation requires a positive integer")
    return (n & -n).bit_length() - 1


def select_certificate(n: int, fallback_steps: int = 0) -> Selection:
    """Independently total extension of the cycle-1 structural selector.

    The optional fallback is a visibly bounded finite search.  Exhaustion
    reports coverage_gap and never becomes an assumed progress theorem.
    """
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    if type(fallback_steps) is not int or fallback_steps < 0:
        raise ValueError("fallback_steps must be a nonnegative integer")
    if n == 1:
        return Selection("terminal", "one", None, fallback_steps)
    previous = select_known_certificate(n)
    if previous is not None:
        return Selection("certified", "cycle1_structural", wrap_certificate(previous), fallback_steps)
    h = valuation_two(n + 1)
    family = odd_even_odd_family(h)
    if contains(family.transport.certificate, n):
        return Selection("certified", family.family, family.transport, fallback_steps)
    v = valuation_two(n + 5)
    if v >= 5 and v % 3 == 2:
        t = (v - 2) // 3
        family = pumped_seed_family(t)
        if contains(family.transport.certificate, n):
            return Selection("certified", family.family, family.transport, fallback_steps)
    if fallback_steps:
        certificate = certify_input(n, fallback_steps)
        if certificate is not None:
            return Selection("certified", "bounded_fallback", wrap_certificate(certificate), fallback_steps)
    reason = "finite_budget_exhausted" if fallback_steps else "outside_proved_families"
    return Selection("coverage_gap", reason, None, fallback_steps)
