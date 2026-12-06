"""Guarded switches, fixed-tail pullbacks, and symbolic suffix transfer.

No new orbit is searched by the structural selector.  Its optional fallback
is visibly bounded.  Coverage gaps remain an explicit possible result.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
from functools import lru_cache

from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, certify_input, check_certificate, make_certificate,
)
from collatz_ordinal.transport.transport import (
    FamilyInstance, Selection, TransportCertificate, check_transport, contains,
    make_transport, pumped_seed_family, select_certificate as cycle2_select,
    valuation_two, wrap_certificate,
)


@dataclass(frozen=True)
class TailTemplate:
    name: str
    certificate: Certificate


TAILS = {
    "one_mod_four": TailTemplate("pullback_1_mod4", make_certificate(2, 1, "10")),
    "three_mod_sixteen": TailTemplate("pullback_3_mod16", make_certificate(4, 3, "1100")),
}


@dataclass(frozen=True)
class Phase:
    start: int
    odd_run: int
    even_run: int
    odd_run_endpoint: int
    endpoint: int
    word: str

    def as_dict(self) -> dict:
        return asdict(self)


@dataclass(frozen=True)
class SuffixTransfer:
    prefix_steps: int
    prefix_multiplier: int
    prefix_denominator: int
    source_least: int
    suffix_least: int
    common_endpoint: int
    transport: TransportCertificate

    def as_dict(self) -> dict:
        item = asdict(self)
        item["transport"] = self.transport.as_dict()
        return item


@dataclass(frozen=True)
class PhaseAttempt:
    phase: Phase
    tail: Certificate
    transport: TransportCertificate
    endpoint: int
    accepted: bool
    reason: str

    def as_dict(self) -> dict:
        return {
            "phase": self.phase.as_dict(), "tail": self.tail.as_dict(),
            "transport": self.transport.as_dict(), "endpoint": self.endpoint,
            "accepted": self.accepted, "reason": self.reason,
        }


def maximal_odd_even_phase(n: int) -> Phase:
    """Collapse the actual maximal odd run and the following maximal even run.

    Closed arithmetic and valuations replace an unbounded trajectory search.
    The resulting odd endpoint may exceed the original n.
    """
    if type(n) is not int or n <= 1 or n % 2 == 0:
        raise ValueError("a phase starts at an odd integer greater than one")
    h = valuation_two(n + 1)
    a = (n + 1) >> h
    after_odd = 3 ** h * a - 1
    e = valuation_two(after_odd)
    endpoint = after_odd >> e
    return Phase(n, h, e, after_odd, endpoint, "1" * h + "0" * e)


@lru_cache(maxsize=None, typed=True)
def pullback_family(h: int, tail_name: str) -> FamilyInstance:
    """Choose a proved finite e<=h, placing a variable even run BEFORE a fixed tail.

    The only supported fixed tails are the independently certified classes
    1 mod 4 with word10, and 3 mod16 with word1100.  The e<=h theorem applies
    to these templates, not to an arbitrary replacement tail.
    """
    if type(h) is not int or h < 2:
        raise ValueError("h must be an integer at least two")
    if tail_name not in TAILS:
        raise ValueError("unsupported proved tail template")
    template = TAILS[tail_name]
    tail = template.certificate
    for e in range(1, h + 1):
        modulus = 1 << (e + tail.depth)
        inverse = pow(3 ** h, -1, modulus)
        a_residue = ((tail.residue << e) + 1) * inverse % modulus
        residue = (1 << h) * a_residue - 1
        transport = make_transport(h + e + tail.depth, residue,
                                   ("1" * h, "0" * e, tail.word))
        if check_transport(transport).accepted:
            landing = (3 ** h * a_residue - 1) >> e
            if not contains(tail, landing):
                raise AssertionError("proved landing-domain guard failed")
            return FamilyInstance(template.name, {
                "h": h, "e": e, "a_residue": a_residue,
                "landing_at_least_input": landing,
            }, transport)
    raise AssertionError("proved e<=h pullback bound violated")


def suffix_transfer(source: Certificate, prefix_steps: int) -> SuffixTransfer:
    """Transfer a whole source cylinder through a strictly expanding prefix.

    The suffix certificate retains an explicit lower bound equal to the
    prefix image of the source's least eligible representative.
    """
    if not check_certificate(source).accepted:
        raise ValueError("source must be an accepted affine certificate")
    if type(prefix_steps) is not int or not 1 <= prefix_steps < source.steps:
        raise ValueError("cut must leave a nonempty prefix and suffix")
    prefix = affine_word(source.word[:prefix_steps])
    multiplier = 3 ** prefix.odd_steps
    denominator = 1 << prefix.steps
    if multiplier <= denominator:
        raise ValueError("this transfer rule requires a strictly expanding prefix")
    numerator = multiplier * source.least + prefix.offset
    least, remainder = divmod(numerator, denominator)
    if remainder:
        raise AssertionError("source prefix is nonintegral")
    full_numerator = 3 ** source.odd_steps * source.least + source.offset
    endpoint, remainder = divmod(full_numerator, 1 << source.steps)
    if remainder or not endpoint < source.least < least:
        raise AssertionError("source and prefix target inequalities failed")
    depth = source.depth - prefix_steps
    suffix = source.word[prefix_steps:]
    transport = make_transport(depth, least % (1 << depth), (suffix,), lower_bound=least)
    if not check_transport(transport).accepted:
        raise AssertionError("proved suffix-transfer certificate failed")
    return SuffixTransfer(prefix_steps, multiplier, denominator, source.least,
                          least, endpoint, transport)


@lru_cache(maxsize=1)
def seed_suffix_transfers() -> tuple[SuffixTransfer, ...]:
    """Finite symbolic closure of the existing cycle-2 class containing27.

    All qualifying prefix cuts are generated uniformly.  No list of
    intermediate point values or newly searched orbits is supplied.
    """
    source = pumped_seed_family(1).transport.certificate
    transfers = []
    for cut in range(1, source.steps):
        prefix = affine_word(source.word[:cut])
        if 3 ** prefix.odd_steps > 1 << cut:
            transfers.append(suffix_transfer(source, cut))
    return tuple(transfers)


def known_candidates(n: int):
    """Finite nonrecursive source grammar for a checked transfer."""
    previous = cycle2_select(n, fallback_steps=0)
    if previous.status == "certified":
        yield "cycle2_structural", previous.transport
    if n > 1 and n % 4 == 3:
        h = valuation_two(n + 1)
        for name in TAILS:
            family = pullback_family(h, name)
            if contains(family.transport.certificate, n):
                yield family.family, family.transport
    for transfer in seed_suffix_transfers():
        if contains(transfer.transport.certificate, n):
            yield "suffix_transfer", transfer.transport


def try_phase_transfer(n: int, tail: Certificate) -> PhaseAttempt:
    """Test an actual maximal phase followed by a known tail against original n."""
    phase = maximal_odd_even_phase(n)
    if not check_certificate(tail).accepted or not contains(tail, phase.endpoint):
        raise ValueError("tail certificate must cover the actual phase endpoint")
    word = phase.word + tail.word
    # This refinement preserves the landing cylinder, the actual phase
    # parities, and the original n as the least eligible representative.
    depth = max(len(phase.word) + tail.depth, n.bit_length())
    transport = make_transport(depth, n, ("1" * phase.odd_run,
                                         "0" * phase.even_run, tail.word))
    result = check_transport(transport)
    affine = affine_word(word)
    endpoint, remainder = divmod(3 ** affine.odd_steps * n + affine.offset, 1 << affine.steps)
    if remainder:
        raise AssertionError("guarded phase composition is nonintegral")
    return PhaseAttempt(phase, tail, transport, endpoint, result.accepted, result.reason)


def select_certificate(n: int, fallback_steps: int = 0) -> Selection:
    """Fixed independently total switching selector, with explicit complement.

    Only one actual maximal odd/even phase is tried.  The downstream source
    grammar is finite and nonrecursive, so repeated phase changes are not
    assumed to terminate.  Optional fallback is an explicit finite budget.
    """
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    if type(fallback_steps) is not int or fallback_steps < 0:
        raise ValueError("fallback_steps must be a nonnegative integer")
    if n == 1:
        return Selection("terminal", "one", None, fallback_steps)
    for source, transport in known_candidates(n):
        return Selection("certified", source, transport, fallback_steps)
    # Even and1 mod4 starts were handled by cycle2, leaving odd starts >1.
    phase = maximal_odd_even_phase(n)
    if phase.endpoint == 1:
        depth = max(len(phase.word), n.bit_length())
        transport = make_transport(depth, n, ("1" * phase.odd_run, "0" * phase.even_run))
        if not check_transport(transport).accepted:
            raise AssertionError("terminal phase must descend")
        return Selection("certified", "terminal_phase", transport, fallback_steps)
    for _, downstream in known_candidates(phase.endpoint):
        attempt = try_phase_transfer(n, downstream.certificate)
        if attempt.accepted:
            return Selection("certified", "phase_transfer", attempt.transport, fallback_steps)
    if fallback_steps:
        certificate = certify_input(n, fallback_steps)
        if certificate is not None:
            return Selection("certified", "bounded_fallback", wrap_certificate(certificate), fallback_steps)
    reason = "finite_budget_exhausted" if fallback_steps else "outside_switching_families"
    return Selection("coverage_gap", reason, None, fallback_steps)


def cylinder_union_density(certificates) -> Fraction:
    """Exact density of a FINITE union, accounting for overlapping cylinders.

    Each lower bound excludes only finitely many integers, and therefore
    does not change this finite union's natural density.  This function
    does not assert a density for an unspecified infinite selector.
    """
    root = {}
    for certificate in certificates:
        if not check_certificate(certificate).accepted:
            raise ValueError("union entries must be accepted certificates")
        node = root
        for position in range(certificate.depth):
            if node.get("closed"):
                break
            bit = (certificate.residue >> position) & 1
            node = node.setdefault(bit, {})
        else:
            node.clear()
            node["closed"] = True

    def measure(node, depth):
        if node.get("closed"):
            return Fraction(1, 1 << depth)
        return sum((measure(child, depth + 1) for child in node.values()), Fraction())

    return measure(root, 0)
