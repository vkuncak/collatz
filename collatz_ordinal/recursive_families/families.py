"""Recursive 1-mod-4 ladders with an independently decreasing parameter.

The families retain the original target.  Their constructors do not search
an orbit.  Fixed finite seed certificates are checked before being lifted
to an infinite family.  The entire reset family remains an open obligation.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from functools import lru_cache
from typing import Mapping

from collatz_ordinal.arithmetic.certificates import (
    affine_word, check_certificate, make_certificate,
)
from collatz_ordinal.transport.transport import (
    FamilyInstance, Selection, check_transport, contains, make_transport,
    valuation_two,
)


@dataclass(frozen=True)
class SeedSpec:
    name: str
    prefix: str
    repetitions: int
    minimum_start: int
    expected_endpoint: int


SEEDS = {
    "159": SeedSpec("159", "11111011111000", 3, 159, 122),
    "1819": SeedSpec("1819", "110111111111110100111111011100101010110100101101100001", 3, 1819, 1067),
}


@dataclass(frozen=True)
class RecursiveCheck:
    accepted: bool
    reason: str
    recursion_parameter: int | None = None


@dataclass(frozen=True)
class TailUse:
    remaining: int
    coefficient: int
    start: int
    endpoint: int
    word: str
    source_residue: int
    source_depth: int
    source_lower_bound: int


@dataclass(frozen=True)
class TailReplay:
    entry: int
    repetitions: int
    final_even: bool
    initial_coefficient: int
    sources: tuple[TailUse, ...]
    endpoint: int

    def as_dict(self) -> dict:
        return asdict(self)


def _seed_certificate(spec: SeedSpec):
    word = spec.prefix + "10" * spec.repetitions + "0"
    certificate = make_certificate(len(word), spec.minimum_start, word)
    if not check_certificate(certificate).accepted:
        raise AssertionError("fixed seed is not a valid class certificate")
    endpoint = (3 ** certificate.odd_steps * spec.minimum_start + certificate.offset) // (1 << certificate.steps)
    prefix = affine_word(spec.prefix)
    entry = (3 ** prefix.odd_steps * spec.minimum_start + prefix.offset) // (1 << prefix.steps)
    if endpoint != spec.expected_endpoint or entry <= 1:
        raise AssertionError("seed endpoint or recursive-entry guard failed")
    return certificate


@lru_cache(maxsize=None, typed=True)
def odd_ladder_family(h: int) -> FamilyInstance:
    """W_h=1^h 0 (10)^(2h), h>=2, with actual h-odd/one-even initial phase."""
    if type(h) is not int or h < 2:
        raise ValueError("h must be an integer at least two")
    repetitions = 2 * h
    prefix = "1" * h + "0"
    word = prefix + "10" * repetitions
    residue = affine_word(word).residue
    transport = make_transport(len(word), residue, (prefix,) + ("10",) * repetitions)
    if not check_transport(transport).accepted:
        raise AssertionError("proved odd-ladder descent failed")
    return FamilyInstance("odd_run_ladder", {"h": h, "repetitions": repetitions}, transport)


@lru_cache(maxsize=None, typed=True)
def nested_ladder_family(t: int, h: int) -> FamilyInstance:
    """(110)^t 1^h0 (10)^(2h), with exact minimum hierarchy tier t+1.

    The minimum-tier statement concerns the frozen cycle3 base selector and
    the repeated_transfer hierarchy.  It does not claim that every other
    proof method needs this tier or this ordinal bound.
    """
    if type(t) is not int or t < 0 or type(h) is not int or h < max(59, t):
        raise ValueError("require integer t>=0 and h>=max(59,t)")
    prefix = "110" * t + "1" * h + "0"
    word = prefix + "10" * (2 * h)
    residue = affine_word(word).residue
    words = ("110",) * t + ("1" * h + "0",) + ("10",) * (2 * h)
    transport = make_transport(len(word), residue, words)
    if not check_transport(transport).accepted:
        raise AssertionError("proved nested-ladder original-target descent failed")
    return FamilyInstance("nested_odd_ladder", {"t": t, "h": h, "repetitions": 2 * h}, transport)


@lru_cache(maxsize=None, typed=True)
def seed_ladder_family(name: str, repetitions: int) -> FamilyInstance:
    """Lift one fixed checked seed to P(10)^t0 for every t>=3.

    This is an unbounded family of guarded recursive words.  Its need for
    tail calls before crossing the original target is not claimed unbounded;
    the odd_ladder_family supplies that stronger property.
    """
    if name not in SEEDS:
        raise ValueError("unknown checked seed")
    spec = SEEDS[name]
    if type(repetitions) is not int or repetitions < spec.repetitions:
        raise ValueError("repetitions must be an integer at least the checked base")
    _seed_certificate(spec)
    word = spec.prefix + "10" * repetitions + "0"
    residue = affine_word(word).residue
    transport = make_transport(len(word), residue,
                               (spec.prefix,) + ("10",) * repetitions + ("0",),
                               lower_bound=spec.minimum_start)
    if not check_transport(transport).accepted:
        raise AssertionError("proved seed-ladder extension failed")
    return FamilyInstance("seed_ladder_" + name, {"repetitions": repetitions}, transport)


def check_recursive_family(data: FamilyInstance | Mapping[str, object]) -> RecursiveCheck:
    """Check the named family theorem's parameters, guards and exact affine proof."""
    if isinstance(data, FamilyInstance):
        item = data.as_dict()
    elif isinstance(data, Mapping):
        item = dict(data)
    else:
        return RecursiveCheck(False, "expected a family certificate mapping")
    if set(item) != {"family", "parameters", "transport"}:
        return RecursiveCheck(False, "missing or unknown family field")
    parameters = item["parameters"]
    if not isinstance(parameters, Mapping):
        return RecursiveCheck(False, "parameters must be a mapping")
    family = item["family"]
    if family == "nested_odd_ladder":
        if set(parameters) != {"t", "h", "repetitions"}:
            return RecursiveCheck(False, "incorrect nested-ladder parameter fields")
        t, h, repetitions = parameters["t"], parameters["h"], parameters["repetitions"]
        if (type(t) is not int or t < 0 or type(h) is not int or h < max(59, t)
                or type(repetitions) is not int or repetitions != 2 * h):
            return RecursiveCheck(False, "invalid nested-ladder hierarchy/guard parameters")
        prefix, suffix, lower = "110" * t + "1" * h + "0", "", 2
    elif family == "odd_run_ladder":
        if set(parameters) != {"h", "repetitions"}:
            return RecursiveCheck(False, "incorrect odd-ladder parameter fields")
        h, repetitions = parameters["h"], parameters["repetitions"]
        if type(h) is not int or h < 2 or type(repetitions) is not int or repetitions != 2 * h:
            return RecursiveCheck(False, "odd-ladder counter must equal twice h>=2")
        prefix, suffix, lower = "1" * h + "0", "", 2
    elif family in ("seed_ladder_159", "seed_ladder_1819"):
        if set(parameters) != {"repetitions"}:
            return RecursiveCheck(False, "incorrect seed-ladder parameter fields")
        repetitions = parameters["repetitions"]
        spec = SEEDS[family.removeprefix("seed_ladder_")]
        if type(repetitions) is not int or repetitions < spec.repetitions:
            return RecursiveCheck(False, "recursive parameter is below its checked base")
        _seed_certificate(spec)
        prefix, suffix, lower = spec.prefix, "0", spec.minimum_start
    else:
        return RecursiveCheck(False, "unknown proved recursive family")
    if not isinstance(item["transport"], Mapping):
        return RecursiveCheck(False, "transport must be a JSON-compatible mapping")
    checked = check_transport(item["transport"])
    if not checked.accepted:
        return RecursiveCheck(False, "affine transport failed: " + checked.reason)
    certificate = item["transport"]["certificate"]
    expected = prefix + "10" * repetitions + suffix
    if certificate["word"] != expected or certificate["depth"] != len(expected):
        return RecursiveCheck(False, "word or modulus disagrees with the recursive grammar")
    if certificate["lower_bound"] != lower:
        return RecursiveCheck(False, "family lower-bound guard was changed")
    # Transport already verifies the least representative and compatible
    # residue; the exact grammar gives every recursive 1 mod4 guard.
    return RecursiveCheck(True, "recursive grammar, guards, and original-target certificate verified", repetitions)


def replay_tail(entry: int, repetitions: int, final_even: bool) -> TailReplay:
    """Execute the proved recursive rule (r,b)->(r-1,3b), with no search fuel.

    Guard: entry=1+4^r*b, b>0; if closing with0, b is odd.  Every r>0
    call uses the already checked1 mod4 source certificate.  At r=0 the
    optional even rule is a finite base case, not a recursive call.
    """
    if type(entry) is not int or entry <= 1:
        raise ValueError("recursive entry must exceed one")
    if type(repetitions) is not int or repetitions < 0 or type(final_even) is not bool:
        raise ValueError("invalid recursion parameter or base-case choice")
    coefficient, remainder = divmod(entry - 1, 1 << (2 * repetitions))
    if remainder or coefficient < 1 or (final_even and coefficient % 2 != 1):
        raise ValueError("recursive dyadic/coefficient guard failed")
    initial_coefficient = coefficient
    current = entry
    sources = []
    for remaining in range(repetitions, 0, -1):
        if current != 1 + (1 << (2 * remaining)) * coefficient or current < 5 or current % 4 != 1:
            raise AssertionError("recursive source lower-bound/residue guard failed")
        endpoint = (3 * current + 1) // 4
        sources.append(TailUse(remaining, coefficient, current, endpoint, "10", 1, 2, 2))
        coefficient *= 3
        if endpoint != 1 + (1 << (2 * (remaining - 1))) * coefficient or endpoint >= current:
            raise AssertionError("recursive rule or strict source descent failed")
        current = endpoint
    if final_even:
        if current != 1 + coefficient or current % 2 or current < 2:
            raise AssertionError("even base-case guard failed")
        endpoint = current // 2
        sources.append(TailUse(0, coefficient, current, endpoint, "0", 0, 1, 2))
        current = endpoint
    return TailReplay(entry, repetitions, final_even, initial_coefficient, tuple(sources), current)


def replay_family(instance: FamilyInstance, n: int | None = None) -> dict:
    checked = check_recursive_family(instance)
    if not checked.accepted:
        raise ValueError(checked.reason)
    certificate = instance.transport.certificate
    if n is None:
        n = certificate.least
    if not contains(certificate, n):
        raise ValueError("input violates the family residue or lower bound")
    if instance.family == "nested_odd_ladder":
        prefix = "110" * instance.parameters["t"] + "1" * instance.parameters["h"] + "0"
        final_even = False
    elif instance.family == "odd_run_ladder":
        prefix = "1" * instance.parameters["h"] + "0"
        final_even = False
    else:
        prefix = SEEDS[instance.family.removeprefix("seed_ladder_")].prefix
        final_even = True
    affine = affine_word(prefix)
    numerator = 3 ** affine.odd_steps * n + affine.offset
    entry, remainder = divmod(numerator, 1 << affine.steps)
    if remainder:
        raise AssertionError("family prefix is nonintegral")
    tail = replay_tail(entry, instance.parameters["repetitions"], final_even)
    full_endpoint = (3 ** certificate.odd_steps * n + certificate.offset) // (1 << certificate.steps)
    if tail.endpoint != full_endpoint or not tail.endpoint < n:
        raise AssertionError("recursive endpoint lost the original target")
    return {"original_target": n, "prefix": prefix, "entry": entry,
            "tail": tail.as_dict(), "endpoint": tail.endpoint,
            "original_target_closed": True}


def recognize_nested_family(n: int) -> FamilyInstance | None:
    """Read t,h from the input, then check the finite tail guard.

    This supplies a finite successful tier t+1 on the admitted family
    without searching upward through hierarchy levels.
    """
    if type(n) is not int or n <= 1:
        return None
    valuation = valuation_two(n + 5)
    if valuation % 3 != 2:
        return None
    t = (valuation - 2) // 3
    child = 9 ** t * ((n + 5) >> (3 * t)) - 5
    if child <= 1:
        return None
    h = valuation_two(child + 1)
    if h < max(59, t):
        return None
    instance = nested_ladder_family(t, h)
    return instance if contains(instance.transport.certificate, n) else None


def select_family_certificate(n: int) -> Selection:
    """Recognize these families alone, with an explicit complement.

    This does not replace the hierarchy's fixed cycle3 base selector.
    The seed-family counter is read from v2(prefix_image-1), not searched.
    """
    if type(n) is not int or n < 1:
        raise ValueError("n must be positive")
    if n == 1:
        return Selection("terminal", "one", None, 0)
    for name, spec in SEEDS.items():
        prefix = affine_word(spec.prefix)
        if n < spec.minimum_start or n % (1 << prefix.steps) != prefix.residue:
            continue
        entry = (3 ** prefix.odd_steps * n + prefix.offset) // (1 << prefix.steps)
        if entry <= 1:
            continue
        valuation = valuation_two(entry - 1)
        if valuation % 2 == 0 and valuation // 2 >= spec.repetitions:
            instance = seed_ladder_family(name, valuation // 2)
            if not contains(instance.transport.certificate, n):
                raise AssertionError("counter recognition lost a seed-family guard")
            return Selection("certified", instance.family, instance.transport, 0)
    nested = recognize_nested_family(n)
    if nested is not None:
        return Selection("certified", nested.family, nested.transport, 0)
    if n % 4 == 3:
        instance = odd_ladder_family(valuation_two(n + 1))
        if contains(instance.transport.certificate, n):
            return Selection("certified", instance.family, instance.transport, 0)
    return Selection("coverage_gap", "outside_recursive_families", None, 0)


def reset_prefix(j: int) -> dict:
    """A uniform algebraic reduction of the reset family, not a descent proof.

    n_j reaches the odd M_j=(3^(6j)-1)/(8*2^v2(j)) after6j+5+v2(j)
    shortcut steps.  This generally remains far above the original target.
    """
    if type(j) is not int or j < 1:
        raise ValueError("j must be positive")
    n = ((1 << (6 * j + 2)) - 13) // 9
    r = 6 * j - 1
    u = valuation_two(j)
    mersenne = (1 << r) - 1
    endpoint = (3 ** (6 * j) - 1) // (8 << u)
    word = "110" + "1" * r + "010" + "0" * u
    affine = affine_word(word)
    if n % (1 << affine.steps) != affine.residue:
        raise AssertionError("uniform reset-prefix parity guard failed")
    numerator = 3 ** affine.odd_steps * n + affine.offset
    actual, remainder = divmod(numerator, 1 << affine.steps)
    if remainder or actual != endpoint or endpoint % 2 != 1 or endpoint <= n:
        raise AssertionError("reset-prefix identity or unresolved-target claim failed")
    return {"j": j, "start": n, "reset_odd_budget": r,
            "after_three_steps": mersenne, "extra_even_steps": u,
            "word": word, "steps": len(word), "endpoint": endpoint,
            "endpoint_form": "(3^(6*j)-1)/(8*2^v2(j))",
            "original_target_closed": False}
