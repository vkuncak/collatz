"""Symbolic exact ranks and an independent edge checker for bounded setups.

The node carrier is the same full positive carrier as formal cycle 6:
drain currents need not exceed their anchors.  Only setup is restricted
by y<=N*N. Interpreter returns are not dependency edges.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass

from collatz_ordinal.call_height.models import Call
from collatz_ordinal.switching_families.families import maximal_odd_even_phase


class RankTooLarge(ValueError):
    """Numeric display was declined; symbolic rank checking remains available."""


@dataclass(frozen=True)
class RankExpression:
    """The natural number base^(2^exponent_level)+offset, without expansion."""

    base: int
    exponent_level: int
    offset: int

    def __post_init__(self):
        if any(type(value) is not int or value < 0 for value in
               (self.base, self.exponent_level, self.offset)):
            raise ValueError("rank-expression parameters must be nonnegative integers")

    @property
    def expression(self) -> str:
        if self.base < 2:
            return str(self.base + self.offset)
        if self.exponent_level == 0:
            return str(self.base + self.offset)
        power = f"{self.base}^(2^{self.exponent_level})"
        return power if self.offset == 0 else f"{power}+{self.offset}"

    def as_dict(self) -> dict:
        return {**asdict(self), "expression": self.expression}

    def materialize(self, max_bits: int = 1_000_000) -> int:
        """Optional integer evaluation with a conservative output-size guard.

        This limit is for displaying/testing a gigantic known natural
        number. It is not part of the dependency theorem or selector fuel.
        No large exponent is built before the size check.
        """
        if type(max_bits) is not int or max_bits < 1:
            raise ValueError("max_bits must be a positive integer")
        if self.base < 2 or self.exponent_level == 0:
            value = self.base + self.offset
            if value.bit_length() > max_bits:
                raise RankTooLarge("the rank exceeds the requested numeric display budget")
            return value
        if self.exponent_level >= max_bits.bit_length():
            raise RankTooLarge("the symbolic power exceeds the requested numeric display budget")
        exponent = 1 << self.exponent_level
        power_upper = self.base.bit_length() * exponent
        upper = power_upper if self.offset == 0 else max(power_upper, self.offset.bit_length()) + 1
        if upper > max_bits:
            raise RankTooLarge("the conservative rank-size bound exceeds the numeric display budget")
        value = pow(self.base, exponent) + self.offset
        if value.bit_length() > max_bits:
            raise AssertionError("the preflight integer-size bound was incorrect")
        return value


def rank(call: Call, scheme: str = "exact") -> RankExpression:
    """Exact intrinsic rank by default; a looser upper rank is also exposed.

    Exact: R0=0, Rr(n)=n^(2^r)+2r-1 forr>=1,
    D_(r+1)(N,y)=y^(2^r)+2r.
    Upper: Rr(n)=(2n)^(2^r), D_(r+1)=(2y)^(2^r)+y.
    """
    if not isinstance(call, Call):
        raise ValueError("a typed positive call is required")
    if scheme not in ("exact", "upper"):
        raise ValueError("unknown rank scheme")
    if scheme == "exact":
        if call.kind == "resolve":
            return (RankExpression(0, 0, 0) if call.level == 0 else
                    RankExpression(call.current, call.level, 2 * call.level - 1))
        return RankExpression(call.current, call.level - 1, 2 * call.level - 2)
    if call.kind == "resolve":
        return RankExpression(2 * call.current, call.level, 0)
    return RankExpression(2 * call.current, call.level - 1, call.current)


@dataclass(frozen=True)
class EdgeProof:
    rule: str
    exact_margin_lower_bound: int
    upper_margin_lower_bound: int
    exact_drop_is_one: bool


@dataclass(frozen=True)
class DependencyCheck:
    accepted: bool
    reason: str
    proof: EdgeProof | None = None

    def as_dict(self) -> dict:
        return asdict(self)


def check_dependency(parent: Call, child: Call) -> DependencyCheck:
    """Parent-first checker, using algebraic inequalities without expansion.

    Every positive drain current is allowed, even when below its anchor.
    A changed anchor, a return, or a setup beyond N*N is rejected whether
    or not some unrelated numerical comparison would decrease.
    """
    if not isinstance(parent, Call) or not isinstance(child, Call):
        return DependencyCheck(False, "both endpoints must be typed calls")
    if parent.kind == "resolve":
        if parent.level == 0:
            return DependencyCheck(False, "a base resolver is a dependency leaf")
        n = parent.current
        if child.kind == "resolve":
            if child.level != parent.level - 1 or child.current != n:
                return DependencyCheck(False, "inheritance must lower the level and retain its input")
            exact = n * n + 1 if parent.level == 1 else 2
            proof = EdgeProof("inherit", exact, 2 * n * (2 * n - 1), False)
        else:
            if child.level != parent.level or child.anchor != n:
                return DependencyCheck(False, "setup must retain the level and original anchor")
            if child.current > n * n:
                return DependencyCheck(False, "setup violates the quadratic cap")
            proof = EdgeProof("setup", 1, n * n, child.current == n * n)
    elif child.kind == "resolve":
        if child.level != parent.level - 1 or child.current != parent.current:
            return DependencyCheck(False, "a source must lower the level and use the current checkpoint")
        exact = parent.current if parent.level == 1 else 1
        proof = EdgeProof("source", exact, parent.current,
                          parent.level > 1 or parent.current == 1)
    else:
        if child.level != parent.level or child.anchor != parent.anchor or child.current >= parent.current:
            return DependencyCheck(False, "continuation must retain level/anchor and strictly lower current")
        gap = parent.current - child.current
        proof = EdgeProof("continue", gap, 3 * gap, parent.level == 1 and gap == 1)
    return DependencyCheck(True, "the typed edge and both symbolic strict decreases are verified", proof)


def verify_integer_edge(parent: Call, child: Call, scheme: str = "exact",
                        max_bits: int = 1_000_000) -> bool:
    """Independent numeric regression for an edge already checked symbolically."""
    checked = check_dependency(parent, child)
    if not checked.accepted:
        return False
    before = rank(parent, scheme).materialize(max_bits)
    after = rank(child, scheme).materialize(max_bits)
    margin = (checked.proof.exact_margin_lower_bound if scheme == "exact"
              else checked.proof.upper_margin_lower_bound)
    if before - after < margin:
        return False
    if scheme == "exact" and ((before - after == 1) != checked.proof.exact_drop_is_one):
        return False
    return True


def phase_quadratic_bound(n: int) -> dict:
    """Check every post-even phase checkpoint, including a clipped setup.

    This is an independent paper/integer proof boundary; the internal
    formal rank theorem does not itself formalize this Collatz inclusion.
    """
    if type(n) is not int or n < 3 or n % 2 == 0:
        raise ValueError("an actual odd-phase start must be odd and at least three")
    phase = maximal_odd_even_phase(n)
    h = phase.odd_run
    a = (n + 1) >> h
    odd_value = 3 ** h * a - 1
    checkpoints = [odd_value >> j for j in range(1, phase.even_run + 1)]
    crossing = next((j for j, value in enumerate(checkpoints, 1) if value < n), None)
    clipped = checkpoints[crossing - 1] if crossing is not None else phase.endpoint
    facts = {
        "input_decomposition": (1 << h) * a == n + 1,
        "positive_odd_coefficient": a >= 1 and a % 2 == 1,
        "at_least_one_even_step": phase.even_run >= 1,
        "halving_bound": 2 * phase.endpoint <= odd_value,
        "odd_value_below_square": odd_value < (n + 1) ** 2,
        "square_comparison": (n + 1) ** 2 <= 2 * n * n,
        "positive_endpoint": phase.endpoint >= 1,
        "strict_quadratic_bound": phase.endpoint < n * n,
        "every_post_even_checkpoint_bounded": all(1 <= y < n * n for y in checkpoints),
        "clipped_checkpoint_bounded": 1 <= clipped < n * n,
    }
    if not all(facts.values()) or odd_value != phase.odd_run_endpoint:
        raise AssertionError("the actual-phase quadratic inclusion proof failed")
    return {"start": n, "odd_run": h, "odd_coefficient": a,
            "even_run": phase.even_run, "endpoint": phase.endpoint,
            "post_even_checkpoints": checkpoints, "clipped_setup_checkpoint": clipped,
            "clipped_prefix_steps": h + (crossing if crossing is not None else phase.even_run),
            "quadratic_cap": n * n, "facts": facts,
            "would_require_a_continuing_drain": clipped >= n}


def actual_phase_setup(level: int, n: int) -> dict:
    """Embed the actual clipped checkpoint, even when it already closes the target."""
    if type(level) is not int or level < 1:
        raise ValueError("a setup level must be positive")
    proof = phase_quadratic_bound(n)
    parent = Call("resolve", level, n)
    child = Call("drain", level, proof["clipped_setup_checkpoint"], n)
    checked = check_dependency(parent, child)
    if not checked.accepted:
        raise AssertionError("a proved actual phase was not an allowed bounded setup")
    return {"phase": proof, "parent": asdict(parent), "child": asdict(child),
            "edge_check": checked.as_dict(),
            "parent_exact_rank": rank(parent).as_dict(),
            "child_exact_rank": rank(child).as_dict()}
