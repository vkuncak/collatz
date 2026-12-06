"""Three explicit models; the formal-cycle-six graph is the unrestricted one.

All currents and anchors are positive. The original formal relation does
NOT impose anchor<=current or anchor<=next. A setup cap restricts only
setup edges, leaving the same carrier and every drain continuation intact.
"""
from dataclasses import dataclass
from functools import lru_cache
from typing import Callable

from collatz_ordinal.ordinals.polynomial import CantorPolynomial


@dataclass(frozen=True)
class Call:
    kind: str
    level: int
    current: int
    anchor: int | None = None

    def __post_init__(self):
        if self.kind not in ('resolve', 'drain'):
            raise ValueError('unknown call kind')
        if type(self.level) is not int or self.level < (1 if self.kind == 'drain' else 0):
            raise ValueError('invalid call level')
        if type(self.current) is not int or self.current < 1:
            raise ValueError('current must be positive')
        if self.kind == 'resolve':
            if self.anchor is not None:
                raise ValueError('a resolver has no separate anchor')
        elif type(self.anchor) is not int or self.anchor < 1:
            raise ValueError('a drain anchor must be positive')


def valid_in_model(call: Call, anchor_clipped: bool = False) -> bool:
    if not isinstance(call, Call):
        return False
    if not anchor_clipped:
        return True
    if call.kind == 'resolve':
        return call.current >= 2
    return call.anchor >= 2 and call.current >= call.anchor


def dependency(child: Call, parent: Call,
               setup_cap: Callable[[int], int] | None = None,
               anchor_clipped: bool = False) -> bool:
    """Child-first orientation, matching formal_cycle6/CollatzTypedCalls.lean."""
    if not valid_in_model(child, anchor_clipped) or not valid_in_model(parent, anchor_clipped):
        return False
    if parent.kind == 'resolve':
        if parent.level == 0:
            return False
        if child.kind == 'resolve':
            return child.level == parent.level - 1 and child.current == parent.current
        return (child.level == parent.level and child.anchor == parent.current
                and (setup_cap is None or child.current <= setup_cap(parent.current)))
    if child.kind == 'resolve':
        return child.level == parent.level - 1 and child.current == parent.current
    return (child.level == parent.level and child.anchor == parent.anchor
            and child.current < parent.current)


def exact_unbounded_rank(call: Call, anchor_clipped: bool = False) -> CantorPolynomial:
    if not valid_in_model(call, anchor_clipped):
        raise ValueError('call is outside the specified carrier')
    if call.kind == 'resolve':
        return CantorPolynomial((0, call.level))
    finite = call.current - call.anchor + 1 if anchor_clipped else call.current
    return CantorPolynomial((finite, call.level - 1))


def ordinal_successor(value: CantorPolynomial) -> CantorPolynomial:
    coefficients = list(value.coefficients)
    if not coefficients:
        coefficients.append(1)
    else:
        coefficients[0] += 1
    return CantorPolynomial(tuple(coefficients))


def drain_children(parent: Call, anchor_clipped: bool = False) -> tuple[Call, ...]:
    if parent.kind != 'drain' or not valid_in_model(parent, anchor_clipped):
        raise ValueError('a valid drain is required')
    lower = parent.anchor if anchor_clipped else 1
    source = Call('resolve', parent.level - 1, parent.current)
    return (source,) + tuple(Call('drain', parent.level, value, parent.anchor)
                             for value in range(lower, parent.current))


def cofinal_setup_child(parent: Call, below: CantorPolynomial,
                        anchor_clipped: bool = False) -> Call:
    """A concrete setup child whose successor rank exceeds any given lower rank."""
    rank = exact_unbounded_rank(parent, anchor_clipped)
    if parent.kind != 'resolve' or parent.level == 0 or not below < rank:
        raise ValueError('a positive-level resolver and an ordinal below its rank are required')
    if len(below.coefficients) > 2:
        raise ValueError('the threshold must be below omega squared')
    block = below.coefficients[1] if len(below.coefficients) > 1 else 0
    finite = below.coefficients[0] if below.coefficients else 0
    amount = finite + 1 if block == parent.level - 1 else 1
    current = parent.current + amount - 1 if anchor_clipped else amount
    child = Call('drain', parent.level, current, parent.current)
    if not dependency(child, parent, anchor_clipped=anchor_clipped):
        raise AssertionError('cofinal witness is not an admitted setup edge')
    if not below < ordinal_successor(exact_unbounded_rank(child, anchor_clipped)):
        raise AssertionError('setup witness failed cofinality')
    return child


def iterate_cap(cap: Callable[[int], int], value: int, count: int) -> int:
    if type(value) is not int or value < 1 or type(count) is not int or count < 0:
        raise ValueError('positive seed and nonnegative iteration count required')
    for _ in range(count):
        next_value = cap(value)
        if type(next_value) is not int or next_value < 1:
            raise ValueError('cap must return positive integers')
        value = next_value
    return value


def exact_capped_rank(call: Call, cap: Callable[[int], int]) -> int:
    """Exact under the proved assumption that cap is strictly increasing.

    This evaluates ordinary integers and is intended for finite checks.
    The companion bounded_call_ranks module retains large powers symbolically.
    """
    if call.kind == 'resolve':
        if call.level == 0:
            return 0
        return iterate_cap(cap, call.current, call.level) + 2 * call.level - 1
    if call.level == 1:
        return call.current
    r = call.level - 1
    return iterate_cap(cap, call.current, r) + 2 * r


def capped_children(parent: Call, cap: Callable[[int], int]) -> tuple[Call, ...]:
    if parent.kind == 'drain':
        return drain_children(parent)
    if parent.level == 0:
        return ()
    bound = cap(parent.current)
    if type(bound) is not int or bound < 1:
        raise ValueError('cap must return a positive integer')
    inherit = Call('resolve', parent.level - 1, parent.current)
    return (inherit,) + tuple(Call('drain', parent.level, value, parent.current)
                              for value in range(1, bound + 1))


def finite_successor_oracle(cap: Callable[[int], int]):
    """Direct max-child recursion for small independently bounded checks.

    This oracle does not use the claimed closed rank. Its recursive calls
    lower (level,kind,current) in the already proved abstract relation.
    It is deliberately for small finite tests, not astronomical rank values.
    """
    @lru_cache(maxsize=None)
    def height(parent: Call):
        children = capped_children(parent, cap)
        return max((height(child) + 1 for child in children), default=0)
    return height


def maximal_capped_path(parent: Call, cap: Callable[[int], int]) -> tuple[Call, ...]:
    """Attain the exact rank by maximal setups, immediate sources, then countdown.

    Intended for small finite witnesses. The general proof uses the same
    path with its bottom countdown represented by its finite length.
    """
    path = [parent]
    current = parent
    while current.kind != 'resolve' or current.level != 0:
        if current.kind == 'resolve':
            child = Call('drain', current.level, cap(current.current), current.current)
        elif current.level > 1:
            child = Call('resolve', current.level - 1, current.current)
        elif current.current > 1:
            child = Call('drain', 1, current.current - 1, current.anchor)
        else:
            child = Call('resolve', 0, 1)
        if not dependency(child, current, setup_cap=cap):
            raise AssertionError('maximal-path description used an invalid edge')
        path.append(child)
        current = child
    return tuple(path)
