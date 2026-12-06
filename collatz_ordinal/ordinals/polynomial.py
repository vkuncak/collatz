"""Finite Cantor polynomials below omega**omega.

The representation and comparison are executable; their interpretation as
ordinals and the exact unbounded-copy rank are proved in RESULTS.md.
No stopping-time oracle is used by this module.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import total_ordering


@total_ordering
@dataclass(frozen=True)
class CantorPolynomial:
    """coefficients[k] is the coefficient of omega**k (low degree first)."""

    coefficients: tuple[int, ...]

    def __post_init__(self) -> None:
        if any(type(x) is not int or x < 0 for x in self.coefficients):
            raise ValueError("coefficients must be nonnegative integers")
        trimmed = list(self.coefficients)
        while trimmed and trimmed[-1] == 0:
            trimmed.pop()
        object.__setattr__(self, "coefficients", tuple(trimmed))

    def __lt__(self, other: CantorPolynomial) -> bool:
        if not isinstance(other, CantorPolynomial):
            return NotImplemented
        if len(self.coefficients) != len(other.coefficients):
            return len(self.coefficients) < len(other.coefficients)
        return self.coefficients[::-1] < other.coefficients[::-1]

    def __str__(self) -> str:
        terms = []
        for degree in range(len(self.coefficients) - 1, -1, -1):
            coefficient = self.coefficients[degree]
            if not coefficient:
                continue
            if degree == 0:
                terms.append(str(coefficient))
            else:
                base = "omega" if degree == 1 else f"omega^{degree}"
                terms.append(base if coefficient == 1 else f"{base}*{coefficient}")
        return " + ".join(terms) or "0"


def pending_rank(ranks: tuple[int, ...]) -> CantorPolynomial:
    """Interpret a finite multiset of supplied natural countdown ranks."""
    if any(type(k) is not int or k < 0 for k in ranks):
        raise ValueError("pending ranks must be nonnegative integers")
    coefficients = [0] * (max(ranks, default=-1) + 1)
    for k in ranks:
        coefficients[k] += 1
    return CantorPolynomial(tuple(coefficients))


def copy_move(ranks: tuple[int, ...], index: int, copies: int) -> tuple[int, ...]:
    """Erase rank zero; replace rank k>0 by finitely many rank k-1 entries."""
    pending_rank(ranks)
    if type(copies) is not int or copies < 0:
        raise ValueError("copies must be a nonnegative integer")
    if type(index) is not int or not 0 <= index < len(ranks):
        raise ValueError("invalid occurrence index")
    k = ranks[index]
    if k == 0 and copies != 0:
        raise ValueError("rank-zero occurrences may only be erased")
    return ranks[:index] + ranks[index + 1:] + (k - 1,) * copies


def bounded_copy_rank(ranks: tuple[int, ...], cap: int) -> int:
    """Exact natural derivation rank when each replacement has at most cap copies."""
    pending_rank(ranks)
    if type(cap) is not int or cap < 0:
        raise ValueError("cap must be a nonnegative integer")
    weights = [1]
    for _ in range(max(ranks, default=0)):
        weights.append(1 + cap * weights[-1])
    return sum(weights[k] for k in ranks)
