"""Concrete maps used by the semantic quotient and ordinal lifting theorems.

No universal Collatz rank is supplied or assumed. lift_rank takes an explicit
candidate arithmetic rank; its descent theorem is conditional on that rank
already decreasing for the arithmetic map on the stated domain.
"""
from collections.abc import Callable
from collatz_ordinal.ordinals.polynomial import CantorPolynomial
from collatz_ordinal.rewriting.rules import (
    Rewrite, admin_potential, canonical_block, decode, encode_binary,
    normalize_admin, shortcut,
)


def arithmetic_cost(n: int) -> int:
    """Exact binary-to-binary rewrite cost of one nonterminal shortcut step."""
    if type(n) is not int or n <= 1:
        raise ValueError("one arithmetic step requires n>1")
    return n.bit_length() if n % 2 else 1


def binary_macrostep(n: int) -> tuple[str, tuple[Rewrite, ...]]:
    if type(n) is not int or n <= 1:
        raise ValueError("1 is terminal; no arithmetic macrostep exists there")
    middle, first_trace = canonical_block(encode_binary(n))
    final, last_trace = normalize_admin(middle)
    trace = first_trace + last_trace
    if final != encode_binary(shortcut(n)):
        raise AssertionError("semantic quotient macrostep failed")
    if len(trace) != arithmetic_cost(n):
        raise AssertionError("exact macrostep cost failed")
    return final, trace


def lift_rank(
    word: str,
    arithmetic_rank: Callable[[int], CantorPolynomial],
) -> CantorPolynomial:
    """Evaluate omega*rho(decode(word))+A(word), for finite CNF polynomials.

    The coefficient shift implements LEFT multiplication by omega.
    This evaluator is total whenever the supplied arithmetic_rank is total;
    the evaluator does not itself certify that rho decreases arithmetically.
    """
    rho = arithmetic_rank(decode(word))
    if not isinstance(rho, CantorPolynomial):
        raise TypeError("arithmetic_rank must return a CantorPolynomial")
    return CantorPolynomial((admin_potential(word),) + rho.coefficients)


def restrict_rank(
    n: int,
    rewrite_rank: Callable[[str], CantorPolynomial],
) -> CantorPolynomial:
    """Restrict any proposed rewrite rank to the unique binary section."""
    return rewrite_rank(encode_binary(n))
