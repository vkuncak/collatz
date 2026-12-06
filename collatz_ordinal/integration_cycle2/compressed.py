"""Exact finite work potential, omega-squared lifting, and natural flattening.

All computations are bounded by an explicit certificate or a finite input
interval. A supplied selector must be a fixed, independently total function.
No function in this module searches an unbounded Collatz trajectory.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Callable

from collatz_ordinal.arithmetic.certificates import (
    Certificate, check_certificate, select_known_certificate, shortcut,
)
from collatz_ordinal.integration.checkpoint import State, advance, renew, start, validate
from collatz_ordinal.ordinals.polynomial import CantorPolynomial
from collatz_ordinal.rewriting.rules import admin_potential, decode, encode_binary, rewrites

Selector = Callable[[int], Certificate | None]


def arithmetic_step_cost(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    return n.bit_length() if n & 1 else 1


@lru_cache(maxsize=16384, typed=True)
def bounded_suffix_cost(n: int, remaining: int) -> int:
    """Arithmetic rewrite+normalization budget, stopped at 1 or the given bound.

    This does not assert that the bound suffices for either descent or
    termination. It computes at most `remaining` shortcut iterations.
    """
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    if type(remaining) is not int or remaining < 0:
        raise ValueError("remaining must be a nonnegative integer")
    cost = 0
    for _ in range(remaining):
        if n == 1:
            break
        cost += arithmetic_step_cost(n)
        n = shortcut(n)
    return cost


def work(state: State) -> int:
    """An exact unit-decrease potential within a certified block."""
    validate(state)
    return admin_potential(state.word) + bounded_suffix_cost(decode(state.word), state.remaining)


def small_ordinal_rank(state: State) -> CantorPolynomial:
    """omega*anchor + work, below omega squared."""
    return CantorPolynomial((work(state), state.anchor))


class NaturalRanker:
    """Flatten the rank for one fixed deterministic, total partial selector.

    The selector may return None, exposing a coverage gap. This construction
    does not show it always returns a certificate. Initial evaluation at a
    large anchor can be expensive: it explicitly examines all smaller starts.
    """

    def __init__(self, selector: Selector = select_known_certificate):
        self.selector = selector
        self.certificates: dict[int, Certificate | None] = {}
        self.budgets: dict[int, int] = {}
        # bases[a-2] = sum_{2 <= m < a} (B(m)+1).
        self.bases = [0]

    def certificate(self, n: int) -> Certificate | None:
        if type(n) is not int or n < 2:
            raise ValueError("an active selector input must be an integer above one")
        if n not in self.certificates:
            certificate = self.selector(n)
            if certificate is not None:
                checked = check_certificate(certificate)
                if not checked.accepted:
                    raise ValueError("selector returned an invalid certificate")
                if n < certificate.lower_bound or n % (1 << certificate.depth) != certificate.residue:
                    raise ValueError("selector returned a certificate for a different input")
            self.certificates[n] = certificate
        return self.certificates[n]

    def budget(self, n: int) -> int:
        if type(n) is not int or n < 2:
            raise ValueError("an active budget input must be an integer above one")
        if n not in self.budgets:
            certificate = self.certificate(n)
            self.budgets[n] = (0 if certificate is None else
                bounded_suffix_cost(n, certificate.steps))
        return self.budgets[n]

    def base(self, anchor: int) -> int:
        if type(anchor) is not int or anchor < 2:
            raise ValueError("active anchor must exceed one")
        while len(self.bases) <= anchor - 2:
            m = len(self.bases) + 1
            self.bases.append(self.bases[-1] + self.budget(m) + 1)
        return self.bases[anchor - 2]

    def rank(self, state: State) -> int:
        if state.certificate != self.certificate(state.anchor):
            raise ValueError("state does not use this fixed selector's certificate")
        return self.base(state.anchor) + work(state)


def audit_run(n: int, selector: Selector = select_known_certificate,
              strategy: str = "leftmost", initial_word: str | None = None,
              max_events: int = 100000) -> dict:
    """Check all three rankings along one bounded, certificate-guided run."""
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    if strategy not in ("leftmost", "rightmost"):
        raise ValueError("unknown strategy")
    if type(max_events) is not int or max_events < 0:
        raise ValueError("max_events must be nonnegative")
    word = encode_binary(n) if initial_word is None else initial_word
    if decode(word) != n:
        raise ValueError("initial word represents a different number")
    ranker = NaturalRanker(selector)
    trace = []

    def result(status, endpoint):
        return {"start": n, "status": status, "endpoint": endpoint, "trace": trace}

    if n == 1:
        return result("reached_one", 1)
    certificate = ranker.certificate(n)
    if certificate is None:
        return result("coverage_gap", n)
    state = start(word, certificate)
    for _ in range(max_events):
        current = decode(state.word)
        if current == 1:
            return result("reached_one", 1)
        before_work = work(state)
        before_natural = ranker.rank(state)
        before_ordinal = small_ordinal_rank(state)
        if state.remaining == 0:
            certificate = ranker.certificate(current)
            if certificate is None:
                return result("coverage_gap", current)
            after = renew(state, certificate)
            name = "certificate renewal"
            # Renewal retains the word, so its administrative potential
            # cancels exactly; only the newly supplied arithmetic work is added.
            if work(after) - before_work != ranker.budget(after.anchor):
                raise AssertionError("exact renewal work budget violated")
        else:
            choices = rewrites(state.word)
            if not choices:
                raise AssertionError("a nonterminal canonical word has no rewrite")
            chosen = choices[0] if strategy == "leftmost" else choices[-1]
            name = chosen.rule.name
            after = advance(state, chosen)
            if work(after) != before_work - 1:
                raise AssertionError("within-block exact work decrease failed")
        after_ordinal = small_ordinal_rank(after)
        after_natural = ranker.rank(after)
        if not after_ordinal < before_ordinal or not after_natural < before_natural:
            raise AssertionError("compressed ranking did not decrease")
        trace.append({
            "rule": name,
            "before": state.word, "after": after.word,
            "anchor_before": state.anchor, "anchor_after": after.anchor,
            "remaining_before": state.remaining, "remaining_after": after.remaining,
            "work_before": before_work, "work_after": work(after),
            "ordinal_before": str(before_ordinal), "ordinal_after": str(after_ordinal),
            "natural_before": before_natural, "natural_after": after_natural,
        })
        state = after
    return result("reached_one" if decode(state.word) == 1 else "event_limit", decode(state.word))
