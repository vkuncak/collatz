"""Certificate-guided mixed-base dynamics with an explicit omega^3 ranking.

This machine stops either at 1 or at an exposed certificate-coverage gap.
It does not search an unbounded orbit, assume coverage, or prove Collatz.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable

from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, check_certificate, select_known_certificate,
)
from collatz_ordinal.ordinals.polynomial import CantorPolynomial
from collatz_ordinal.rewriting.rules import (
    Rewrite, admin_potential, decode, encode_binary, rewrites,
)


@dataclass(frozen=True)
class State:
    anchor: int
    remaining: int
    word: str
    certificate: Certificate

    @property
    def rank(self) -> CantorPolynomial:
        return CantorPolynomial((admin_potential(self.word), self.remaining, self.anchor))


def validate(state: State) -> None:
    """Check all semantic invariants using a finite affine prefix calculation."""
    if type(state.anchor) is not int or state.anchor <= 1:
        raise ValueError("an active certificate anchor must exceed one")
    certificate = state.certificate
    result = check_certificate(certificate)
    if not result.accepted:
        raise ValueError("unaccepted certificate: " + result.reason)
    if state.anchor < certificate.lower_bound:
        raise ValueError("anchor is below the certificate's lower bound")
    if state.anchor % (1 << certificate.depth) != certificate.residue:
        raise ValueError("certificate does not cover anchor")
    if type(state.remaining) is not int or not 0 <= state.remaining <= certificate.steps:
        raise ValueError("invalid number of remaining dynamic steps")
    used = certificate.steps - state.remaining
    prefix = affine_word(certificate.word[:used])
    numerator = 3**prefix.odd_steps * state.anchor + prefix.offset
    denominator = 1 << used
    if numerator % denominator:
        raise ValueError("nonintegral affine prefix")
    if decode(state.word) != numerator // denominator:
        raise ValueError("word does not represent the certified affine prefix")
    if state.remaining == 0 and not decode(state.word) < state.anchor:
        raise ValueError("completed block failed descent below original anchor")


def start(word: str, certificate: Certificate) -> State:
    state = State(decode(word), certificate.steps, word, certificate)
    validate(state)
    return state


def advance(state: State, step: Rewrite) -> State:
    validate(state)
    if decode(state.word) == 1:
        raise ValueError("1 is terminal")
    if step.before != state.word or step not in rewrites(state.word):
        raise ValueError("not a permitted rewrite of this word")
    remaining = state.remaining
    if step.rule.kind != "administrative":
        if remaining == 0:
            raise ValueError("renew the certificate before another dynamic step")
        remaining -= 1
    after = State(state.anchor, remaining, step.after, state.certificate)
    validate(after)
    if not after.rank < state.rank:
        raise AssertionError("ordinal decrease failed")
    return after


def renew(state: State, certificate: Certificate) -> State:
    validate(state)
    if state.remaining != 0:
        raise ValueError("only completed blocks may renew their anchor")
    n = decode(state.word)
    if n == 1:
        raise ValueError("1 is terminal and needs no certificate")
    if not n < state.anchor:
        raise ValueError("endpoint does not descend below the original anchor")
    after = start(state.word, certificate)
    if not after.rank < state.rank:
        raise AssertionError("ordinal renewal decrease failed")
    return after


def run(
    n: int,
    selector: Callable[[int], Certificate | None] = select_known_certificate,
    strategy: str = "leftmost",
    max_events: int = 100000,
    initial_word: str | None = None,
) -> dict:
    """Run a partial certificate selector with an explicit experiment cutoff.

    None means coverage_gap, never success. max_events bounds only this
    executable experiment; the conditional mathematical theorem has no fixed
    depth restriction. An accepted successor certificate is checked again.
    """
    if type(n) is not int or n < 1:
        raise ValueError("positive integer input required")
    if strategy not in ("leftmost", "rightmost"):
        raise ValueError("unknown strategy")
    if type(max_events) is not int or max_events < 0:
        raise ValueError("max_events must be a nonnegative integer")
    word = encode_binary(n) if initial_word is None else initial_word
    if decode(word) != n:
        raise ValueError("initial word has a different decoded integer")
    if n == 1:
        return {"start": n, "status": "reached_one", "endpoint": 1, "trace": []}
    certificate = selector(n)
    if certificate is None:
        return {"start": n, "status": "coverage_gap", "endpoint": n, "trace": []}
    state = start(word, certificate)
    trace = []
    for _ in range(max_events):
        current = decode(state.word)
        if current == 1:
            return {"start": n, "status": "reached_one", "endpoint": 1, "trace": trace}
        if state.remaining == 0:
            certificate = selector(current)
            if certificate is None:
                return {"start": n, "status": "coverage_gap", "endpoint": current, "trace": trace}
            after = renew(state, certificate)
            rule_name = "certificate renewal"
        else:
            choices = rewrites(state.word)
            if not choices:
                raise AssertionError("nonterminal canonical word has no rewrite")
            step = choices[0] if strategy == "leftmost" else choices[-1]
            after = advance(state, step)
            rule_name = step.rule.name
        trace.append({
            "rule": rule_name,
            "before": state.word,
            "after": after.word,
            "decoded_before": current,
            "decoded_after": decode(after.word),
            "rank_before": str(state.rank),
            "rank_after": str(after.rank),
            "coefficients_before": state.rank.coefficients,
            "coefficients_after": after.rank.coefficients,
        })
        state = after
    status = "reached_one" if decode(state.word) == 1 else "event_limit"
    return {"start": n, "status": status, "endpoint": decode(state.word), "trace": trace}


if __name__ == "__main__":
    import json
    from pathlib import Path
    from collatz_ordinal.arithmetic.certificates import certify_input

    known = [run(n) for n in (1, 2, 3, 7, 15, 23, 27, 95)]
    # Bounded witness search is explicitly separate from the no-search family
    # selector. It is an experiment, not an independent coverage theorem.
    witnessed = run(27, selector=lambda n: certify_input(n, 1000))
    report = {
        "scope": "partial selectors; no claim of universal coverage",
        "known_selector_examples": known,
        "bounded_search_27": witnessed,
    }
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({
        "known": [{k: v for k, v in row.items() if k != "trace"} for row in known],
        "bounded_search_27": {k: v for k, v in witnessed.items() if k != "trace"},
        "trace_file": str(path),
    }, indent=2))
