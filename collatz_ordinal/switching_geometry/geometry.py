"""Exact affine valuation transfer and an unbounded original-target reset."""
from __future__ import annotations

from collatz_ordinal.arithmetic.certificates import affine_word, shortcut
from collatz_ordinal.obligations.pumps import ExpandingBlock
from .polynomial_barrier import valuation_two


def describe_switch(source_word: str, target_word: str, n: int,
                    bridge: str = "") -> dict:
    """Transfer defect valuations through an actual finite bridge.

    The source block need not currently be compatible: this interface also
    describes a point just after its maximal repetition has finished.
    Both source and target blocks must be expanding.
    """
    source = ExpandingBlock.from_word(source_word)
    target = ExpandingBlock.from_word(target_word)
    source_defect = source.defect(n)
    bridge_data = affine_word(bridge)
    multiplier, denominator = 3 ** bridge_data.odd_steps, 1 << bridge_data.steps
    endpoint = n
    for symbol in bridge:
        if endpoint <= 1 or endpoint % 2 != int(symbol):
            raise ValueError("bridge is not an actual stopped parity segment")
        endpoint = shortcut(endpoint)
    if endpoint <= 1:
        raise ValueError("bridge already terminates; no new nonterminal obligation")
    target_defect = target.defect(endpoint)
    constant = (source.delta * (target.delta * bridge_data.offset + denominator * target.offset)
                - target.delta * multiplier * source.offset)
    assert (source.delta * denominator * target_defect ==
            target.delta * multiplier * source_defect + constant)
    before, after = valuation_two(source_defect), valuation_two(target_defect)
    if constant == 0:
        regime, constant_valuation = "coincident transported centres", None
        prediction = before - bridge_data.steps
        resonant_lower_bound = None
    else:
        constant_valuation = valuation_two(constant)
        if before != constant_valuation:
            regime = "nonresonant"
            prediction = min(before, constant_valuation) - bridge_data.steps
            resonant_lower_bound = None
        else:
            regime, prediction = "resonant", None
            resonant_lower_bound = before + 1 - bridge_data.steps
            assert after >= resonant_lower_bound
    if prediction is not None:
        assert prediction == after
    return {
        "source_word": source_word, "target_word": target_word, "bridge": bridge,
        "start": n, "endpoint": endpoint, "constant": constant,
        "constant_valuation": constant_valuation,
        "source_valuation": before, "target_valuation": after,
        "regime": regime, "predicted_valuation": prediction,
        "resonant_lower_bound": resonant_lower_bound,
    }


def unbounded_reset(j: int) -> dict:
    """Budget 2 resets to 6j-1 before any descent below the original start."""
    if type(j) is not int or j < 1:
        raise ValueError("j must be a positive integer")
    numerator = (1 << (6 * j + 2)) - 13
    start, remainder = divmod(numerator, 9)
    assert remainder == 0
    path = [start]
    for symbol in "110":
        assert path[-1] > 1 and path[-1] % 2 == int(symbol)
        path.append(shortcut(path[-1]))
    endpoint = (1 << (6 * j - 1)) - 1
    assert path[-1] == endpoint
    assert all(value > start for value in path[1:])
    assert valuation_two(start + 1) == 2
    assert valuation_two(path[2]) == 1
    assert valuation_two(endpoint + 1) == 6 * j - 1
    assert valuation_two(start + 5) == 5
    return {
        "parameter_j": j, "start": start, "endpoint": endpoint,
        "path": path, "initial_odd_budget": 2,
        "following_even_budget": 1, "reset_odd_budget": 6 * j - 1,
        "initial_110_budget": 1, "original_target_still_unresolved": True,
        "switch_geometry": describe_switch("1", "1", path[2], "0"),
    }
