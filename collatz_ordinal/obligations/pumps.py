"""Exactly collapse consecutive copies of one expanding parity block.

This proves local finite progress. No claim about arbitrary switching
between different blocks, global descent, or Collatz termination is made.
"""
from __future__ import annotations

from dataclasses import dataclass, asdict

from collatz_ordinal.arithmetic.certificates import affine_word


def valuation_two(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError("valuation requires a positive integer")
    return (n & -n).bit_length() - 1


@dataclass(frozen=True)
class ExpandingBlock:
    word: str
    length: int
    multiplier: int
    denominator: int
    offset: int
    delta: int
    residue: int

    @classmethod
    def from_word(cls, word: str) -> "ExpandingBlock":
        affine = affine_word(word)
        if affine.steps == 0:
            raise ValueError("a block must be nonempty")
        multiplier, denominator = 3 ** affine.odd_steps, 1 << affine.steps
        if multiplier <= denominator:
            raise ValueError("the block must have strictly expanding slope")
        return cls(word, affine.steps, multiplier, denominator, affine.offset,
                   multiplier - denominator, affine.residue)

    def defect(self, n: int) -> int:
        if type(n) is not int or n < 2:
            raise ValueError("stopped local progress starts at an integer above one")
        return self.delta * n + self.offset

    def compatible(self, n: int) -> bool:
        return self.defect(n) % self.denominator == 0

    def rank(self, n: int) -> int:
        """Exact number of consecutive complete copies available at n."""
        return valuation_two(self.defect(n)) // self.length

    def step(self, n: int) -> int:
        if not self.compatible(n):
            raise ValueError("input does not have this parity block")
        numerator = self.multiplier * n + self.offset
        value, remainder = divmod(numerator, self.denominator)
        if remainder:
            raise AssertionError("compatibility/integrality invariant failed")
        if not value > n:
            raise AssertionError("expanding block failed to increase its input")
        if self.rank(value) != self.rank(n) - 1:
            raise AssertionError("local valuation rank failed")
        return value


@dataclass(frozen=True)
class Collapse:
    word: str
    start: int
    repeats: int
    shortcut_steps: int
    endpoint: int
    defect_before: int
    defect_after: int
    valuation_before: int
    valuation_after: int

    def as_dict(self) -> dict:
        return asdict(self)


def collapse(word: str, n: int) -> Collapse:
    block = ExpandingBlock.from_word(word)
    defect = block.defect(n)
    valuation = valuation_two(defect)
    repeats = valuation // block.length
    divisor = block.denominator ** repeats
    scaled, remainder = divmod(defect, divisor)
    if remainder:
        raise AssertionError("proved valuation divisibility failed")
    numerator = block.multiplier ** repeats * scaled - block.offset
    endpoint, remainder = divmod(numerator, block.delta)
    if remainder:
        raise AssertionError("closed endpoint formula is nonintegral")
    after = block.defect(endpoint)
    remaining_valuation = valuation_two(after)
    if remaining_valuation != valuation - repeats * block.length:
        raise AssertionError("closed valuation identity failed")
    if block.compatible(endpoint):
        raise AssertionError("maximal repetition did not exit the block")
    return Collapse(word, n, repeats, repeats * block.length, endpoint,
                    defect, after, valuation, remaining_valuation)


def local_features(n: int) -> tuple[int, int, int]:
    """A deliberately insufficient global feature tuple, retained as a control."""
    return (ExpandingBlock.from_word("1").rank(n),
            ExpandingBlock.from_word("110").rank(n), n.bit_length())
