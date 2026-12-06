"""Choose the first strict target crossing without an orbit search.

For an even run starting at x>=N, j=(x//N).bit_length() is the first
integer with x/2**j<N. It is an actual crossing precisely when j<=v2(x).
The full maximal-run guard is retained separately from the used word.
This module is independent of the frozen hierarchy's replay routine.
"""
from dataclasses import asdict, dataclass

from collatz_ordinal.arithmetic.certificates import (
    Certificate, check_certificate, make_certificate,
)


def _positive(value: int, name: str) -> None:
    if type(value) is not int or value < 1:
        raise ValueError(name + ' must be a positive integer')


def valuation_two(value: int) -> int:
    _positive(value, 'valuation argument')
    return (value & -value).bit_length() - 1


@dataclass(frozen=True)
class EvenClip:
    start: int
    target: int
    maximal_even_steps: int
    threshold_steps: int
    used_steps: int
    endpoint: int
    full_endpoint: int
    crossed: bool
    guard_depth: int

    @property
    def word(self) -> str:
        return '0' * self.used_steps

    def as_dict(self) -> dict:
        return asdict(self)


@dataclass(frozen=True)
class PhaseClip:
    start: int
    target: int
    odd_steps: int
    odd_cofactor: int
    odd_endpoint: int
    even: EvenClip

    @property
    def crossed(self) -> bool:
        return self.even.crossed

    @property
    def endpoint(self) -> int:
        return self.even.endpoint

    @property
    def used_steps(self) -> int:
        return self.odd_steps + self.even.used_steps

    @property
    def full_steps(self) -> int:
        return self.odd_steps + self.even.maximal_even_steps

    @property
    def guard_depth(self) -> int:
        return self.full_steps + 1

    @property
    def word(self) -> str:
        return '1' * self.odd_steps + self.even.word

    def as_dict(self) -> dict:
        result = asdict(self)
        result.update({'crossed': self.crossed, 'endpoint': self.endpoint,
                       'used_steps': self.used_steps, 'full_steps': self.full_steps,
                       'guard_depth': self.guard_depth})
        return result


def clip_even_run(start: int, target: int) -> EvenClip:
    _positive(start, 'start')
    _positive(target, 'target')
    if start % 2 or start < target:
        raise ValueError('require an even start at or above the retained target')
    maximum = valuation_two(start)
    threshold = (start // target).bit_length()
    used = min(maximum, threshold)
    return EvenClip(start, target, maximum, threshold, used, start >> used,
                    start >> maximum, threshold <= maximum, maximum + 1)


def clip_odd_even_phase(start: int, target: int | None = None) -> PhaseClip:
    _positive(start, 'start')
    target = start if target is None else target
    _positive(target, 'target')
    if start <= 1 or start % 2 == 0 or target > start:
        raise ValueError('require an odd nonterminal start at or above the target')
    odd_steps = valuation_two(start + 1)
    odd_cofactor = (start + 1) >> odd_steps
    odd_endpoint = 3 ** odd_steps * odd_cofactor - 1
    even = clip_even_run(odd_endpoint, target)
    return PhaseClip(start, target, odd_steps, odd_cofactor, odd_endpoint, even)


def check_even_clip(record: EvenClip, expected_target: int | None = None) -> bool:
    """Check the two integer boundary inequalities and full maximality guard."""
    if not isinstance(record, EvenClip):
        return False
    ints = (record.start, record.target, record.maximal_even_steps,
            record.threshold_steps, record.used_steps, record.endpoint,
            record.full_endpoint, record.guard_depth)
    if any(type(value) is not int or value < 1 for value in ints):
        return False
    if type(record.crossed) is not bool or record.start < record.target or record.start % 2:
        return False
    if expected_target is not None and (type(expected_target) is not int
                                        or expected_target < 1 or record.target != expected_target):
        return False
    b, j, x, n = record.maximal_even_steps, record.threshold_steps, record.start, record.target
    if record.full_endpoint % 2 != 1 or (record.full_endpoint << b) != x:
        return False
    if not n * (1 << (j - 1)) <= x < n * (1 << j):
        return False
    crossed = j <= b
    used = j if crossed else b
    return (record.crossed == crossed and record.used_steps == used
            and record.endpoint << used == x and record.guard_depth == b + 1
            and (record.endpoint < n) == crossed)


def check_phase_clip(record: PhaseClip, expected_target: int | None = None) -> bool:
    if not isinstance(record, PhaseClip):
        return False
    ints = (record.start, record.target, record.odd_steps, record.odd_cofactor, record.odd_endpoint)
    if any(type(value) is not int or value < 1 for value in ints):
        return False
    n, h, a = record.start, record.odd_steps, record.odd_cofactor
    if n <= 1 or n % 2 == 0 or record.target > n or a % 2 == 0:
        return False
    if n + 1 != a << h or record.odd_endpoint != 3 ** h * a - 1:
        return False
    if not check_even_clip(record.even, record.target):
        return False
    if expected_target is not None and (type(expected_target) is not int
                                        or expected_target < 1 or record.target != expected_target):
        return False
    return record.even.start == record.odd_endpoint


def original_phase_certificate(start: int) -> Certificate | None:
    """Certify a successful phase at its own input, retaining full-run guards.

    Minimal crossing is asserted at the represented input. The lifted
    cylinder guarantees descent and the same full phase, without asserting
    that every lift has the same first-crossing index.
    """
    clipped = clip_odd_even_phase(start)
    if not clipped.crossed:
        return None
    depth = max(start.bit_length(), clipped.guard_depth)
    certificate = make_certificate(depth, start, clipped.word)
    if not check_certificate(certificate).accepted:
        raise AssertionError('the clipped original-target certificate failed checking')
    return certificate
