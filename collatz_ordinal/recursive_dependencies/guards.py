"""Symbolic preimages of guarded dyadic source classes.

No orbit search is used. A derived guard can exclude a failing small input;
required_input, when supplied, prevents presenting that refinement as a
certificate for the excluded original input.
"""
from dataclasses import dataclass
from typing import Iterable
from collatz_ordinal.arithmetic.certificates import (
    Certificate, affine_word, check_certificate, make_certificate, least_representative,
)


@dataclass(frozen=True)
class DyadicGuard:
    depth: int
    residue: int
    lower_bound: int = 1

    def __post_init__(self):
        if any(type(v) is not int for v in (self.depth, self.residue, self.lower_bound)):
            raise ValueError('guard fields must be integers')
        if self.depth < 0 or self.lower_bound < 1 or not 0 <= self.residue < (1 << self.depth):
            raise ValueError('invalid normalized positive dyadic guard')

    def contains(self, n: int) -> bool:
        return type(n) is int and n >= self.lower_bound and n % (1 << self.depth) == self.residue

    @property
    def least(self) -> int:
        return least_representative(self.residue, self.depth, self.lower_bound)

    def as_dict(self):
        return {'depth': self.depth, 'residue': self.residue,
                'lower_bound': self.lower_bound, 'least': self.least}


def certificate_guard(certificate: Certificate) -> DyadicGuard:
    checked = check_certificate(certificate)
    if not checked.accepted:
        raise ValueError('source certificate is not accepted: ' + checked.reason)
    return DyadicGuard(certificate.depth, certificate.residue, certificate.lower_bound)


def intersect(first: DyadicGuard, second: DyadicGuard) -> DyadicGuard:
    small_modulus = 1 << min(first.depth, second.depth)
    if first.residue % small_modulus != second.residue % small_modulus:
        raise ValueError('incompatible dyadic guards have empty intersection')
    finer = first if first.depth >= second.depth else second
    return DyadicGuard(finer.depth, finer.residue, max(first.lower_bound, second.lower_bound))


def pullback(prefix: str, target: DyadicGuard) -> DyadicGuard:
    """Exact positive preimage through the indicated parity prefix.

    Returned inputs are precisely those having `prefix` as orbit parities
    and whose endpoint satisfies target. Algebra uses unrestricted iterates;
    an earlier stopped arrival at1 independently settles termination.
    """
    affine = affine_word(prefix)
    a, b, d = 3 ** affine.odd_steps, affine.offset, 1 << affine.steps
    depth = affine.steps + target.depth
    modulus = 1 << depth
    residue = (pow(a, -1, modulus) * (d * target.residue - b)) % modulus
    threshold = (d * target.lower_bound - b + a - 1) // a
    return DyadicGuard(depth, residue, max(1, threshold))


@dataclass(frozen=True)
class SourceUse:
    certificate: Certificate
    consumed_steps: int | None = None

    @property
    def word(self) -> str:
        certificate_guard(self.certificate)
        consumed = self.certificate.steps if self.consumed_steps is None else self.consumed_steps
        if type(consumed) is not int or not 1 <= consumed <= self.certificate.steps:
            raise ValueError('source use must consume a nonempty prefix of its word')
        return self.certificate.word[:consumed]


def compile_chain(
    prefix: str,
    sources: Iterable[Certificate | SourceUse],
    entry: DyadicGuard = DyadicGuard(0, 0, 2),
    required_input: int | None = None,
) -> dict:
    """Compile a finite dependency trace into one checked original-target class.

    Each source guard is pulled back through the entire prefix accumulated
    so far. The final strict inequality is against the ORIGINAL variable.
    A clipping use may consume a proper prefix of the final source word.
    """
    if required_input is not None and (type(required_input) is not int or required_input < 2):
        raise ValueError('required_input must exceed one')
    word = prefix
    guard = intersect(entry, pullback(prefix, DyadicGuard(0, 0, 1)))
    obligations = []
    for supplied in sources:
        use = supplied if isinstance(supplied, SourceUse) else SourceUse(supplied)
        source = certificate_guard(use.certificate)
        original_guard = pullback(word, source)
        guard = intersect(guard, original_guard)
        obligations.append({'prefix_before': word,
                            'source_certificate': use.certificate.as_dict(),
                            'consumed_word': use.word,
                            'original_input_guard': original_guard.as_dict()})
        word += use.word
    if not word:
        raise ValueError('a descent certificate must contain an arithmetic step')
    affine = affine_word(word)
    delta = (1 << affine.steps) - 3 ** affine.odd_steps
    if delta <= 0:
        raise ValueError('composite slope cannot descend below the original input')
    descent_threshold = affine.offset // delta + 1
    guard = DyadicGuard(guard.depth, guard.residue,
                        max(2, guard.lower_bound, descent_threshold))
    if guard.depth < affine.steps:
        raise AssertionError('source pullbacks did not preserve sufficient parity precision')
    if required_input is not None and not guard.contains(required_input):
        raise ValueError('derived class does not contain the required original start')
    result = make_certificate(guard.depth, guard.residue, word, guard.lower_bound)
    if not check_certificate(result).accepted:
        raise AssertionError('derived guard failed the independent affine checker')
    return {'certificate': result, 'guard': guard,
            'descent_threshold': descent_threshold, 'dependencies': obligations}
