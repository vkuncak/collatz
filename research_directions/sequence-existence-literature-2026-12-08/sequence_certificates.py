#!/usr/bin/env python3
"""Exact fixed-word merger compiler and expanding-block coordinates.

This is a certificate checker, not a proof of universal coverage.
See GENERALIZED_CERTIFICATES.md for complete statements and proofs.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import gcd


def affine(word: str) -> tuple[int, int, int]:
    a, b, d = 1, 0, 1
    for bit in word:
        if bit == '1':
            a, b = 3 * a, 3 * b + d
        elif bit != '0':
            raise ValueError('A parity word must be binary')
        d *= 2
    return a, b, d


def actual(x: int, word: str) -> int | None:
    if x <= 0:
        return None
    for bit in word:
        if bit not in '01':
            raise ValueError('A parity word must be binary')
        if x % 2 != int(bit):
            return None
        x = (3 * x + 1) // 2 if bit == '1' else x // 2
    return x


def cylinder(word: str) -> tuple[int, int]:
    a, b, d = affine(word)
    return (-b * pow(a, -1, d)) % d, d


def sufficient_cylinder(word: str) -> tuple[int, int]:
    residue, d = cylinder(word)
    return 20 + 27 * (((residue - 20) * pow(27, -1, d)) % d), 27 * d


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


@dataclass(frozen=True)
class MergerProgression:
    """All fixed-pair solutions: (x0+dx*v,y0+dy*v), 0<=v<=last."""
    x0: int
    dx: int
    y0: int
    dy: int
    last: int | None = None

    def contains(self, x: int, y: int) -> bool:
        difference = x - self.x0
        if difference < 0 or difference % self.dx:
            return False
        v = difference // self.dx
        return ((self.last is None or v <= self.last)
                and y == self.y0 + self.dy * v)

    def restrict_source(self, residue: int, modulus: int) -> MergerProgression | None:
        """Intersect with x=residue (mod modulus), retaining all solutions."""
        if modulus < 1:
            raise ValueError('Modulus must be positive')
        common = gcd(self.dx, modulus)
        rhs = residue - self.x0
        if rhs % common:
            return None
        period = modulus // common
        first = ((rhs // common) * pow(self.dx // common, -1, period)) % period
        if self.last is not None and first > self.last:
            return None
        last = None if self.last is None else (self.last - first) // period
        return MergerProgression(self.x0 + self.dx * first, self.dx * period,
                                 self.y0 + self.dy * first, self.dy * period, last)


def compile_pair(source_word: str, target_word: str) -> MergerProgression | None:
    """Exact positive solutions in S of T_U(x)=T_V(y), with y<x.

    Words are fixed finite inputs. This does not quantify over an
    unbounded number of words or repetitions of a word.
    """
    a, b, d = affine(source_word)
    c, e, f = affine(target_word)
    xbase, xmod = sufficient_cylinder(source_word)
    ybase, ymod = sufficient_cylinder(target_word)
    numerator = d * (c * ybase + e) - f * (a * xbase + b)
    denominator = 27 * d * f
    if numerator % denominator:
        return None
    rhs = numerator // denominator
    common = gcd(a, c)
    if rhs % common:
        return None
    aa, cc, rr = a // common, c // common, rhs // common
    i = (rr * pow(aa, -1, cc)) % cc
    j = (aa * i - rr) // cc
    first = max(ceil_div(-i, cc), ceil_div(-j, aa))
    x0, y0 = xbase + xmod * i, ybase + ymod * j
    dx, dy = xmod * cc, ymod * aa
    difference, slope = x0 - y0, dx - dy
    last = None
    if slope > 0:
        first = max(first, ceil_div(1 - difference, slope))
    elif slope == 0:
        if difference < 1:
            return None
    else:
        last = (difference - 1) // (-slope)
        if last < first:
            return None
    return MergerProgression(x0 + dx * first, dx, y0 + dy * first, dy,
                             None if last is None else last - first)


def crt_coprime(congruences: list[tuple[int, int]]) -> tuple[int, int]:
    residue, modulus = 0, 1
    for target, next_modulus in congruences:
        if next_modulus < 1 or gcd(modulus, next_modulus) != 1:
            raise ValueError('CRT moduli must be positive and pairwise coprime')
        residue += modulus * (((target - residue) * pow(modulus, -1, next_modulus)) % next_modulus)
        modulus *= next_modulus
        residue %= modulus
    return residue, modulus


def annulus_q_class(h: int, unit: int) -> tuple[int, int]:
    """Complete q class for annulus17 and (111100)^h0000011, h>=1."""
    if h < 1 or unit not in (1, 2):
        raise ValueError('Require h>=1 and ternary unit 1 or 2')
    return crt_coprime([
        (65 * pow(pow(64, h, 17), -1, 17), 17),
        (33 * pow(pow(81, h, 128), -1, 128), 128),
        ((405 + 17 * 3**17 * unit) * pow(pow(64, h, 3**18), -1, 3**18), 3**18),
    ])


def normalized_source(h: int, q: int) -> tuple[int, int, int]:
    """Return source, repeated-block endpoint, and exit endpoint exactly."""
    if h < 1 or q <= 0:
        raise ValueError('Require h>=1 and q>0')
    a, b, c = 64**h * q - 65, 81**h * q - 65, 9 * 81**h * q + 2135
    if a % 17 or b % 17 or c % 2176:
        raise ValueError('Coordinate fails integrality')
    x, repeated, exited = a // 17, b // 17, c // 2176
    if x <= 0:
        raise ValueError('Source is not positive')
    return x, repeated, exited
