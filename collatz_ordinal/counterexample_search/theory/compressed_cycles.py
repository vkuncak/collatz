"""Exact compressed Collatz-period analysis; standard-library arithmetic only.

The shortcut branches are n/2 and (3*n+1)/2.  A straight-line word can
have an enormous expanded length.  Interval rejection is a proof about
that specific period, not about all periods with the same counts.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path


@dataclass(eq=False, frozen=True)
class Word:
    kind: str
    length: int
    odds: int
    children: tuple["Word", ...] = ()
    count: int = 1
    bit: int = 0


def bit_word(bit: int) -> Word:
    assert bit in (0, 1)
    return Word("bit", 1, bit, bit=bit)


def concat(*words: Word) -> Word:
    assert words
    if len(words) == 1:
        return words[0]
    return Word("concat", sum(w.length for w in words),
                sum(w.odds for w in words), tuple(words))


def repeat(word: Word, count: int) -> Word:
    assert count >= 1
    if count == 1:
        return word
    return Word("repeat", count * word.length, count * word.odds,
                (word,), count)


def from_bits(bits: str) -> Word:
    return concat(*(bit_word(int(x)) for x in bits))


def christoffel(ones: int, zeros: int) -> Word:
    """A balanced word using accelerated Stern--Brocot concatenations.

    No expanded word is allocated.  The target slope is ones/zeros;
    left/right concatenation fixes one particular cyclic representative.
    """
    assert ones >= 1 and zeros >= 1
    target = Fraction(ones, zeros)
    common = ones // target.numerator
    p, q = target.numerator, target.denominator
    la, lb, lw = 0, 1, bit_word(0)
    ra, rb, rw = 1, 0, bit_word(1)
    while True:
        lower_gap = p * lb - q * la
        upper_gap = q * ra - p * rb
        assert lower_gap > 0 and upper_gap > 0
        if lower_gap == upper_gap:
            answer = concat(lw, rw)
            break
        if lower_gap > upper_gap:
            steps, rem = divmod(lower_gap, upper_gap)
            if rem == 0:
                answer = concat(lw, repeat(rw, steps))
                break
            la, lb = la + steps * ra, lb + steps * rb
            lw = concat(lw, repeat(rw, steps))
        else:
            steps, rem = divmod(upper_gap, lower_gap)
            if rem == 0:
                answer = concat(repeat(lw, steps), rw)
                break
            ra, rb = ra + steps * la, rb + steps * lb
            rw = concat(repeat(lw, steps), rw)
    answer = repeat(answer, common)
    assert answer.odds == ones and answer.length == ones + zeros
    return answer


def prefix(word: Word, limit: int) -> str:
    pieces: list[str] = []

    def visit(node: Word, available: int) -> int:
        available = min(available, node.length)
        if available == 0:
            return 0
        if node.kind == "bit":
            pieces.append(str(node.bit))
            return 1
        remaining = available
        if node.kind == "concat":
            for child in node.children:
                remaining -= visit(child, remaining)
                if remaining == 0:
                    break
        elif node.kind == "repeat":
            child = node.children[0]
            iterations = min(node.count, (available + child.length - 1) // child.length)
            for _ in range(iterations):
                remaining -= visit(child, remaining)
        else:
            raise ValueError(node.kind)
        assert remaining == 0
        return available

    visit(word, limit)
    return "".join(pieces)


def split(word: Word, index: int) -> tuple[Word | None, Word | None]:
    """Split at an exact position while retaining a compressed grammar."""
    assert 0 <= index <= word.length
    if index == 0:
        return None, word
    if index == word.length:
        return word, None

    def join(parts):
        parts = tuple(p for p in parts if p is not None)
        return concat(*parts) if parts else None

    if word.kind == "concat":
        before = []
        for i, child in enumerate(word.children):
            if index < child.length:
                a, b = split(child, index)
                return join((*before, a)), join((b, *word.children[i + 1:]))
            before.append(child)
            index -= child.length
            if index == 0:
                return join(before), join(word.children[i + 1:])
    elif word.kind == "repeat":
        child = word.children[0]
        count, residue = divmod(index, child.length)
        if residue == 0:
            return repeat(child, count), repeat(child, word.count - count)
        a, b = split(child, residue)
        left = repeat(child, count) if count else None
        remaining = word.count - count - 1
        right = repeat(child, remaining) if remaining else None
        return join((left, a)), join((b, right))
    raise AssertionError("invalid internal split")


def cyclic_zero_pairs(word: Word) -> int:
    """Count cyclic occurrences of 00 without expanding the word."""
    cache = {}

    def compose(left, right):
        first, last, count = left
        new_first, new_last, new_count = right
        return first, new_last, count + new_count + int(last == new_first == 0)

    def visit(node):
        if node in cache:
            return cache[node]
        if node.kind == "bit":
            result = node.bit, node.bit, 0
        elif node.kind == "repeat":
            first, last, count = visit(node.children[0])
            result = (first, last, count * node.count +
                      (node.count - 1) * int(first == last == 0))
        else:
            result = visit(node.children[0])
            for child in node.children[1:]:
                result = compose(result, visit(child))
        cache[node] = result
        return result

    first, last, count = visit(word)
    return count + int(first == last == 0)


def affine_exact(bits: str) -> tuple[int, int, int]:
    """Return A,D,B with C^k(n) = (A*n+B)/D on this parity cylinder."""
    a, d, b = 1, 1, 0
    for bit in bits:
        if bit == "1":
            a, b = 3 * a, 3 * b + d
        elif bit != "0":
            raise ValueError(bit)
        d *= 2
    return a, d, b


def interval_affine_with_prefix(word: Word, precision: int) -> tuple[int, int, int, int, int]:
    """Dyadic affine bounds and a lower bound on every prefix slope.

    Only exact integer additions, multiplications and floor/ceiling divisions
    are used.  All maps and interval endpoints are nonnegative.
    """
    scale = 1 << precision
    cache: dict[Word, tuple[int, int, int, int, int]] = {}

    def up(value: int) -> int:
        return (value + scale - 1) // scale

    def compose(left: tuple[int, int, int, int, int],
                right: tuple[int, int, int, int, int]) -> tuple[int, int, int, int, int]:
        al, au, bl, bu, ml = left
        cl, cu, dl, du, nl = right
        return (al * cl // scale, up(au * cu),
                cl * bl // scale + dl, up(cu * bu) + du,
                min(ml, al * nl // scale))

    def power(value: tuple[int, int, int, int, int], exponent: int):
        result = (scale, scale, 0, 0, scale)
        while exponent:
            if exponent & 1:
                result = compose(result, value)
            exponent //= 2
            if exponent:
                value = compose(value, value)
        return result

    def visit(node: Word):
        if node in cache:
            return cache[node]
        if node.kind == "bit":
            result = ((3 if node.bit else 1) * scale // 2,) * 2 + \
                     ((scale // 2 if node.bit else 0),) * 2 + \
                     (scale if node.bit else scale // 2,)
        elif node.kind == "repeat":
            result = power(visit(node.children[0]), node.count)
        else:
            result = (scale, scale, 0, 0, scale)
            for child in node.children:
                result = compose(result, visit(child))
        cache[node] = result
        return result

    return visit(word)


def interval_affine(word: Word, precision: int) -> tuple[int, int, int, int]:
    return interval_affine_with_prefix(word, precision)[:4]


def modular_affine(word: Word, modulus: int) -> tuple[int, int, int]:
    """Return A,D,B modulo modulus, also for non-prime moduli."""
    cache: dict[Word, tuple[int, int, int]] = {}

    def compose(left, right):
        a, d, b = left
        c, e, f = right
        return a * c % modulus, d * e % modulus, (c * b + d * f) % modulus

    def power(value, exponent):
        result = (1, 1, 0)
        while exponent:
            if exponent & 1:
                result = compose(result, value)
            exponent //= 2
            if exponent:
                value = compose(value, value)
        return result

    def visit(node):
        if node in cache:
            return cache[node]
        if node.kind == "bit":
            result = (3 if node.bit else 1, 2, node.bit)
            result = tuple(x % modulus for x in result)
        elif node.kind == "repeat":
            result = power(visit(node.children[0]), node.count)
        else:
            result = (1, 1, 0)
            for child in node.children:
                result = compose(result, visit(child))
        cache[node] = result
        return result

    return visit(word)


def floor_fraction(q: Fraction) -> int:
    return q.numerator // q.denominator


def ceil_fraction(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def frac_record(q: Fraction) -> dict[str, str]:
    return {"numerator": str(q.numerator), "denominator": str(q.denominator)}


def frac_read(record: dict[str, str]) -> Fraction:
    return Fraction(int(record["numerator"]), int(record["denominator"]))


def period_screen(word: Word, precision: int | None = None) -> dict:
    precision = precision or max(256, 4 * word.length.bit_length() + 128)
    for _ in range(6):
        scale = 1 << precision
        al, au, bl, bu, prefix_low = interval_affine_with_prefix(word, precision)
        common = {"precision_bits": precision,
                  "affine_dyadic_numerators": [str(v) for v in (al, au, bl, bu)],
                  "minimum_prefix_slope_lower_numerator": str(prefix_low)}
        if al >= scale:
            return {**common, "status": "no_positive_fixed_point"}
        if au >= scale:
            precision *= 2
            continue
        low, high = Fraction(bl, scale - al), Fraction(bu, scale - au)
        first, last = ceil_fraction(low), floor_fraction(high)
        common.update({"fixed_point_lower": frac_record(low),
                       "fixed_point_upper": frac_record(high),
                       "positive_rational_cycle_minimum_lower": frac_record(low * prefix_low / scale),
                       "first_possible_integer": str(first),
                       "last_possible_integer": str(last)})
        if first > last:
            return {**common, "status": "no_integer_fixed_point"}
        if first == last:
            # A surviving integer is a candidate, not an asserted cycle.
            # More precision can exclude exceptionally close nonintegers.
            if precision >= 8192:
                return {**common, "status": "integer_candidate", "candidate": str(first)}
        precision *= 2
    return {**common, "status": "interval_unresolved"}


def small_modular_obstruction(word: Word) -> dict | None:
    # Primality is immaterial to the proof; every recorded modulus works.
    # A short fixed list simply selects convenient small witnesses.
    for modulus in (5, 7, 11, 13, 17, 19, 23, 31, 47, 73, 151, 467, 9343, 11633):
        if pow(2, word.length, modulus) != pow(3, word.odds, modulus):
            continue
        a, d, b = modular_affine(word, modulus)
        if b:
            return {"modulus": modulus, "A_residue": a, "D_residue": d, "B_residue": b}
    return None


def serialize(word: Word) -> dict:
    nodes: list[dict] = []
    ids: dict[Word, int] = {}

    def visit(node):
        if node in ids:
            return ids[node]
        child_ids = [visit(c) for c in node.children]
        result = {"kind": node.kind, "length": str(node.length), "odds": str(node.odds)}
        if node.kind == "bit":
            result["bit"] = node.bit
        elif node.kind == "repeat":
            result.update({"child": child_ids[0], "count": str(node.count)})
        else:
            result["children"] = child_ids
        index = len(nodes)
        nodes.append(result)
        ids[node] = index
        return index

    root = visit(word)
    return {"nodes": nodes, "root": root}


def deserialize(record: dict) -> Word:
    nodes: list[Word] = []
    for saved in record["nodes"]:
        if saved["kind"] == "bit":
            node = bit_word(saved["bit"])
        elif saved["kind"] == "repeat":
            node = repeat(nodes[saved["child"]], int(saved["count"]))
        elif saved["kind"] == "concat":
            node = concat(*(nodes[i] for i in saved["children"]))
        else:
            raise ValueError(saved["kind"])
        assert node.length == int(saved["length"])
        assert node.odds == int(saved["odds"])
        nodes.append(node)
    return nodes[record["root"]]


def log_bounds(x: Fraction, terms: int = 240) -> tuple[Fraction, Fraction]:
    """Exact atanh-series enclosure for log(x), for x > 1."""
    assert x > 1
    z = (x - 1) / (x + 1)
    assert 0 < z < 1
    z2, power, total = z * z, z, Fraction(0)
    for j in range(terms):
        total += 2 * power / (2 * j + 1)
        power *= z2
    tail = 2 * power / ((2 * terms + 1) * (1 - z2))
    return total, total + tail


def simplest_between(low: Fraction, high: Fraction) -> Fraction:
    """A rational of minimum denominator in the closed interval."""
    assert 0 < low < high
    coefficients: list[int] = []
    while True:
        candidate = ceil_fraction(low)
        if candidate <= high:
            result = Fraction(candidate)
            break
        whole = floor_fraction(low)
        assert floor_fraction(high) == whole
        coefficients.append(whole)
        low, high = 1 / (high - whole), 1 / (low - whole)
    for whole in reversed(coefficients):
        result = whole + 1 / result
    return result


def farey_parents(value: Fraction) -> tuple[Fraction, Fraction]:
    p, q = value.numerator, value.denominator
    assert q > 1
    b = pow(p, -1, q)
    a = (p * b - 1) // q
    c, d = p - a, q - b
    assert b > 0 and d > 0 and b * c - a * d == 1
    return Fraction(a, b), Fraction(c, d)


def cycle_ratio_certificate(floor: int, terms: int = 240) -> dict:
    """Necessary ratio interval for cycles whose odd elements are >= floor."""
    l2, u2 = log_bounds(Fraction(2), terms)
    l3, u3 = log_bounds(Fraction(3), terms)
    low = l3 / u2
    high = (u3 + Fraction(1, 3 * floor)) / l2
    simplest = simplest_between(low, high)
    left, right = farey_parents(simplest)
    assert left < low < high < right
    assert simplest.denominator == left.denominator + right.denominator
    return {"minimum_odd_element_floor": str(floor), "log_series_terms": terms,
            "ratio_lower": frac_record(low), "ratio_upper": frac_record(high),
            "minimum_denominator_rational": frac_record(simplest),
            "left_farey_parent": frac_record(left),
            "right_farey_parent": frac_record(right),
            "odd_count_at_least": str(simplest.denominator)}


def convergents(q: Fraction, limit: int):
    p0, p1, q0, q1 = 0, 1, 1, 0
    for _ in range(limit):
        a = floor_fraction(q)
        p0, p1 = p1, a * p1 + p0
        q0, q1 = q1, a * q1 + q0
        yield Fraction(p1, q1)
        if q == a:
            return
        q = 1 / (q - a)


def prefix_residue(bits: str) -> int:
    a, d, b = affine_exact(bits)
    return (-b * pow(a, -1, d)) % d


def small_crosscheck(max_length: int = 12) -> dict:
    checked = 0
    positive_integer_periods = 0
    for length in range(1, max_length + 1):
        for value in range(1 << length):
            bits = format(value, f"0{length}b")
            word = from_bits(bits)
            a, d, b = affine_exact(bits)
            al, au, bl, bu = interval_affine(word, 64)
            scale = 1 << 64
            assert Fraction(al, scale) <= Fraction(a, d) <= Fraction(au, scale)
            assert Fraction(bl, scale) <= Fraction(b, d) <= Fraction(bu, scale)
            for modulus in (5, 7, 35, 101):
                assert modular_affine(word, modulus) == (a % modulus, d % modulus, b % modulus)
            if d > a and b % (d - a) == 0 and b > 0:
                start = b // (d - a)
                n, actual = start, []
                for _ in range(length):
                    actual.append(str(n % 2))
                    n = (3 * n + 1) // 2 if n & 1 else n // 2
                assert n == start and "".join(actual) == bits
                assert start in (1, 2)
                positive_integer_periods += 1
            checked += 1
    compressed_checked = 0
    for ones in range(1, 35):
        for zeros in range(1, 35):
            word = christoffel(ones, zeros)
            bits = prefix(word, word.length)
            assert len(bits) == ones + zeros and bits.count("1") == ones
            a, d, b = affine_exact(bits)
            for modulus in (7, 35, 101):
                assert modular_affine(word, modulus) == (a % modulus, d % modulus, b % modulus)
            al, au, bl, bu = interval_affine(word, 192)
            scale = 1 << 192
            assert Fraction(al, scale) <= Fraction(a, d) <= Fraction(au, scale)
            assert Fraction(bl, scale) <= Fraction(b, d) <= Fraction(bu, scale)
            minimum_slope = min(Fraction(*affine_exact(bits[:k])[:2])
                                for k in range(len(bits) + 1))
            prefix_low = interval_affine_with_prefix(word, 192)[4]
            assert Fraction(prefix_low, scale) <= minimum_slope
            assert prefix(deserialize(serialize(word)), word.length) == bits
            assert cyclic_zero_pairs(word) == sum(
                bits[k] == bits[(k + 1) % len(bits)] == "0" for k in range(len(bits)))
            for cut in (0, 1, len(bits) // 2, len(bits) - 1, len(bits)):
                left, right = split(word, cut)
                actual = (prefix(left, left.length) if left else "") + \
                         (prefix(right, right.length) if right else "")
                assert actual == bits
            compressed_checked += 1
    return {"all_binary_words_through_length": max_length, "words_checked": checked,
            "positive_integer_period_words": positive_integer_periods,
            "positive_integer_cycle_values": [1, 2],
            "compressed_christoffel_words_checked": compressed_checked,
            "status": "passed"}


def run(output: Path, count: int = 18) -> dict:
    floor = 1 << 71
    checks = small_crosscheck()
    ratio_certificate = cycle_ratio_certificate(floor)
    l2, u2 = log_bounds(Fraction(2))
    l3, u3 = log_bounds(Fraction(3))
    alpha_low, alpha_high = l3 / u2, u3 / l2
    ratios = []
    for q in convergents((alpha_low + alpha_high) / 2, 220):
        if q <= alpha_high or q.denominator < 137_500_000_000:
            continue
        ratios.append(q)
        if len(ratios) == count:
            break
    periods = []
    words = []
    for index, ratio in enumerate(ratios):
        word = christoffel(ratio.denominator, ratio.numerator - ratio.denominator)
        words.append((f"upper_convergent_{index + 1}", word, "balanced_control", None))
    # These have the same total counts as the first control but different
    # numbers of cyclic 00 pairs.  They are not its rotations or powers,
    # and are pairwise nonconjugate.  Knight's balanced-word exclusion is
    # therefore not the supplied reason for these three rejections.
    base = words[0][1]
    original_prefix, suffix = split(base, 10)
    assert original_prefix is not None and suffix is not None
    assert prefix(original_prefix, 10) == "0101101101"
    for zero_pairs, replacement in enumerate(("0011011011", "0001101111", "0000111111"), 1):
        changed = concat(from_bits(replacement), suffix)
        assert changed.odds == base.odds and changed.length == base.length
        assert cyclic_zero_pairs(changed) == zero_pairs
        words.append((f"nonbalanced_prefix_{zero_pairs}", changed, "nonbalanced_perturbation",
                      {"base": "upper_convergent_1", "original_prefix": "0101101101",
                       "replacement_prefix": replacement}))
    for name, word, category, mutation in words:
        result = period_screen(word)
        assert frac_read(result["positive_rational_cycle_minimum_lower"]) > floor
        slp = serialize(word)
        periods.append({"name": name, "category": category, "mutation": mutation,
                        "shortcut_length": str(word.length), "odd_count": str(word.odds),
                        "primitive_count_ratio": frac_record(Fraction(word.length, word.odds)),
                        "cyclic_zero_pairs": str(cyclic_zero_pairs(word)),
                        "slp_nodes": len(slp["nodes"]), "word": slp, "screen": result,
                        "modular_obstruction": small_modular_obstruction(word)})
    record = {"map": "n/2 for even n; (3*n+1)/2 for odd n",
              "scope": "specific compressed periods; no universal cycle exclusion",
              "crosschecks": checks, "cycle_ratio_certificate": ratio_certificate,
              "periods": periods}
    output.write_text(json.dumps(record, indent=2) + "\n")
    return {"output": str(output), "crosschecks": checks,
            "basic_cycle_odd_count_lower_bound": ratio_certificate["odd_count_at_least"],
            "periods": [{k: p[k] for k in ("name", "shortcut_length", "odd_count", "slp_nodes")}
                        | {"status": p["screen"]["status"],
                           "first_possible_integer": p["screen"].get("first_possible_integer"),
                           "last_possible_integer": p["screen"].get("last_possible_integer")}
                        for p in periods]}


def replay(path: Path) -> dict:
    record = json.loads(path.read_text())
    saved_ratio = record["cycle_ratio_certificate"]
    assert cycle_ratio_certificate(int(saved_ratio["minimum_odd_element_floor"]),
                                   saved_ratio["log_series_terms"]) == saved_ratio
    for period in record["periods"]:
        word = deserialize(period["word"])
        assert word.length == int(period["shortcut_length"])
        assert word.odds == int(period["odd_count"])
        assert cyclic_zero_pairs(word) == int(period["cyclic_zero_pairs"])
        expected = period_screen(word, period["screen"]["precision_bits"])
        assert expected == period["screen"]
        assert expected["status"] in ("no_integer_fixed_point", "no_positive_fixed_point")
        obstruction = period["modular_obstruction"]
        if obstruction is not None:
            a, d, b = modular_affine(word, obstruction["modulus"])
            assert a == d and b != 0
            assert (a, d, b) == tuple(obstruction[k] for k in ("A_residue", "D_residue", "B_residue"))
    return {"status": "exact_replay_passed", "periods": len(record["periods"]),
            "file": str(path)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("compressed_period_results.json"))
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--count", type=int, default=18)
    args = parser.parse_args()
    print(json.dumps(replay(args.replay) if args.replay else run(args.output, args.count), indent=2))


if __name__ == "__main__":
    main()
