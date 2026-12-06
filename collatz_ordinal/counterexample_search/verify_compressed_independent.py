"""Independent exact replay of serialized enormous-period exclusions.

Does not import the candidate generator. Repeats are evaluated by left-to-right
binary powering, at higher precision, and a prefix-slope lower bound is carried
through every composition. Also verifies the Farey necessary cycle-size bound.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_fraction(obj: dict) -> Fraction:
    return Fraction(int(obj["numerator"]), int(obj["denominator"]))


def log_interval(x: int, terms: int = 260) -> tuple[Fraction, Fraction]:
    z = Fraction(x - 1, x + 1)
    result = sum((2 * z ** (2*j + 1) / (2*j + 1) for j in range(terms)), Fraction(0))
    error = 2 * z ** (2*terms + 1) / ((2*terms+1)*(1-z*z))
    return result, result+error


def check_period(period: dict) -> dict:
    precision = int(period["screen"]["precision_bits"])+96
    scale = 1 << precision
    identity = (scale, scale, 0, 0, scale)

    def ceil_scaled(x: int) -> int:
        return -((-x)//scale)

    def concatenate(first: tuple, second: tuple) -> tuple:
        al, ah, bl, bh, ml = first
        cl, ch, dl, dh, nl = second
        return (al*cl//scale, ceil_scaled(ah*ch),
                cl*bl//scale+dl, ceil_scaled(ch*bh)+dh,
                min(ml, al*nl//scale))

    values, lengths, odds = [], [], []
    for i, node in enumerate(period["word"]["nodes"]):
        kind = node["kind"]
        if kind == "bit":
            bit = node["bit"]
            assert bit in (0, 1)
            slope = (3 if bit else 1)*scale//2
            intercept = bit*scale//2
            value = (slope, slope, intercept, intercept, min(scale, slope))
            length, odd = 1, bit
        elif kind == "concat":
            assert node["children"] and all(0 <= j < i for j in node["children"])
            value, length, odd = identity, 0, 0
            for j in node["children"]:
                value = concatenate(value, values[j])
                length += lengths[j]
                odd += odds[j]
        elif kind == "repeat":
            child, count = node["child"], int(node["count"])
            assert 0 <= child < i and count > 0
            value = identity
            for bit in bin(count)[2:]:
                value = concatenate(value, value)
                if bit == "1":
                    value = concatenate(value, values[child])
            length, odd = count*lengths[child], count*odds[child]
        else:
            raise AssertionError(kind)
        assert length == int(node["length"]) and odd == int(node["odds"])
        values.append(value)
        lengths.append(length)
        odds.append(odd)
    root = period["word"]["root"]
    assert lengths[root] == int(period["shortcut_length"])
    assert odds[root] == int(period["odd_count"])
    al, ah, bl, bh, minimum_slope = values[root]
    assert 0 < al <= ah < scale and 0 < bl <= bh
    lower, upper = Fraction(bl, scale-al), Fraction(bh, scale-ah)
    first_integer = -((-lower.numerator)//lower.denominator)
    last_integer = upper.numerator//upper.denominator
    assert first_integer > last_integer, "period not independently excluded"
    minimum_orbit_lower = lower*Fraction(minimum_slope, scale)
    assert minimum_orbit_lower > 1 << 71, "verified floor was not exceeded"
    return {
        "name": period["name"], "shortcut_length": str(lengths[root]),
        "precision_bits": precision, "slp_nodes": len(values),
        "fixed_point_strictly_above_integer": str(last_integer),
        "fixed_point_strictly_below_integer": str(first_integer),
        "rational_orbit_all_states_above_2pow71": True,
        "status": "no_integer_fixed_point",
    }


def main() -> None:
    path = HERE / "theory" / "compressed_period_results.json"
    saved = json.loads(path.read_text())
    cycle = saved["cycle_ratio_certificate"]
    floor = int(cycle["minimum_odd_element_floor"])
    l2, u2 = log_interval(2)
    l3, u3 = log_interval(3)
    lower, upper = l3/u2, (u3+Fraction(1, 3*floor))/l2
    left = read_fraction(cycle["left_farey_parent"])
    right = read_fraction(cycle["right_farey_parent"])
    assert left < lower < upper < right
    assert right.numerator*left.denominator-left.numerator*right.denominator == 1
    minimum_q = left.denominator+right.denominator
    assert minimum_q == int(cycle["odd_count_at_least"])
    checked = [check_period(p) for p in saved["periods"]]
    result = {
        "status": "passed", "generator_imported": False,
        "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "independent_log_terms": 260,
        "necessary_odd_count_at_least": str(minimum_q),
        "periods": checked,
    }
    (HERE / "compressed_independent_review.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": "passed", "periods": len(checked), "necessary_odd_count_at_least": str(minimum_q)}))


if __name__ == "__main__":
    main()
