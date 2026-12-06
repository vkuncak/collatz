#!/usr/bin/env python3
"""Exact arbitrary-ratio multiplier-band bounds and purposeful checks.

No previous research implementation is imported.  All inequalities use
integers or fractions.Fraction.  The finite checks support, rather than
replace, the universal proof in NOTE.md.
"""

from __future__ import annotations

from fractions import Fraction as F
from math import comb
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent


def floor_root(n: int, degree: int) -> int:
    """Largest integer r with r**degree <= n, by exact integer bisection."""
    if type(n) is not int or n < 0 or type(degree) is not int or degree < 1:
        raise ValueError("nonnegative integer and positive integer degree required")
    if n == 0:
        return 0
    low = 0
    high = 1 << ((n.bit_length() + degree - 1) // degree)
    if high**degree <= n:
        high *= 2
    while low + 1 < high:
        middle = (low + high) // 2
        if middle**degree <= n:
            low = middle
        else:
            high = middle
    return low


def rational_floor_root(value: F, degree: int) -> int:
    value = F(value)
    if value < 0:
        raise ValueError("nonnegative rational required")
    return floor_root(value.numerator // value.denominator, degree)


def _input(n: int, upper: F) -> F:
    if type(n) is not int or n < 1 or n % 2 != 1:
        raise ValueError("positive odd integer start required")
    if isinstance(upper, float):
        raise ValueError("supply an exact rational upper bound")
    upper = F(upper)
    if upper < 1:
        raise ValueError("upper multiplier cap must be at least one")
    return upper


def cap_bounds(n: int, upper: F) -> dict[str, int]:
    """Before index T: upper-cap exit, terminal arrival, or a repeated odd state."""
    upper = _input(n, upper)
    sixth = (upper * n) ** 6
    t = rational_floor_root(sixth / 64, 5) + 1
    b = rational_floor_root(sixth * t, 6)
    assert 64 * t**5 > sixth
    assert (2 * t + 1) ** 6 > sixth * t
    assert b >= 1
    return {"T": t, "B": b}


def target_cap_bounds(n: int, upper: F) -> dict[str, int]:
    """Before index T: descent below n, upper-cap exit, or an odd-state repeat."""
    upper = _input(n, upper)
    if n == 1:
        raise ValueError("retained-target bound requires odd start greater than one")
    sixth = (upper * n) ** 6
    u = rational_floor_root(sixth / (n - 1), 5)
    t = (u - n) // 2 + 2
    b = rational_floor_root(sixth * F(n + 2 * t - 3, n - 1), 6)
    y = n + 2 * (t - 1)
    assert u >= n and t >= 2
    assert (n - 1) * y**6 > sixth * (y - 1)
    return {"U": u, "T": t, "B": b}


def band_bounds(n: int, lower: F, upper: F, *, retained_target: bool = False) -> dict[str, int]:
    """Strict band exit before J, or descent before J in retained-target mode.

    There is no restriction on the ratio upper/lower.  Unrestricted odd
    dynamics include U(1)=1; the bound is valid also when the orbit reaches1.
    """
    upper = _input(n, upper)
    if isinstance(lower, float):
        raise ValueError("supply an exact rational lower bound")
    lower = F(lower)
    if not 0 < lower <= 1:
        raise ValueError("lower multiplier boundary must be positive and at most one")
    result = target_cap_bounds(n, upper) if retained_target else cap_bounds(n, upper)
    q = (3 * result["B"] * (upper / lower - 1)).__floor__() + 1
    assert q > 3 * result["B"] * (upper / lower - 1)
    return {**result, "q": q, "J": result["T"] + q}


def odd_step(n: int) -> tuple[int, int]:
    value = 3 * n + 1
    exponent = 0
    while value % 2 == 0:
        value //= 2
        exponent += 1
    return value, exponent


def observe_band(n: int, lower: F, upper: F, *, retained_target: bool = False) -> dict:
    bounds = band_bounds(n, lower, upper, retained_target=retained_target)
    x = n
    multiplier = F(1)
    offset_sum = F(0)
    product = F(1)
    first_one = None
    seen = {}
    first_repeat = None
    for j in range(min(bounds["J"], 20000)):
        assert x == multiplier * (n + offset_sum / 3)
        assert x == n * multiplier * product
        if x == 1 and first_one is None:
            first_one = j
        if x in seen and first_repeat is None:
            first_repeat = [seen[x], j]
        seen.setdefault(x, j)
        if retained_target and x < n:
            event = "descent"
        elif multiplier < lower:
            event = "lower_exit"
        elif multiplier > upper:
            event = "upper_exit"
        else:
            event = None
        if event is not None:
            assert j < bounds["J"]
            return {"start": n, "lower": str(lower), "upper": str(upper),
                    "ratio": str(upper / lower), "retained_target": retained_target,
                    "bounds": bounds, "event": event, "index": j,
                    "state": x, "multiplier": str(multiplier),
                    "first_one_index": first_one, "first_repeat": first_repeat}
        offset_sum += 1 / multiplier
        product *= 1 + F(1, 3 * x)
        x, exponent = odd_step(x)
        multiplier *= F(3, 1 << exponent)
    raise AssertionError("purposeful test did not establish its event within the explicit check limit")


def check_growth_prefixes(n: int, limit: int = 2000) -> dict:
    """Check order-statistic bounds before the first repetition or arrival at1."""
    x = n
    multiplier = product = F(1)
    states = []
    multipliers = []
    max_multiplier = F(1)
    target_checks = 0
    for j in range(limit):
        if x == 1 or x in states:
            break
        assert x >= 3 and x % 2
        assert x == n * multiplier * product
        assert product**6 <= j + 1
        if j:
            assert product**6 < j + 1
        states.append(x)
        multipliers.append(multiplier)
        max_multiplier = max(max_multiplier, multiplier)
        t = len(states)
        assert max(states) >= 2 * t + 1
        assert F((2 * t + 1) ** 6) <= n**6 * t * max_multiplier**6
        if min(states) >= n:
            y = n + 2 * (t - 1)
            assert (n - 1) * y**6 <= (n * max_multiplier)**6 * (y - 1)
            target_checks += 1
        product *= 1 + F(1, 3 * x)
        x, exponent = odd_step(x)
        multiplier *= F(3, 1 << exponent)
    else:
        raise AssertionError("purposeful growth control exceeded its finite check limit")
    return {"start": n, "distinct_nonterminal_prefixes_checked": len(states),
            "retained_target_prefixes_checked": target_checks,
            "largest_cumulative_multiplier": str(max_multiplier),
            "stop": "one" if x == 1 else "repeat"}


def check_cap_events(n: int, upper: F, *, retained_target: bool = False) -> dict:
    bounds = target_cap_bounds(n, upper) if retained_target else cap_bounds(n, upper)
    x = n
    multiplier = F(1)
    seen = {}
    for j in range(min(bounds["T"], 20000)):
        if retained_target and x < n:
            event = "descent"
        elif not retained_target and x == 1:
            event = "one"
        elif multiplier > upper:
            event = "upper_exit"
        elif x in seen:
            event = "repeat"
        else:
            event = None
        if event is not None:
            assert j < bounds["T"]
            return {"start": n, "upper": str(upper), "retained_target": retained_target,
                    "bounds": bounds, "event": event, "index": j}
        seen[x] = j
        x, exponent = odd_step(x)
        multiplier *= F(3, 1 << exponent)
    raise AssertionError("cap-event threshold exceeded")


def main() -> None:
    # Reconstruct the finite polynomial identity coefficient by coefficient.
    left = [0] * 8
    left[6] = left[7] = 3**6
    power = [comb(6, i) * 3**i for i in range(7)]
    for i, coefficient in enumerate(power):
        left[i] += coefficient
        left[i + 1] -= coefficient
    assert left == [1, 17, 117, 405, 675, 243, 0, 0]

    root_checks = 0
    for degree in (5, 6):
        values = {F(1, 2), F(729, 64), F(2**150, 3**20)}
        for base in (0, 1, 2, 7, 19, 101):
            for delta in (-1, 0, 1):
                if base**degree + delta >= 0:
                    values.add(F(base**degree + delta))
        for value in sorted(values):
            r = rational_floor_root(value, degree)
            assert r**degree <= value < (r + 1)**degree
            root_checks += 1

    # Deliberately include ratios equal to six and much greater than six,
    # both exit directions, terminal starts, and a post-terminal cycle exit.
    inputs = [
        (1, F(1), F(1)), (1, F(1, 100), F(2)),
        (3, F(1, 6), F(1)), (5, F(1, 64), F(1)),
        (5, F(1, 2), F(1)), (7, F(1, 2), F(3)),
        (27, F(1, 16), F(4)), (27, F(1, 10**6), F(16)),
        (31, F(1, 64), F(8)), (703, F(1, 16), F(32)),
        (927, F(1, 10**6), F(10**6)), ((1 << 17) - 1, F(1, 100), F(4)),
    ]
    bands = [observe_band(n, lower, upper) for n, lower, upper in inputs]
    target_bands = [observe_band(n, lower, upper, retained_target=True)
                    for n, lower, upper in inputs if n > 1]
    cap_events = [check_cap_events(n, upper) for n, _, upper in inputs]
    target_events = [check_cap_events(n, upper, retained_target=True)
                     for n, _, upper in inputs if n > 1]
    growth = [check_growth_prefixes(n) for n in (3, 5, 7, 27, 31, 703, 927)]
    assert {case["event"] for case in bands} == {"upper_exit", "lower_exit"}
    assert any(case["first_repeat"] is not None for case in bands)

    # Test the strict cycle-exit arithmetic and the known positive odd cycle.
    cycle_checks = []
    assert F(3, 4) * (1 + F(1, 3)) == 1
    for b, ratio in [(1, F(1)), (1, F(6)), (3, F(64)), (17, F(13, 2))]:
        q = (3 * b * (ratio - 1)).__floor__() + 1
        assert q > 3 * b * (ratio - 1)
        assert 1 + F(q, 3 * b) > ratio
        assert (1 + F(1, 3 * b))**q >= 1 + F(q, 3 * b)
        cycle_checks.append({"B": b, "ratio": str(ratio), "q": q})

    invalid = []
    for description, call in [
        ("even start", lambda: band_bounds(2, F(1), F(3))),
        ("zero start", lambda: band_bounds(0, F(1), F(3))),
        ("boolean start", lambda: band_bounds(True, F(1), F(3))),
        ("zero lower boundary", lambda: band_bounds(3, F(0), F(3))),
        ("lower boundary above initial multiplier", lambda: band_bounds(3, F(2), F(3))),
        ("upper cap below initial multiplier", lambda: band_bounds(3, F(1, 4), F(1, 2))),
        ("floating upper boundary", lambda: band_bounds(3, F(1, 2), 3.0)),
        ("terminal retained target", lambda: target_cap_bounds(1, F(3))),
        ("negative radicand", lambda: rational_floor_root(F(-1), 5)),
        ("zero root degree", lambda: floor_root(8, 0)),
    ]:
        try:
            call()
        except ValueError:
            invalid.append(description)
        else:
            raise AssertionError(f"invalid argument accepted: {description}")

    receipt = {
        "status": "all exact checks passed",
        "scope": "purposeful finite controls; universal theorems proved in NOTE.md",
        "no_previous_implementation_imports": True,
        "polynomial_identity_coefficients": left,
        "exact_floor_root_boundary_checks": root_checks,
        "unconditional_band_checks": bands,
        "retained_target_band_checks": target_bands,
        "upper_cap_event_checks": cap_events,
        "retained_target_cap_event_checks": target_events,
        "growth_envelope_checks": growth,
        "cycle_bernoulli_checks": cycle_checks,
        "invalid_inputs_rejected": invalid,
        "no_general_descent_claim": True,
        "no_new_contiguous_verification_bound": True,
        "source_sha256": {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                          for name in ("NOTE.md", "check_bands.py")},
    }
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "band_checks": len(bands),
                      "retained_target_band_checks": len(target_bands),
                      "root_boundary_checks": root_checks,
                      "distinct_prefix_checks": sum(x["distinct_nonterminal_prefixes_checked"] for x in growth),
                      "invalid_inputs_rejected": len(invalid)}, sort_keys=True))


if __name__ == "__main__":
    main()
