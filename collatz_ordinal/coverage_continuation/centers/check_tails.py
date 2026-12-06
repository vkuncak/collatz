#!/usr/bin/env python3
"""Exact supporting checks for complete positive-center tail theorems.

Only the explicitly claimed prefixes are replayed. No full trajectory
search or assumption of eventual convergence is used.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def v2(x: int) -> int:
    assert x != 0, "The terminal zero difference has no finite valuation."
    x = abs(x)
    return (x & -x).bit_length() - 1


def step(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def replay(n: int, word: str) -> dict:
    assert n > 1
    x, odd, offset = n, 0, 0
    first_descent = None
    all_prefix_slopes_expanding = True
    for i, bit in enumerate(word):
        assert x > 1, ("continued after terminal arrival", n, word, i)
        assert x & 1 == int(bit), ("parity mismatch", n, i, bit, x)
        if bit == "1":
            odd += 1
            offset = 3 * offset + (1 << i)
        x = step(x)
        k = i + 1
        assert (3**odd * n + offset) == (1 << k) * x
        all_prefix_slopes_expanding &= 3**odd > 1 << k
        if first_descent is None and x < n:
            first_descent = k
    return {
        "endpoint": x,
        "steps": len(word),
        "odd_steps": odd,
        "offset": offset,
        "first_descent": first_descent,
        "all_prefix_slopes_expanding": all_prefix_slopes_expanding,
    }


def check_maximal_tail(u: int, q: int) -> int:
    assert u > 1 and u % 4 == 1
    valuation = v2(u - 1)
    assert q == valuation // 2 >= 1
    result = replay(u, "10" * q)
    endpoint = result["endpoint"]
    assert endpoint == 1 + 3**q * ((u - 1) // 4**q)
    if valuation % 2 == 0:
        assert endpoint % 2 == 0
    else:
        assert endpoint % 4 == 3
        assert step(endpoint) % 2 == 1
        assert step(endpoint) > endpoint
    return endpoint


def record_exception(t: int, n: int, q: int | None, result: dict) -> dict:
    return {
        "parameter_t": t,
        "original_input": n,
        "tail_pairs": q,
        "block_steps": result["steps"],
        "endpoint": result["endpoint"],
        "first_descent_step_within_block": result["first_descent"],
    }


def main() -> None:
    assert 3**12 == 531441 > 524288 == 2**19
    counts = {}
    negative_centers = []
    for center, word in [(-1, "1"), (-5, "110"), (-17, "11110111000")]:
        x, odd = center, 0
        for k, bit in enumerate(word, 1):
            assert x & 1 == int(bit)
            odd += int(bit)
            x = step(x)
            assert 3**odd > 1 << k
        assert x == center
        negative_centers.append({"center": center, "period": word})
    counts["verified_negative_center_periods"] = len(negative_centers)

    count = 0
    for u in range(5, 1026, 4):
        check_maximal_tail(u, v2(u - 1) // 2)
        count += 1
    counts["maximal_tail_lemma_inputs"] = count

    count = 0
    for exponent in range(3, 256, 2):
        n = (1 << exponent) - 1
        u = (3**exponent - 1) // 2
        q = (1 + v2(exponent - 1)) // 2
        assert v2(u - 1) == 1 + v2(exponent - 1)
        assert 4**q <= 2 * (exponent - 1)
        endpoint = check_maximal_tail(u, q)
        result = replay(n, "1" * exponent + "0" + "10" * q)
        assert result["endpoint"] == endpoint
        assert endpoint == 1 + 3**q * (3**exponent - 3) // (1 << (2 * q + 1))
        assert result["first_descent"] is None
        assert result["all_prefix_slopes_expanding"]
        assert result["steps"] == exponent + 1 + 2 * q
        assert 5 * q <= 7 * exponent - 12
        count += 1
    counts["odd_mersenne_exponents_3_through_255"] = count
    seven = replay(7, "111010")
    assert seven["endpoint"] == 10 and step(10) == 5 < 7

    five_exceptions = []
    count = 0
    for t in range(1, 256, 2):
        n = (1 << (3 * t)) - 5
        z = (9**t - 5) // 4
        assert v2(9**t - 5) == 2
        if t == 1:
            assert z == 1
            q = None
            result = replay(n, "11000")
            assert result["first_descent"] == 4
            assert result["endpoint"] == 1
        else:
            q = (1 + v2(t - 1)) // 2
            assert v2(z - 1) == 1 + v2(t - 1)
            assert 4**q <= 2 * (t - 1)
            endpoint = check_maximal_tail(z, q)
            result = replay(n, "110" * t + "00" + "10" * q)
            assert result["endpoint"] == endpoint
            assert endpoint == 1 + 3**q * (9**t - 9) // 4**(q + 1)
            assert result["steps"] == 3 * t + 2 + 2 * q
            assert result["odd_steps"] == 2 * t + q
            if t >= 15:
                assert 5 * q <= 2 * t - 24
                assert result["all_prefix_slopes_expanding"]
        assert (result["first_descent"] is not None) == (t <= 13)
        assert (result["endpoint"] < n) == (t <= 13)
        if t <= 13:
            five_exceptions.append(record_exception(t, n, q, result))
        count += 1
    counts["odd_defect_five_parameters_1_through_255"] = count
    assert [r["parameter_t"] for r in five_exceptions] == [1, 3, 5, 7, 9, 11, 13]

    seventeen_exceptions = []
    count = 0
    period = "11110111000"
    for t in range(1, 258, 4):
        n = (1 << (11 * t)) - 17
        exit_value = 3 ** (7 * t) - 17
        assert exit_value % 16 == 10
        assert v2(exit_value) == 1
        z = exit_value // 2
        assert z % 8 == 5
        endpoint = check_maximal_tail(z, 1)
        result = replay(n, period * t + "010")
        assert result["endpoint"] == endpoint == (3 ** (7 * t + 1) - 49) // 8
        assert result["steps"] == 11 * t + 3
        assert result["odd_steps"] == 7 * t + 1
        assert (result["first_descent"] is not None) == (t <= 13)
        assert (endpoint < n) == (t <= 13)
        if t <= 13:
            assert 3 ** (7 * t + 1) + 87 < 1 << (11 * t + 3)
            seventeen_exceptions.append(record_exception(t, n, 1, result))
        else:
            assert 5 <= t - 12
            assert result["all_prefix_slopes_expanding"]
        count += 1
    counts["defect_seventeen_parameters_1_mod_4_through_257"] = count
    assert [r["parameter_t"] for r in seventeen_exceptions] == [1, 5, 9, 13]

    count = 0
    nonunit_reset_tails = []
    for j in range(1, 65):
        numerator = (1 << (6 * j + 2)) - 13
        assert numerator % 9 == 0
        n = numerator // 9
        exponent = 6 * j - 1
        m = (1 << exponent) - 1
        prefix = replay(n, "110")
        assert prefix["endpoint"] == m == (9 * n + 5) // 8 > n
        q = 1 + v2(3 * j - 1) // 2
        assert q == (1 + v2(exponent - 1)) // 2
        result = replay(n, "110" + "1" * exponent + "0" + "10" * q)
        assert result["first_descent"] is None
        assert result["all_prefix_slopes_expanding"]
        assert result["endpoint"] > m > n
        assert result["steps"] == 6 * j + 3 + 2 * q
        if j % 2 == 0:
            assert q == 1
        if q > 1:
            nonunit_reset_tails.append({"parameter_j": j, "tail_pairs": q})
        count += 1
    assert {"parameter_j": 3, "tail_pairs": 2} in nonunit_reset_tails
    counts["reset_parameters_1_through_64"] = count

    receipt = {
        "date": "2026-12-06",
        "status": "all exact checks passed",
        "scope": "Elementary replay of specified prefixes only; universal claims use NOTE.md proofs.",
        "arithmetic": "Python arbitrary-precision integers; no floating point",
        "counts": counts,
        "negative_centers": negative_centers,
        "defect_five_exact_closing_parameters": five_exceptions,
        "defect_seventeen_1_mod_4_exact_closing_parameters": seventeen_exceptions,
        "reset_examples_with_more_than_one_pair": nonunit_reset_tails,
        "source_sha256": {
            name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in ["NOTE.md", "check_tails.py"]
        },
    }
    (ROOT / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "counts": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
