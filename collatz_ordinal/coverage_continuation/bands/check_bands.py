#!/usr/bin/env python3
"""Exact checks for the proved finite cumulative-multiplier-band exit."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json


def bounds(n, lower, upper):
    lower, upper = F(lower), F(upper)
    if not (isinstance(n, int) and n > 0 and n % 2 == 1
            and 0 < lower <= 1 <= upper and upper / lower < 6):
        raise ValueError("positive odd integer and band 0<m<=1<=M<6m required")
    ratio = upper / lower
    t = (3 * (upper * n - 1) / (6 - ratio)).__floor__() + 2
    b = (upper * n + ratio * (t - 1) / 3).__floor__()
    q = (3 * b * (ratio - 1)).__floor__() + 1
    return t, b, q, t + q


def odd_step(x):
    y, exponent = 3 * x + 1, 0
    while y % 2 == 0:
        y //= 2
        exponent += 1
    return y, exponent


def main():
    bands = [(F(1), F(3)), (F(1, 2), F(2)),
             (F(3, 4), F(9, 4)), (F(1), F(1)),
             (F(1, 2), F(5, 2)), (F(1, 3), F(5, 3))]
    cases, coordinate_checks, counting_checks = 0, 0, 0
    maximum_exit = {str(b): 0 for b in bands}
    for n in range(1, 402, 2):
        for lower, upper in bands:
            t_limit, size_bound, q, limit = bounds(n, lower, upper)
            x, multiplier, inverse_sum = n, F(1), F(0)
            states, multipliers = [], []
            for j in range(limit + 1):
                assert x == multiplier * (n + inverse_sum / 3)
                coordinate_checks += 1
                if not lower <= multiplier <= upper:
                    assert 1 <= j <= limit
                    maximum_exit[str((lower, upper))] = max(
                        maximum_exit[str((lower, upper))], j)
                    break
                states.append(x)
                multipliers.append(multiplier)
                t = len(states)
                if len(set(states)) == t:
                    ratio = upper / lower
                    assert (6 - ratio) * (t - 1) <= 3 * (upper * n - 1)
                    if min(states) >= n:
                        assert (6 - ratio) * (t - 1) <= 3 * n * (upper - 1)
                    counting_checks += 1
                inverse_sum += 1 / multiplier
                x, e = odd_step(x)
                multiplier *= F(3, 2 ** e)
            else:
                raise AssertionError("proved exit bound exceeded")
            cases += 1
        assert bounds(n, F(1), F(3))[3] == 39 * n + 2
    rejected = 0
    for n, lo, hi in [(0, 1, 3), (2, 1, 3), (1, 0, 3),
                      (1, 2, 3), (1, F(1, 2), 3), (1, 1, F(1, 2))]:
        try:
            bounds(n, lo, hi)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError("invalid band admitted")
    assert F(3, 4) * (1 + F(1, 3)) == 1
    result = {
        "status": "passed", "scope": "finite exact checks; mathematical proof in NOTE.md",
        "odd_start_range": [1, 401], "bands": [[str(a), str(b)] for a, b in bands],
        "cases": cases, "coordinate_checks": coordinate_checks,
        "distinct_state_bound_checks": counting_checks,
        "invalid_inputs_rejected": rejected,
        "maximum_observed_odd_exit_indices": maximum_exit,
        "positive_cycle_ratio_checks": 1,
        "new_lean_results": False,
    }
    directory = Path(__file__).resolve().parent
    result["source_sha256"] = {name: hashlib.sha256((directory / name).read_bytes()).hexdigest()
                               for name in ["NOTE.md", "check_bands.py"]}
    (directory / "checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
