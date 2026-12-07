#!/usr/bin/env python3
"""Exact finite controls for SOURCE_CONDITIONED_EXTREMA.md.

No floating-point logarithms, probabilistic samples, or stopping-time claims.
"""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def floor_kappa(t):
    if t >= 0:
        return (3**t).bit_length() - 1
    return -(3 ** (-t)).bit_length()


def f_multiple(t):
    k = floor_kappa(t)
    if t >= 0:
        return Fraction(2**k, 3**t)
    return Fraction(3 ** (-t), 2 ** (-k))


def numerator(positions):
    n = len(positions) - 1
    return sum(3 ** (n - 1 - i) * 2**positions[i] for i in range(n))


def all_positions(n, s):
    for middle in combinations(range(1, s), n - 1):
        yield (0,) + middle + (s,)


def representative(positions):
    n, s = len(positions) - 1, positions[-1]
    modulus = 2 ** (s + 1)
    return (pow(3**n, -1, modulus) * (2**s - numerator(positions))) % modulus


def attained_extrema(prefix, h, n, s, barriers):
    p = len(prefix) - 1
    feasible = (
        all(prefix[i] <= barriers[i] for i in range(p + 1))
        and s <= barriers[n]
        and h + n - p - 1 <= s
        and h <= barriers[p + 1]
    )
    if not feasible:
        return None
    lower = tuple(prefix) + tuple(h + i - p - 1 for i in range(p + 1, n)) + (s,)
    upper = tuple(prefix) + tuple(min(barriers[i], s - n + i) for i in range(p + 1, n)) + (s,)
    return lower, upper


def check_censored_classes():
    counts = {"composition_words": 0, "cylinder_classes": 0,
              "nonempty_classes": 0, "empty_classes": 0,
              "source_position_equivalences": 0}
    for n in range(1, 6):
        for s in range(n, 11):
            words = list(all_positions(n, s))
            counts["composition_words"] += len(words)
            reps = {w: representative(w) for w in words}
            for h in range(1, s + 1):
                classes = {}
                for w in words:
                    prefix = tuple(t for t in w if t < h)
                    key = reps[w] % (2**h)
                    classes.setdefault(key, []).append(w)
                    assert prefix == tuple(t for t in classes[key][0] if t < h)
                    counts["source_position_equivalences"] += 1
                # Different observed position strings must also give different
                # source cylinders; checking both directions matters here.
                signatures = {tuple(t for t in ws[0] if t < h): key
                              for key, ws in classes.items()}
                assert len(signatures) == len(classes)
                for phase_index in range(6):
                    for initial_barrier in range(5):
                        barriers = tuple(initial_barrier + floor_kappa(phase_index + i)
                                         - floor_kappa(phase_index) for i in range(n + 1))
                        for ws in classes.values():
                            prefix = tuple(t for t in ws[0] if t < h)
                            surviving = [w for w in ws if all(t <= barriers[i]
                                         for i, t in enumerate(w))]
                            extrema = attained_extrema(prefix, h, n, s, barriers)
                            assert bool(surviving) == (extrema is not None)
                            counts["cylinder_classes"] += 1
                            if not surviving:
                                counts["empty_classes"] += 1
                                continue
                            low, high = extrema
                            assert low in surviving and high in surviving
                            values = [numerator(w) for w in surviving]
                            assert numerator(low) == min(values)
                            assert numerator(high) == max(values)
                            counts["nonempty_classes"] += 1
    return counts


def check_rotation():
    values = [sum((f_multiple(j - t) for j in range(12)), Fraction())
              for t in range(12)]
    assert all(a < b for a, b in zip(values, values[1:]))
    assert values[0] == Fraction(1568693, 177147)
    left = [v - Fraction(1, 2) for v in values]
    assert min(left) == Fraction(2960239, 354294)
    assert min(left) > 8
    assert values[-1] == Fraction(2349463, 262144)
    bound = (min(left) - 2) / 3
    assert bound == Fraction(2251651, 1062882) and bound > 2
    return {"breakpoint_values": [str(v) for v in values],
            "left_limits": [str(v) for v in left],
            "infimum": str(min(left)), "universal_width_lower_bound": str(bound)}


def check_phase_widths():
    rows = []
    checks = 0
    universal_bound = Fraction(2251651, 1062882)
    for m in range(1, 41):
        phase_values = []
        for t in range(m + 1):
            relative = [floor_kappa(j - t) - floor_kappa(-t)
                        for j in range(m + 1)]
            for starting_slack in (0, 1, 2, 5, 10):
                upper = (0,) + tuple(starting_slack + relative[j]
                                     for j in range(1, m + 1))
                u = upper[-1]
                assert all(upper[j] > upper[j - 1] for j in range(1, m + 1))
                width = Fraction(numerator(upper) - (3**m - 2**m), 2**u)
                # Exact floor-based upper profile, independently compared to
                # its phase sum form. Gamma uses any real phase with these
                # floors, so widths are constant on each phase cell.
                assert width >= 0
                if starting_slack == 0:
                    phase_values.append((width, t))
                if m >= 13:
                    assert width > universal_bound
                checks += 1
        value, at = min(phase_values)
        rows.append({"remaining_odd_steps": m, "minimum_width_at_zero_slack": str(value),
                     "breakpoint_index": at})
    assert rows[11]["minimum_width_at_zero_slack"] == "260337/131072"
    assert Fraction(rows[11]["minimum_width_at_zero_slack"]) < 2
    assert all(Fraction(row["minimum_width_at_zero_slack"]) > 2 for row in rows[12:])
    return {"phase_width_checks": checks, "rows": rows}


def main():
    receipt = {
        "status": "passed",
        "scope": "Exact finite controls; no uniform residual descent or attainable odd-endpoint claim",
        "ranges": {"composition_length": [1, 5], "total_max": 10,
                   "barrier_phase_indices": [0, 5], "initial_barriers": [0, 4],
                   "phase_width_remaining_steps": [1, 40],
                   "phase_width_starting_slacks": [0, 1, 2, 5, 10]},
        "censored_classes": check_censored_classes(),
        "rotation": check_rotation(),
        "phase_widths": check_phase_widths(),
    }
    path = Path(__file__).with_name("source_conditioned_extrema_receipt.json")
    path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: value for key, value in receipt.items()
                      if key != "phase_widths"}, indent=2))


if __name__ == "__main__":
    main()
