#!/usr/bin/env python3
"""Exact finite premises for the uniform aggregate-loss calibration.

No residual orbit is sampled.  The all-length, all-phase result follows
from the breakpoint proof and 53-block decomposition in the companion note.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
F = Fraction
ALPHA = F(7159, 10000)
BETA = F(36341, 50000)
ERROR = F(3, 5)


def rational(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def weight(exponent: int) -> Fraction:
    """Return 2^(-{exponent*log_2(3)}) using integer powers only."""
    if exponent == 0:
        return F(1)
    power = 3 ** abs(exponent)
    floor_log = power.bit_length() - 1
    assert (1 << floor_log) < power < (1 << (floor_log + 1))
    if exponent > 0:
        return F(1 << floor_log, power)
    return F(power, 1 << (floor_log + 1))


def extrema(length: int) -> tuple[Fraction, Fraction, int | None, int | None]:
    """Exact infimum and supremum over every real starting phase."""
    if length == 0:
        return F(0), F(0), None, None
    direct = [
        sum((weight(i - t) for i in range(length)), F(0))
        for t in range(length)
    ]
    # Independently check the sliding-window recurrence at every breakpoint.
    recurrent = [sum((weight(i) for i in range(length)), F(0))]
    for t in range(length - 1):
        recurrent.append(
            recurrent[-1] + weight(-t - 1) - weight(length - t - 1)
        )
    assert direct == recurrent
    minimum = min(direct)
    maximum = max(direct)
    return minimum - F(1, 2), maximum, direct.index(minimum), direct.index(maximum)


def main() -> None:
    values = [extrema(h) for h in range(54)]
    lower53, upper53, argmin53, argmax53 = values[53]
    assert lower53 == F(490305847099575626139472877, 12922163778453346597864482)
    assert upper53 == F(372554980464678748028054885, 9671406556917033397649408)
    assert (argmin53, argmax53) == (0, 52)
    assert lower53 > 53 * ALPHA
    assert upper53 < 53 * BETA

    lower_remainders = [ALPHA * h - values[h][0] for h in range(53)]
    upper_remainders = [values[h][1] - BETA * h for h in range(53)]
    assert all(v < ERROR for v in lower_remainders)
    assert all(v < ERROR for v in upper_remainders)
    assert max(lower_remainders) == F(2166454034603, 3822059520000)
    assert max(upper_remainders) == F(442602841669, 765275040000)
    assert lower_remainders.index(max(lower_remainders)) == 21
    assert upper_remainders.index(max(upper_remainders)) == 20

    margin_three = F(2, 3) * ALPHA - F(21, 32) * BETA
    margin_four = F(45, 64) * ALPHA - F(2, 3) * BETA
    assert margin_three == F(1397, 4800000) > 0
    assert margin_four == F(180677, 9600000) > 0
    constant_three = F(335, 18) - F(2, 3) * ALPHA - F(2, 5) - F(21, 40)
    constant_four = (
        F(45, 64) * ALPHA + F(9, 16) - F(2, 3) * BETA
        + F(2, 5) + F(59, 3)
    )
    assert constant_three == F(387199, 22500) > 0
    assert constant_four == F(66073559, 3200000)
    assert 1097 * margin_four - constant_four < 0
    assert 1098 * margin_four - constant_four > 0
    occupation_slope = F(16, 15) * margin_four
    occupation_constant = F(16, 15) * constant_four
    assert occupation_slope == F(180677, 9000000)
    assert occupation_constant == F(66073559, 3000000)

    # Finite bases for the explicitly stated elementary induction/size proofs.
    assert 3**181 > 24 * 2**221
    assert 2**8 > 16 * 8 + 30
    assert 2**8 - 16 > 0
    assert F(265, 9) < 30
    assert (17 * (2 * 3**6 + 1)) // 8 - 16 == 3084 > 1098

    note = HERE / "AGGREGATE_LOSS_CALIBRATION.md"
    receipt = {
        "scope": (
            "Exact finite phase-premise and algebra verification for the written "
            "uniform rotation and conditional occupation proofs; no actual "
            "uniform crossing, occupation upper bound, or Lean replay."
        ),
        "constants": {
            "alpha": rational(ALPHA),
            "beta": rational(BETA),
            "phase_error": rational(ERROR),
            "three_slack_margin": rational(margin_three),
            "three_slack_constant": rational(constant_three),
            "four_slack_margin": rational(margin_four),
            "four_slack_constant": rational(constant_four),
            "four_slack_sufficient_minimum_m": 1098,
            "occupation_slope": rational(occupation_slope),
            "occupation_constant_subtracted": rational(occupation_constant),
        },
        "remainder_extrema": {
            "lower_error": rational(max(lower_remainders)),
            "lower_length": 21,
            "upper_error": rational(max(upper_remainders)),
            "upper_length": 20,
        },
        "phase_breakpoint_values_checked": sum(range(1, 54)),
        "phase_extrema": [
            {
                "length": h,
                "infimum": rational(low),
                "supremum": rational(high),
                "minimum_breakpoint_index_before_left_limit": argmin,
                "maximum_breakpoint_index": argmax,
            }
            for h, (low, high, argmin, argmax) in enumerate(values)
        ],
        "source_sha256": {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in (Path(__file__).resolve(), note)
        },
    }
    path = HERE / "rotation_receipt.json"
    path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(
        f"Verified 1,431 exact phase breakpoints, all 53 remainder bounds, "
        f"occupation constants, and threshold m=1098; wrote {path.name}."
    )


if __name__ == "__main__":
    main()
