#!/usr/bin/env python3
"""Independent exact controls for the scattered-switch limitation.

The synthetic phase profiles below are not asserted to be actual residual
sources. Uniform statements have the ordinary proof in the adjacent note.
"""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ASSERTIONS = 0


def require(condition):
    global ASSERTIONS
    ASSERTIONS += 1
    if not condition:
        raise AssertionError(f"exact assertion {ASSERTIONS} failed")


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def pow2(exponent):
    if exponent >= 0:
        return Fraction(2**exponent)
    return Fraction(1, 2 ** (-exponent))


def floor_log3(exponent):
    return (3**exponent).bit_length() - 1


def affine_offset(valuations):
    value = Fraction(0)
    for valuation in valuations:
        value = (3 * value + 1) / 2**valuation
    return value


def main():
    alpha = Fraction(7159, 10000)
    a0 = Fraction(36341, 108477)
    b0 = Fraction(1508659, 108477)
    require(3**2 > 2**3)
    require(3**5 < 2**8)
    require(alpha * 348 - Fraction(3, 5) == Fraction(621333, 2500))
    require(alpha * 348 - Fraction(3, 5) > 248)
    comparison = (Fraction(2, 5) - a0) * 349 - Fraction(11, 5) - b0 - 1
    require(comparison == Fraction(19758, 3545))
    require(comparison > 0)
    require(Fraction(2, 5) > a0)

    controls = []
    for phase_index in range(1, 14):
        for m in (349, 350, 400):
            for delta in (7, 51):
                start_floor = floor_log3(phase_index)
                ceilings = [
                    delta + floor_log3(phase_index + i) - start_floor
                    for i in range(m + 1)
                ]
                positions = [0] + [ceilings[i] - 1 for i in range(1, m)]
                positions.append(ceilings[m])
                valuations = [positions[i] - positions[i - 1] for i in range(1, m + 1)]
                require(all(v >= 1 for v in valuations))
                require(all(positions[i] <= ceilings[i] for i in range(m + 1)))
                require(positions[-1] == ceilings[-1])
                gamma_p = Fraction(3**phase_index) / pow2(start_floor - delta)
                gamma = Fraction(3 ** (phase_index + m), 2 ** floor_log3(phase_index + m))
                lam = Fraction(3**m, 2 ** ceilings[m])
                require(lam * gamma_p == gamma)
                require(1 < gamma < 2)
                require(lam < Fraction(1, 12))
                h = sum(
                    (Fraction(2 ** floor_log3(phase_index + i), 3 ** (phase_index + i))
                     for i in range(1, m)),
                    Fraction(0),
                )
                a = lam / 3 + gamma * h / 3
                c = 62 * gamma / 3
                w = a - c - 1 - lam
                lower = 1 + lam + w / 3
                upper = 1 + lam + 2 * w / 3
                offset = lam / 3 + gamma * h / 6
                require(h >= alpha * (m - 1) - Fraction(3, 5))
                require(h > 248)
                require(w > 0)
                require(affine_offset(valuations) == offset)
                require(offset - lower == gamma * h / 18 + 62 * gamma / 9 - Fraction(2, 3) - 4 * lam / 9)
                require(upper - offset == gamma * (h - 248) / 18 + Fraction(1, 3) + 2 * lam / 9)
                require(lower < offset < upper)
                q = (m - 2) // 2
                pairs = [(valuations[2 * k + 1], valuations[2 * k + 2]) for k in range(q)]
                require(all(pair in ((1, 2), (2, 1), (2, 2)) for pair in pairs))
                switches = sum(pair in ((1, 2), (2, 1)) for pair in pairs)
                require(switches >= (4 * q) // 5)
                qstar = ceil_fraction(Fraction(36341 * (m - 1) + 1545000, 108477))
                require(switches > qstar)
                controls.append({
                    "phase_index": phase_index,
                    "m": m,
                    "initial_slack": delta,
                    "slots": q,
                    "switch_slots": switches,
                    "original_initial_block_threshold": qstar,
                    "real_band_membership": True,
                    "actual_source_claim": False,
                })

    # A terminal envelope bound alone permits division frontloading.
    m, q, d = 8, 3, 0
    cap_positions = [0] + [d + (3 * i + 1) // 2 for i in range(1, 2 * q + 1)]
    front_positions = [0] + [3 * q - 2 * q + i for i in range(1, 2 * q + 1)]
    terminal_total = 18
    for positions in (cap_positions, front_positions):
        positions.extend([terminal_total - 1, terminal_total])
    cap_word = [cap_positions[i] - cap_positions[i - 1] for i in range(1, m + 1)]
    front_word = [front_positions[i] - front_positions[i - 1] for i in range(1, m + 1)]
    require(cap_positions[2 * q] == front_positions[2 * q] == 3 * q)
    require(front_positions[1] > cap_positions[1])
    require(all(a >= 1 for a in front_word + cap_word))
    require(affine_offset(front_word) > affine_offset(cap_word))

    sources = [
        HERE / "SCATTERED_SWITCH_LIMITATION.md",
        Path(__file__).resolve(),
        ROOT / "research_directions/occupation-and-switch-extensions-2026-12-08/LONG_SWITCH_EXCLUSION.md",
        ROOT / "research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md",
    ]
    receipt = {
        "status": "passed",
        "scope": "Independent finite exact controls; synthetic phases, not actual residual sources. Uniform proof is separate.",
        "assertions": ASSERTIONS,
        "synthetic_phase_controls": controls,
        "terminal_only_frontloading_control": {
            "same_terminal_prefix_total": 3 * q,
            "cap_word": cap_word,
            "frontloaded_word": front_word,
            "strictly_larger_offset": True,
        },
        "sha256": {
            str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
            for path in sources
        },
    }
    (HERE / "review_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": ASSERTIONS, "synthetic_phase_controls": len(controls)}))


if __name__ == "__main__":
    main()
