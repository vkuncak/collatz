#!/usr/bin/env python3
"""Exact finite controls for the adjacent-cofactor upper certificate.

The imported Beukers--Schlickewei theorem is not numerically verified here.
Synthetic positive words test algebra, not actual nonbase source orbits.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json
import random

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
META = {}
BETA = F(36341, 50000)


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError(category)


def v2(x):
    if not x:
        raise ValueError("zero has no finite valuation")
    x = abs(x)
    return (x & -x).bit_length() - 1


def v2q(x):
    return v2(x.numerator) - v2(x.denominator)


def data(word):
    totals = [0]
    for a in word:
        totals.append(totals[-1] + a)
    cofactors = [13]
    for s in totals[:-1]:
        cofactors.append(3 * cofactors[-1] + (1 << (s + 7)))
    return totals, cofactors


def block_numerator(totals, i, j):
    return sum(3 ** (j - 1 - a) * (1 << (totals[a] - totals[i]))
               for a in range(i, j))


def arbitrary_words():
    number = 0
    for length in range(1, 6):
        for word in product(range(1, 5), repeat=length):
            number += 1
            totals, cofactors = data(word)
            seen = set()
            for i in range(length):
                c, cn = cofactors[i:i + 2]
                x, y = F(3 * c, cn), F(1 << (totals[i] + 7), cn)
                check(x > 0 and y > 0 and x + y == 1, "unit_pairs")
                check(v2q(y) == totals[i] + 7, "time_injectivity")
                check((x, y) not in seen, "time_injectivity")
                seen.add((x, y))
                b = block_numerator(totals, 0, i + 1)
                check(cn == 13 * 3 ** (i + 1) + 128 * b,
                      "cofactor_unrolled")
                check(cn % 2 == 1 and cn % 3 != 0, "cofactor_units")
            for i in range(length):
                for j in range(i + 1, length + 1):
                    d = j - i
                    b = block_numerator(totals, i, j)
                    check(b > 0 and b % 2 == 1, "block_identities")
                    check(cofactors[j] == 3 ** d * cofactors[i]
                          + (1 << (totals[i] + 7)) * b, "block_identities")
                    check(gcd(cofactors[i], cofactors[j])
                          == gcd(cofactors[i], b), "gcd_cancellation")
                    ratio = F(cofactors[j], 3 ** d * cofactors[i])
                    check(v2q(ratio - 1) == totals[i] + 7, "block_precision")
                    if i >= 1:
                        check(ratio.denominator == 3 ** d * cofactors[i]
                              // gcd(cofactors[i], cofactors[j]),
                              "reduced_denominator")
                    if d == 1:
                        check(gcd(cofactors[i], cofactors[j]) == 1,
                              "gcd_cancellation")
    META["arbitrary_positive_words"] = number


def prime_exponents(x):
    result = {}
    for integer, sign in ((x.numerator, 1), (x.denominator, -1)):
        p = 2
        while p * p <= integer:
            while integer % p == 0:
                result[p] = result.get(p, 0) + sign
                integer //= p
            p += 1
        if integer > 1:
            result[integer] = result.get(integer, 0) + sign
    return result


def matrix_rank(rows):
    if not rows:
        return 0
    rows = [list(map(F, row)) for row in rows]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = rows[rank][col]
        rows[rank] = [x / scale for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                scale = rows[i][col]
                rows[i] = [x - scale * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def pair_rank(pairs):
    vectors = [(prime_exponents(a), prime_exponents(b)) for a, b in pairs]
    primes = sorted({p for a, b in vectors for p in set(a) | set(b)})
    return matrix_rank([[a.get(p, 0) for p in primes]
                        + [b.get(p, 0) for p in primes] for a, b in vectors])


def group_coordinates():
    primes = [5, 7, 11, 13]
    labels = [F(1), F(5), F(7, 11), F(6, 35), F(17)]
    for rho in range(5):
        base = []
        for p in primes[:rho]:
            base.extend([(F(p), F(1)), (F(1, p), F(1, p))])
        check(pair_rank(base) == 2 * rho, "group_rank")
        for alpha, beta in product(labels, repeat=2):
            coefficient = (3 * alpha / beta, 1 / beta)
            full = base + [(F(1), F(2)), coefficient]
            rank = pair_rank(full)
            check(2 * rho <= rank <= 2 * rho + 2, "group_rank")
            check(8 * (2 * rho + 2) + 8 == 16 * rho + 24,
                  "unit_bound_exponent")
            for g, h, s in [(F(25, 7), F(49, 5), 8),
                            (F(1), F(1), 12),
                            (F(13, 11), F(121), 19)]:
                ci, cn = alpha * g, beta * h
                direct = (3 * ci / cn, F(2) ** s / cn)
                mapped = (coefficient[0] * g / h,
                          coefficient[1] / h * F(2) ** s)
                check(direct == mapped, "group_coordinate_map")
                u, v = g / h, 1 / h
                check(1 / v == h and u / v == g, "group_coordinate_map")


def guarded_paths():
    number = 0
    for length, L, seed in product((12, 24, 48), (32, 64, 163, 250), range(6)):
        rng = random.Random(100000 * L + 100 * length + seed)
        totals = [0]
        powers = [3 ** (L + i + 2) for i in range(length + 1)]
        barriers = [p.bit_length() - 1 - L - 7 for p in powers]
        for i in range(1, length + 1):
            capacity = barriers[i] - totals[-1]
            if seed == 0:
                a = capacity
            elif seed == 1:
                a = min(3, capacity)
            else:
                a = rng.randint(1, capacity)
            totals.append(totals[-1] + a)
        cofactors = [13]
        for s in totals:
            cofactors.append(3 * cofactors[-1] + (1 << (s + 7)))
        phases = [F(1 << (p.bit_length() - 1), p) for p in powers]
        gamma = [F(powers[i], 1 << (L + 7 + totals[i]))
                 for i in range(length + 1)]
        carry = [F((1 << L) * cofactors[i], 3 ** (L + i + 2))
                 for i in range(length + 2)]
        number += 1
        for i in range(length + 1):
            check(carry[i + 1] - carry[i] == 1 / (3 * gamma[i]),
                  "carry_identity")
            check(gamma[i] > 1, "synthetic_guards")
        a, b = 1, length
        hd = sum(phases[a:b + 1], F(0))
        delta_e = carry[b + 1] - carry[a]
        check(hd <= BETA * (b - a + 1) + F(3, 5), "rotation_controls")
        for h in range(6):
            selected = [i for i in range(a, b + 1)
                        if barriers[i] - totals[i] <= h]
            covered = [i for i in selected if (i + seed) % 3 != 0]
            uncovered = [i for i in selected if i not in covered]
            t = F(1, 1 << (h + 1))
            # Here M is the observed covered count. This checks the layer
            # transfer, not the external theorem's universal solution bound.
            mc = len(covered)
            count_bound = (t * hd + (1 - t) * (len(uncovered) + mc)) / 3
            weighted_bound = (t * hd + (1 - t)
                              * (sum((phases[i] for i in uncovered), F(0))
                                 + mc)) / 3
            check(delta_e <= weighted_bound <= count_bound, "layer_upper")
            if selected and covered:
                fraction = F(len(covered), len(selected))
                fractional_bound = (t * hd + (1 - t) * mc / fraction) / 3
                check(delta_e <= fractional_bound, "fractional_upper")
        shallow = [i for i in range(1, length + 1)
                   if barriers[i] - totals[i] <= 3]
        for i in shallow[1:]:
            for j in range(i + 1, length + 1):
                d = j - i
                ratio = F(cofactors[j], 3 ** d * cofactors[i])
                check(ratio.denominator * 256 * d * (1 << L)
                      > 3 ** (L + i + 2), "height_lower")
                check(carry[i] > F(1, 48), "height_lower")
    META["synthetic_guarded_paths"] = number


def threshold_constants():
    alpha = F(50977, 3000000)
    check(BETA / 64 + F(5, 16) * alpha == F(1, 60), "threshold_constants")
    check(F(1, 80) - F(5, 16) * F(1, 25) == 0, "threshold_constants")
    check(BETA / 64 == F(36341, 3200000) < F(1, 60),
          "threshold_constants")
    check(4703 * 2593 - 12194703 == 176, "threshold_constants")
    check(4703 * 2592 - 12194703 < 0, "threshold_constants")
    check(F(977 * 122, 3000000) < F(1, 25)
          <= F(977 * 123, 3000000), "threshold_constants")
    for m in range(64, 4001):
        d = 3 * m // 4
        cap = alpha * m - F(1, 25)
        upper = BETA * d / 48 + F(1, 80) + F(5, 16) * cap
        check(upper <= F(m, 60), "finite_thresholds")
        if m >= 123:
            check(F(m, 100) + F(m, 150) <= cap, "finite_thresholds")
        if m >= 2593:
            check(F(34703 * m - 12194703, 1800000) > F(m, 60),
                  "finite_thresholds")


def actual_base():
    r = 4
    L = 2 * 3 ** r + 1
    z = (3 ** (L + 2) + 13) // 128
    y, s, c = z, 0, 13
    totals, cofactors, values = [s], [c], [y]
    valuations, slacks = [], []
    first_failure = None
    for i in range(1, 400):
        w = 3 * y + 1
        a = v2(w)
        c = 3 * c + (1 << (s + 7))
        s += a
        y = w >> a
        valuations.append(a)
        totals.append(s)
        cofactors.append(c)
        values.append(y)
        numerator = 3 ** (L + i + 2) + c
        check(numerator == (1 << (s + 7)) * y, "actual_base")
        check(v2(numerator) == s + 7 and y % 2 == 1, "actual_base")
        u = (3 ** (L + i + 2)).bit_length() - 1 - L - 7
        slacks.append(u - s)
        if s > u:
            first_failure = i
            break
    check(first_failure == 216, "actual_base")
    check(valuations[:16] == [4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1],
          "actual_base")
    check(totals[16] == 51 and valuations[16] == 2, "actual_base")
    selected = [i for i in range(17, first_failure) if slacks[i - 1] <= 3]
    check(selected == [209, 210, 211, 213, 214, 215], "actual_base")
    begin, end = 17, first_failure - 1
    e_begin = F((1 << L) * cofactors[begin], 3 ** (L + begin + 2))
    e_end_next = F((1 << L) * cofactors[end + 1], 3 ** (L + end + 3))
    growth = e_end_next - e_begin
    direct = sum((F(1 << (L + 7 + totals[i]), 3 ** (L + i + 3))
                  for i in range(begin, end + 1)), F(0))
    check(growth == direct, "actual_base")
    hd = sum((F(1 << ((3 ** (L + i + 2)).bit_length() - 1),
                3 ** (L + i + 2))
              for i in range(begin, end + 1)), F(0))
    check(growth <= hd / 48 + F(5 * len(selected), 16), "actual_base")
    scaled_floor = (growth.numerator * 1000000) // growth.denominator
    META["actual_base"] = {
        "r": r, "L": L, "first_barrier_failure": first_failure,
        "guarded_shallow_indices_after_p": selected,
        "tested_carry_indices": [begin, end + 1],
        "carry_growth_enclosure_denominator": 1000000,
        "carry_growth_lower_numerator": scaled_floor,
        "carry_growth_upper_numerator": scaled_floor + 1,
        "scope": "Guarded prefix only; the full cut q is not guarded."
    }


def receipt():
    paths = [
        HERE / "ADJACENT_COFACTOR_UPPER_CERTIFICATE.md",
        HERE / "report_fragment.tex",
        HERE / "verify_adjacent_cofactors.py",
        ROOT / "research_directions/source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md",
        ROOT / "research_directions/source-cover-continuation-2026-12-08/SOURCES.md",
        ROOT / "research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md",
    ]
    result = {
        "status": "passed",
        "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "metadata": META,
        "scope": "Exact finite controls. No numerical proof of Beukers--Schlickewei; no nonbase full source trajectory; source pair coverage remains unproved.",
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in paths},
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"],
                      "assertions": result["assertions"],
                      "categories": result["categories"],
                      "metadata": META}, indent=2))


def main():
    arbitrary_words()
    group_coordinates()
    guarded_paths()
    threshold_constants()
    actual_base()
    receipt()


if __name__ == "__main__":
    main()

