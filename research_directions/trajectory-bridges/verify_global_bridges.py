#!/usr/bin/env python3
"""Exact finite controls for GLOBAL_BRIDGES.md; no Collatz inference by search."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def word_data(word):
    total, numerator = 0, 0
    for a in word:
        assert a >= 1
        numerator = 3 * numerator + 2**total
        total += a
    return len(word), total, numerator


def center(word):
    ell, total, numerator = word_data(word)
    return Fraction(numerator, 3**ell - 2**total)


def primitive(word):
    for length in range(1, len(word) + 1):
        if len(word) % length == 0 and word == word[:length] * (len(word) // length):
            return word[:length]
    raise AssertionError("unreachable")


def valuation(n, prime):
    assert n != 0
    n, exponent = abs(n), 0
    while n % prime == 0:
        n //= prime
        exponent += 1
    return exponent


def step(x):
    numerator = 3 * x + 1
    a = valuation(numerator, 2)
    return a, numerator // 2**a


def trajectory(x, steps):
    states, vals = [x], []
    for _ in range(steps):
        a, x = step(x)
        vals.append(a)
        states.append(x)
    return states, vals


def chrono(vals):
    sums, multipliers = [Fraction(0)], [Fraction(1)]
    for a in vals:
        sums.append(sums[-1] + multipliers[-1] / 3)
        multipliers.append(multipliers[-1] * Fraction(2**a, 3))
    return sums, multipliers


catalogue = [word for ell in range(1, 6) for word in product(range(1, 5), repeat=ell)]
affine_seen, center_seen = {}, {}
commutation_checks = 0
for word in catalogue:
    data = word_data(word)
    assert data not in affine_seen or affine_seen[data] == word
    affine_seen[data] = word
    c = center(word)
    root = primitive(word)
    assert center(root) == c
    if c in center_seen:
        previous = center_seen[c]
        assert primitive(previous) == root
        assert previous + word == word + previous
        commutation_checks += 1
    else:
        center_seen[c] = word

centers = [Fraction(1), Fraction(5), Fraction(7), Fraction(-1), Fraction(5, 7)]
defect_checks = anchor_checks = 0
for source in range(1, 128, 2):
    states, vals = trajectory(source, 12)
    qs, ts = chrono(vals)
    for n in range(6):
        assert source == ts[n] * states[n] - qs[n]
        for anchor in (1, 3, 7):
            inverse = ts[n] * anchor - qs[n]
            assert inverse == -(qs[n] - anchor * ts[n])
            anchor_checks += 1
        for ell in range(1, 6):
            word = tuple(vals[n:n+ell])
            _, total, numerator = word_data(word)
            for c in centers:
                u, d = c.numerator, c.denominator
                defect = d * numerator + u * (2**total - 3**ell)
                assert 2**total * (d * states[n+ell] + u) == (
                    3**ell * (d * states[n] + u) + defect
                )
                before = qs[n] + c * ts[n]
                after = qs[n+ell] + c * ts[n+ell]
                assert after - before == ts[n] * Fraction(defect, d * 3**ell)
                defect_checks += 1

telescoping_checks = 0
for blocks in (
    ((1,), (2,), (3,)),
    ((1, 2), (2, 1), (1, 2)),
    ((3, 1), (1, 1, 2), (2, 4), (1,)),
):
    block_centers = [center(word) for word in blocks]
    ts = [Fraction(1)]
    for word in blocks:
        ell, total, _ = word_data(word)
        ts.append(ts[-1] * Fraction(2**total, 3**ell))
    combined = sum(blocks, ())
    ell, _, numerator = word_data(combined)
    expected = (
        block_centers[0]
        + sum((block_centers[i] - block_centers[i-1]) * ts[i]
              for i in range(1, len(blocks)))
        - block_centers[-1] * ts[-1]
    )
    assert Fraction(numerator, 3**ell) == expected
    telescoping_checks += 1

family_checks = 0
for k in range(1, 41):
    source = 2**(3*k+1) - 5
    assert bin(source)[2:] == "1" * (3*k-2) + "011"
    states, vals = trajectory(source, 2*k+1)
    assert vals[:2*k] == [1, 2] * k
    assert vals[2*k] == 3
    qs, ts = chrono(vals)
    assert min(states[:2*k+1]) == source
    for j in range(k+1):
        shifted = states[2*j] + 5
        assert shifted == 2**(3*(k-j)+1) * 3**(2*j)
        assert shifted // (2**valuation(shifted, 2) * 3**valuation(shifted, 3)) == 1
        assert qs[2*j] + 5 * ts[2*j] == 5
        if j < k:
            assert states[2*j+1] + 7 == 2**(3*(k-j)) * 3**(2*j+1)
            assert qs[2*j+1] + 7 * ts[2*j+1] == 5
            assert qs[2*j+1] + 5 * ts[2*j+1] == 5 - 2 * ts[2*j+1]
        family_checks += 1

example_states, example_vals = trajectory(11, 4)
example_q, example_t = chrono(example_vals)
delayed_descent_source = 2**28 - 5
delayed_descent_states, _ = trajectory(delayed_descent_source, 19)
assert delayed_descent_states[-1] == 290565365 > delayed_descent_source
receipt = {
    "status": "passed",
    "scope": "Finite exact controls for affine-center identities, primitive-center word comparisons, fixed-anchor identities and the positive shadowing family for k=1..40; no uniform Collatz, infinite-orbit, or empirical lower-bound claim.",
    "driver_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "arithmetic": "exact Python integers and fractions.Fraction",
    "word_catalogue": {"alphabet": [1, 2, 3, 4], "maximum_length": 5,
                       "words": len(catalogue), "distinct_centers": len(center_seen),
                       "common_center_comparisons": commutation_checks},
    "actual_sources": "positive odd integers 1 through 127",
    "block_defect_checks": defect_checks,
    "fixed_anchor_identity_checks": anchor_checks,
    "mixed_center_telescoping_checks": telescoping_checks,
    "shadowing_family": {"k_range": [1, 40], "block_boundary_checks": family_checks,
                         "binary_pattern": "1^(3k-2)011",
                         "exact_next_valuation_after_2k_steps": 3,
                         "exit_need_not_descend": {"k": 9, "source": delayed_descent_source,
                                                   "state_after_exit": delayed_descent_states[-1]}},
    "example_k_1": {
        "states": example_states,
        "valuations": example_vals,
        "fixed_center_5_shifts_first_three": [x + 5 for x in example_states[:3]],
        "phase_center_shifts_first_three": [example_states[i] + [5, 7, 5][i] for i in range(3)],
        "fixed_center_5_completions_first_three": [str(example_q[i] + 5*example_t[i]) for i in range(3)],
        "phase_center_completions_first_three": [str(example_q[i] + [5, 7, 5][i]*example_t[i]) for i in range(3)],
    },
    "limits": "Finite controls of proved identities; no universal Collatz claim or empirical lower-bound update."
}
output = Path(__file__).with_name("global_bridges_receipt.json")
output.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
