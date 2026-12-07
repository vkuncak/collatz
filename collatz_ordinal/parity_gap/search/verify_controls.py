#!/usr/bin/env python3
"""Small independent integer controls for the modular prefix audit."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def main() -> None:
    receipt = json.loads((HERE / "receipt.json").read_text())
    assert hashlib.sha256((HERE / "search.py").read_bytes()).hexdigest() == receipt["source_sha256"]
    witness = receipt["modular_prefix_scan"]["maximum_E_positive_squared_over_rq"]
    r, q = witness["r"], witness["q"]
    length = 2 * 3**r + 1
    state = (3 ** (length + 2) + (29 if r & 1 else 13)) // 64
    bits = []
    maxima = (0, 1)
    odd = 0
    for index in range(1, q + 1):
        bit = state % 2
        bits.append(str(bit))
        odd += bit
        excess = max(2 * odd - index, 0)
        if excess * excess * maxima[1] > maxima[0] * r * index:
            maxima = (excess * excess, r * index)
        state = (3 * state + 1) // 2 if bit else state // 2
    word = "".join(bits)
    assert word == witness["word"]
    assert odd == witness["odd"] == 102
    assert r == 7 and q == 164
    assert maxima == (1600, 1148)
    assert 1600 > r * q
    assert 1600 > (r + 2) * q
    assert 1600 > 4 * q
    assert 1600 < 2 * r * q

    # Consecutive-index polynomials checked as rational equalities on full
    # integers, without modular exponentiation or the production evaluator.
    exact_polynomial_controls = 0
    for index in range(0, 7):
        ll = 2 * 3**index + 1
        cc = 29 if index % 2 else 13
        following_cc = 13 if index % 2 else 29
        hh = (3 ** (ll + 2) + cc) // 64
        following = (3 ** (3 * ll) + following_cc) // 64
        numerator = (64 * hh - cc) ** 3 + following_cc * 729
        assert numerator == following * 64 * 729
        same = (3 ** (9 * ll - 6) + cc) // 64
        numerator_same = (64 * hh - cc) ** 9 + cc * 3**24
        assert numerator_same == same * 64 * 3**24
        exact_polynomial_controls += 2

    # The large-r shortcut in the finite certificate is a direct inequality.
    scan = receipt["modular_prefix_scan"]
    assert scan["ordinary_indices_first"] == 1
    assert scan["ordinary_indices_last"] == 4095
    assert scan["q_cap"] == 8192
    assert not scan["failed_indices_for_E_positive_squared_le_2rq"]
    assert 2 * (scan["ordinary_indices_last"] + 1) == scan["q_cap"]
    assert scan["parity_bits_audited"] == 4095 * 8192
    assert 2 * 3**6 + 1 > 128 * 6
    assert all(3 * (128 * index) - 2 >= 128 * (index + 1) for index in range(1, 10))

    print(json.dumps({
        "status": "passed",
        "independent_full_integer_witness": {"r": r, "q": q, "odd": odd,
            "positive_excess": 40, "word_sha256": hashlib.sha256(word.encode()).hexdigest()},
        "exact_consecutive_index_polynomial_controls": exact_polynomial_controls,
        "finite_unbounded_r_scope": {"r_min": 1, "q_min": 1, "q_max": 8192},
        "production_source_sha256": receipt["source_sha256"],
        "verifier_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }, indent=2))


if __name__ == "__main__":
    main()
