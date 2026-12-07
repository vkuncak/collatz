#!/usr/bin/env python3
"""Finite controls for the expository counting and reset-rank arguments."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


def main():
    words = good_words = transitions = 0
    for k in range(1, 13):
        counts = Counter()
        for code in range(1 << k):
            s = beta = 0
            for j in range(k):
                if code >> j & 1:
                    s += 1
                    beta = 3 * beta + (1 << j)
            assert 0 <= beta <= 3**k - 2**k
            counts[s] += 1
            if 5 * s <= 3 * k:
                delta = (1 << k) - 3**s
                assert delta > 0
                assert delta * 3**k > beta
                good_words += 1
            words += 1
        # Clear the denominators in the mean, variance and tail bounds.
        assert sum(s * c for s, c in counts.items()) * 2 == k * (1 << k)
        assert sum((2 * s - k)**2 * c for s, c in counts.items()) == k * (1 << k)
        bad = sum(c for s, c in counts.items() if 5 * s > 3 * k)
        assert k * bad <= 25 * (1 << k)

    bound_lists = ([3, 0, 5, 1, 4, 2], [0] * 8, list(range(8)),
                   list(range(8, 0, -1)))
    for bounds in bound_lists:
        states = [(a, b) for a, bound in enumerate(bounds)
                  for b in range(bound + 1)]
        def rank(state):
            a, b = state
            return sum(v + 1 for v in bounds[:a]) + b
        for parent in states:
            for child in states:
                if child[0] < parent[0] or (
                    child[0] == parent[0] and child[1] < parent[1]
                ):
                    assert rank(child) < rank(parent)
                    transitions += 1

    receipt = {
        "status": "passed",
        "scope": "Finite controls only; infinite statements use the written proofs.",
        "parity_lengths": [1, 12],
        "affine_words": words,
        "good_word_endpoint_controls": good_words,
        "exact_counting_distributions": 12,
        "reset_bound_lists": len(bound_lists),
        "reset_transitions": transitions,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    output = Path(__file__).with_name("receipt.json")
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
