#!/usr/bin/env python3
"""Finite exact controls of the proved graph interface, never of FT."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
MAX_LENGTH = 12


def audit_order(word, k):
    """Check one finite occurrence walk and return its graph statistics."""
    length = len(word)
    walk = [word[i : i + k] for i in range(length - k + 1)]
    vertices = set(walk)
    edges = {word[i : i + k + 1] for i in range(length - k)}
    outgoing = {vertex: set() for vertex in vertices}
    for edge in edges:
        outgoing[edge[:-1]].add(edge)

    branching = {v for v in vertices if len(outgoing[v]) == 2}
    dead = {v for v in vertices if not outgoing[v]}
    terminal = walk[-1]
    assert dead <= {terminal}
    assert len(branching) == len(edges) - len(vertices) + len(dead)

    marks = branching | {terminal}
    marked_positions = [i for i, vertex in enumerate(walk) if vertex in marks]
    assert marked_positions[-1] == length - k
    p_count, b_count = len(vertices), len(marks)
    first = marked_positions[0]
    initial_vertices = walk[:first]
    assert len(initial_vertices) == len(set(initial_vertices))
    assert not (set(initial_vertices) & marks)
    assert first <= p_count - b_count

    arc_types = {}
    actual_labels = []
    for start, stop in zip(marked_positions, marked_positions[1:]):
        interior = walk[start + 1 : stop]
        assert len(interior) == len(set(interior))
        assert not (set(interior) & marks)
        assert stop - start <= p_count - b_count + 1
        first_edge = word[start : start + k + 1]
        key = (walk[start], first_edge)
        label = word[start:stop]
        signature = (tuple(walk[start : stop + 1]), label)
        if key in arc_types:
            assert arc_types[key] == signature
        else:
            arc_types[key] = signature
        actual_labels.append(label)

    marked_outdegree = sum(len(outgoing[v]) for v in marks)
    assert len(arc_types) == marked_outdegree
    assert len(arc_types) <= 2 * b_count
    reconstructed = word[:first] + "".join(actual_labels) + word[-k:]
    assert reconstructed == word

    return {
        "p": p_count,
        "r": len(branching),
        "d": len(dead),
        "b": b_count,
        "terminal_outdegree": len(outgoing[terminal]),
        "arc_types": len(arc_types),
        "max_arc_length": max(map(len, actual_labels), default=0),
    }


def main():
    words = graph_cases = scale_cases = 0
    decreasing_cases = 0
    terminal_degrees = Counter()
    for length in range(1, MAX_LENGTH + 1):
        for bits in product("01", repeat=length):
            word = "".join(bits)
            words += 1
            facts = {}
            for k in range(1, length + 1):
                facts[k] = audit_order(word, k)
                graph_cases += 1
                terminal_degrees[facts[k]["terminal_outdegree"]] += 1
                next_count = facts[k]["p"] + facts[k]["r"] - facts[k]["d"]
                decreasing_cases += int(next_count < facts[k]["p"])

            for n in range(2, length + 1):
                scale_cases += 1
                f_count = facts[n]["p"]
                m = n // 2
                lower = (n + 1) // 2
                orders = range(lower, n)
                assert sum(facts[k]["r"] for k in orders) <= f_count - 1 + m
                k = min(orders, key=lambda j: (facts[j]["r"], j))
                assert facts[k]["r"] <= 1 + (f_count - 1) // m
                assert facts[k]["b"] <= 2 + (f_count - 1) // m
                for j in range(1, n + 1):
                    assert facts[j]["p"] <= f_count + n - j
                # Set A=F/n and clear all denominators exactly.
                assert n * facts[k]["r"] <= 3 * f_count + n
                assert n * facts[k]["b"] <= 3 * f_count + 2 * n
                assert n * facts[k]["p"] <= (2 * f_count + n) * k

    fixtures = {}
    for word, k in [("0", 1), ("01010", 2), ("0010", 1), ("01", 1)]:
        fixtures[f"{word}:k={k}"] = audit_order(word, k)
    recurring = fixtures["01010:k=2"]
    assert recurring["r"] == recurring["d"] == 0
    assert recurring["terminal_outdegree"] == 1
    assert recurring["b"] == 1 and recurring["max_arc_length"] == 2
    assert set(terminal_degrees) == {0, 1, 2}
    assert decreasing_cases > 0

    receipt = {
        "status": "passed",
        "scope": "Finite graph identities and endpoints only; no verification of Assumption FT or any infinite Collatz claim.",
        "binary_word_lengths": [1, MAX_LENGTH],
        "words": words,
        "graph_order_cases": graph_cases,
        "order_selection_cases": scale_cases,
        "terminal_outdegree_counts": dict(sorted(terminal_degrees.items())),
        "decreasing_complexity_cases_including_final_empty_order": decreasing_cases,
        "fixtures": fixtures,
        "source": {
            "url": "https://rstation.ai/problems/collatz/papers/173",
            "version": 1,
            "sections_compared": [1, 3, 9],
            "deep_theorem_audit": "Separate ordinary proof audit in paper173/proof_review.json; not verified by this checker.",
        },
        "sha256": {
            filename: sha256((ROOT / filename).read_bytes()).hexdigest()
            for filename in ["README.md", "FACTOR_GRAPH_INTERFACE.md", "verify_factor_graph.py"]
        },
    }
    (ROOT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: receipt[key] for key in ["status", "words", "graph_order_cases", "order_selection_cases", "terminal_outdegree_counts"]}, sort_keys=True))


if __name__ == "__main__":
    main()
