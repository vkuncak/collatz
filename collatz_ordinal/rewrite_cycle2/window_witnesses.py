"""Check finite-window feature collisions along actual Collatz rewrites.

The explicit witnesses rule out window-frequency-only ranks through the
stated order. No assertion is made for arbitrary window length, and no
witness is asserted globally shortest.
"""
from collections import Counter
from pathlib import Path
import json
from collatz_ordinal.rewriting.rules import (
    admin_potential, counts, decode, encode_binary, exact_ten_rank, rewrites, shortcut,
)
from .quotient import binary_macrostep

# (maximum window length, initial integer, number of shortcut steps, endpoint)
WITNESSES = (
    (1, 14, 2, 11),
    (2, 38, 3, 44),
    (3, 2683, 3, 3019),
    (4, 12198, 8, 11582),
    (5, 319911, 65, 316295),
)


def window_profile(word: str, maximum: int) -> tuple:
    """All substring-frequency tables for lengths 1..maximum, markers included."""
    if type(maximum) is not int or maximum < 1:
        raise ValueError("maximum window length must be positive")
    return tuple(
        tuple(sorted(Counter(word[i:i + length] for i in range(len(word) - length + 1)).items()))
        for length in range(1, maximum + 1)
    )


def check_witness(maximum: int, start: int, steps: int, endpoint: int) -> dict:
    if type(steps) is not int or steps <= 0:
        raise ValueError("a positive number of shortcut steps is required")
    initial = encode_binary(start)
    word = initial
    arithmetic_trajectory = [start]
    full_trace = []
    for _ in range(steps):
        n = decode(word)
        if n <= 1:
            raise ValueError("the proposed trajectory crosses terminal 1")
        final, macro = binary_macrostep(n)
        for step in macro:
            if step.before != word or step not in rewrites(word):
                raise AssertionError("invalid reconstructed rewrite step")
            full_trace.append({"rule": step.rule.name, "before": word, "after": step.after})
            word = step.after
        if word != final:
            raise AssertionError("macrostep result mismatch")
        arithmetic_trajectory.append(decode(word))
    if decode(word) != endpoint:
        raise ValueError("incorrect claimed arithmetic endpoint")
    if initial == word or window_profile(initial, maximum) != window_profile(word, maximum):
        raise ValueError("claimed feature collision fails")
    return {
        "window_order": maximum,
        "start": start,
        "endpoint": endpoint,
        "shortcut_steps": steps,
        "rewrite_steps": len(full_trace),
        "initial_word": initial,
        "final_word": word,
        "arithmetic_trajectory": arithmetic_trajectory,
        "common_window_profile": {str(i + 1): dict(table) for i, table in enumerate(window_profile(word, maximum))},
        "first_distinguishing_window_length": next(
            j for j in range(1, len(word) + 1)
            if window_profile(initial, j) != window_profile(word, j)
        ),
        "endpoint_admin_potentials": [admin_potential(initial), admin_potential(word)],
        "endpoint_ten_ranks": [exact_ten_rank(initial), exact_ten_rank(word)],
        "endpoint_inversions": [counts(initial).i, counts(word).i],
        "equal_prefix_and_suffix_of_length_k_minus_one": (
            maximum == 1 or (initial[:maximum - 1] == word[:maximum - 1]
                             and initial[-maximum + 1:] == word[-maximum + 1:])
        ),
        "full_rewrite_trace": full_trace,
    }


def main() -> None:
    cases = [check_witness(*case) for case in WITNESSES]
    target = Path(__file__).with_name("witnesses.json")
    target.write_text(json.dumps({
        "scope": "Explicit window-frequency barriers through length5; no claim for all finite window lengths; no global minimality claim.",
        "witnesses": cases,
    }, indent=2) + "\n")
    summary = [{key: value for key, value in case.items()
                if key in ("window_order", "start", "endpoint", "shortcut_steps", "rewrite_steps", "initial_word", "final_word")}
               for case in cases]
    print(json.dumps({"output": str(target), "witnesses": summary}, indent=2))


if __name__ == "__main__":
    main()
