"""Regenerate bounded evidence; universal claims are proved in REPORT.md."""
import itertools
import json
from pathlib import Path
from .certificate import full_certificate, check_natural_rule
from .rules import (
    DIGITS, FULL_RULES, TEN_RULES, counts, decode, encode_binary, rewrites,
    natural_potential, normalize_admin, admin_potential, exact_ten_rank,
    shortcut, odd_rank_increase,
)


def full_run(word, strategy, budget=100_000):
    current, steps, arithmetic = word, 0, []
    while steps < budget:
        choices = rewrites(current)
        if not choices:
            return {"status": "terminated", "steps": steps, "final": current, "arithmetic": arithmetic}
        step = choices[0] if strategy == "leftmost" else choices[-1]
        if step.rule.kind != "administrative":
            arithmetic.append(decode(current))
        current = step.after
        steps += 1
    return {"status": "budget_exhausted", "steps": steps, "final": current, "arithmetic": arithmetic}


def run():
    certificate = full_certificate()
    canonical_words, transitions = 0, 0
    admin_max = {"steps": 0, "word": "LR", "integer": 1}
    for length in range(6):
        for digits in itertools.product(DIGITS, repeat=length):
            word = "L" + "".join(digits) + "R"
            canonical_words += 1
            steps = admin_potential(word)
            if steps > admin_max["steps"]:
                admin_max = {"steps": steps, "word": word, "integer": decode(word)}
            for step in rewrites(word):
                transitions += 1
                if step.rule in TEN_RULES:
                    assert exact_ten_rank(step.after) == exact_ten_rank(word) - 1
                else:
                    assert exact_ten_rank(step.after) - exact_ten_rank(word) == odd_rank_increase(decode(word))
    full_cases, max_full = [], {"integer": 1, "steps": 0}
    for n in range(1, 201):
        word = encode_binary(n)
        left, right = full_run(word, "leftmost"), full_run(word, "rightmost")
        assert left["status"] == right["status"] == "terminated"
        assert left["final"] == right["final"] == "LR"
        assert left["steps"] == right["steps"]
        assert left["arithmetic"] == right["arithmetic"]
        cost = exact_ten_rank(word) + sum(odd_rank_increase(x) + 1 for x in left["arithmetic"] if x % 2)
        assert cost == left["steps"]
        if cost > max_full["steps"]:
            max_full = {"integer": n, "steps": cost}
        if n in (1, 2, 3, 5, 27, 97, 199):
            full_cases.append({"integer": n, "rewrites": cost, "shortcut_steps": len(left["arithmetic"])})
    accepted_templates = [
        {"quadratic": a, "linear": c}
        for a in range(4) for c in range(7)
        if all(check_natural_rule(r, a, c)["accepted"] for r in TEN_RULES)
    ]
    collision = [{"word": w, "decoded": decode(w), "counts": counts(w), "natural_potential": natural_potential(w),
                  "exact_ten_rank": exact_ten_rank(w)} for w in ("L0R", "LtR", "L2R")]
    result = {
        "scope": "Finite regression evidence only; universal mathematical proofs in REPORT.md; no global Collatz conclusion.",
        "symbolic_certificate": certificate,
        "canonical_words_through_interior_length_5": canonical_words,
        "one_step_transitions_checked": transitions,
        "largest_admin_cost_in_enumeration": admin_max,
        "full_rewrite_starts_checked": 200,
        "schedules": ["leftmost", "rightmost"],
        "largest_full_rewrite_cost": max_full,
        "selected_full_runs": full_cases,
        "count_only_collision": collision,
        "symbol_frequencies_and_inversions_collision": [
            {"word": w, "decoded": decode(w), "inversions": counts(w).i,
             "frequencies": {c: w.count(c) for c in "Lft012R"}}
            for w in ("LttfR", "LttR", "Lt2R", "L2tR", "LfttR")
        ],
        "accepted_natural_templates_in_grid_a_0_3_c_0_6": accepted_templates,
    }
    target = Path(__file__).with_name("results.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(target), "canonical_words": canonical_words, "transitions": transitions,
                      "max_admin": admin_max, "max_full": max_full, "selected_full_runs": full_cases}, indent=2))


if __name__ == "__main__":
    run()
