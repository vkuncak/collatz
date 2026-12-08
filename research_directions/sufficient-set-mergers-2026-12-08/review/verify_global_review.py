#!/usr/bin/env python3
"""Independent checks of the published hitting premise and S-merger interface."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
GLOBAL = HERE.parent / "global"
COUNTS = Counter()
PDF_HASH = "84f8274c630c73d0886b5352dfcd261a6f9d027a9d474ab0e422234e17a78d8a"
RENDER_HASHES = {
    "16": "2f66e4de3f403baeffb622e2eb87baa70f07da643c1b918b8167a782ca5a9917",
    "22": "d985fe5d8b58f504745af1e4fcd9c51777a3ebd783f0d4f1cd77afbc1d7e4b2a",
    "23": "b915b95c29c5a8acaeb4f77386d5b99f46c9297ed74e2650c43962cd08ffd0e6",
}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def iterate(n, steps):
    for _ in range(steps):
        n = T(n)
    return n


def graph_controls():
    # Derive the colored edges from actual positive representatives modulo54,
    # independently of the author's modular inverse-two implementation.
    edges = {}
    for residue in range(27):
        for parity in (0, 1):
            n = residue if residue > 0 else 27
            if n % 2 != parity:
                n += 27
            target = T(n) % 27
            check(n % 27 == residue and n % 2 == parity
                  and T(n + 54) % 27 == target,
                  "positive_representative_colored_edges")
            edges[residue, parity] = target
    units = {r for r in range(27) if r % 3}
    check(all(edges[r, bit] in units for r in units for bit in (0, 1)),
          "unit_graph_is_forward_closed")
    remaining = units - {20}
    for residue in (10, 5, 16):
        check(not any(target == residue for (r, _), target in edges.items()
                      if r in remaining),
              "eventual_transient_chain_pruning")
        remaining.remove(residue)
    check(edges[13, 0] == edges[13, 1] == 20
          and edges[26, 0] == 13 and edges[26, 1] == 26,
          "forced_exit_and_odd_self_loop")
    remaining -= {13, 26}
    inside = [(r, bit, target) for (r, bit), target in edges.items()
              if r in remaining and target in remaining]
    check(len(remaining) == 12 and len(inside) == 19,
          "complete_residual_graph_size")

    # Recover the least nonnegative potential by relaxation, not by loading
    # the author's table. No positive cycle is silently assumed absent.
    potential = {r: 0 for r in remaining}
    for rounds in range(1, 13):
        previous = potential
        potential = {
            r: max([previous[r]] +
                   [2 * bit - 1 + previous[target]
                    for source, bit, target in inside if source == r])
            for r in remaining
        }
        if potential == previous:
            break
    expected = {r: 2 if r in {1, 7, 19, 25}
                else 1 if r in {2, 11, 14, 23} else 0
                for r in remaining}
    check(rounds == 3 and potential == expected,
          "independently_recovered_residual_potential")
    check(all(2 * bit - 1 <= potential[r] - potential[target]
              for r, bit, target in inside),
          "complete_recovered_potential_inequality")

    cycles = []
    for start in sorted(remaining):
        def visit(r, path, labels):
            for source, bit, target in inside:
                if source != r:
                    continue
                if target == start:
                    cycles.append((tuple(path), tuple(labels + [bit])))
                elif target > start and target not in path:
                    visit(target, path + [target], labels + [bit])
        visit(start, [start], [])
    check(len(cycles) == 10, "independent_simple_cycle_enumeration")
    for path, labels in cycles:
        check(len(labels) == len(path) and 2 * sum(labels) <= len(labels),
              "every_simple_cycle_has_at_most_half_odd_edges")

    maximum_odd = {r: 0 for r in remaining}
    for length in range(25):
        check(max(2 * odd - length for odd in maximum_odd.values()) <= 2,
              "finite_path_precision_and_parity_boundary")
        maximum_odd = {
            r: max(maximum_odd[target] + bit
                   for source, bit, target in inside if source == r)
            for r in remaining
        }
    check(F(5, 3) * F(1, 2) == F(5, 6) < 1
          and F(3 * 3 + 1, 2 * 3) == F(5, 3),
          "exact_positive_tail_contraction")
    check(F(T(1), 1) > F(5, 3) and T(T(1)) == 1,
          "trivial_cycle_excluded_from_contraction")

    # Residue26 can recur many times, but only along a finite odd run.
    for length in (1, 2, 5, 17, 100):
        incoming = 27 * 2 ** length - 1
        states = [incoming]
        for _ in range(length):
            states.append(T(states[-1]))
        check(all(n % 27 == 26 for n in states)
              and all(n % 2 for n in states[:-1])
              and states[-1] == 27 * 3 ** length - 1,
              "long_finite_residue26_odd_runs")
        check(states[-1] % 2 == 0 and T(states[-1]) % 27 == 13
              and T(T(states[-1])) % 27 == 20,
              "residue26_forced_eventual_selected_hit")
    return {
        "recovered_potential": potential,
        "relaxation_rounds_including_final_stationary_round": rounds,
        "simple_cycles": [{"vertices": list(path), "odd_edges": sum(labels),
                           "length": len(labels)} for path, labels in cycles],
    }


def membership_controls():
    # These are algebraic guard controls, not claims that arbitrary triples
    # (A,D,B) arise from chronological Collatz words.
    for A in (1, 2, 3, 8, 16):
        for D in (1, 3, 6, 27, 48):
            for B in (-64, -1, 0, 20, 27):
                constant = 20 * A + B - 20 * D
                equivalences = []
                for k in range(21):
                    x, numerator = 27 * k + 20, A * (27 * k + 20) + B
                    rational = F(numerator, D)
                    guard = ((numerator - 20 * D) % (27 * D) == 0
                             and 0 < numerator < D * x)
                    direct = (rational.denominator == 1
                              and rational.numerator % 27 == 20
                              and 0 < rational < x)
                    index_guard = False
                    if constant % 27 == 0:
                        ell = F(A * k + constant // 27, D)
                        index_guard = ell.denominator == 1 and 0 <= ell < k
                    equivalences.append(guard == direct == index_guard)
                check(all(equivalences), "unreduced_membership_and_index_equivalence")

    x, y = 290, 47
    check((8 * x - 64 - 20 * 48) % (27 * 48) == 0
          and (8 * x - 64) // 48 == y and 0 < y < x,
          "raw_guard_without_chronology_negative_control")
    check(x % 16 != 0 and y % 8 != 4
          and iterate(x, 4) == 164 != 161 == iterate(y, 3),
          "raw_guard_without_chronology_negative_control")

    def affine_word(constant, slope, word):
        history = [(constant, slope)]
        for parity in word:
            if constant % 2 != parity or slope % 2:
                raise AssertionError("nonuniform chronological affine guard")
            constant, slope = (
                (constant // 2, slope // 2) if parity == 0
                else ((3 * constant + 1) // 2, 3 * slope // 2)
            )
            history.append((constant, slope))
        return history

    source = affine_word(128, 1296, (0, 0, 0, 0))
    smaller = affine_word(20, 216, (0, 0, 1))
    check(source[-1] == smaller[-1] == (8, 81),
          "uniform_two_arm_affine_chronology")
    check(128 - 20 == 108 > 0 and 1296 - 216 == 1080 > 0
          and (128 - 20) // 27 == 4 and 1296 // 27 == 48
          and 216 // 27 == 8,
          "uniform_two_arm_indices_and_size")
    class_test = []
    for k in range(192):
        x = 27 * k + 20
        y = F(x - 8, 6)
        valid = (x % 16 == 0 and y.denominator == 1
                 and y.numerator % 8 == 4 and y.numerator % 27 == 20
                 and 0 < y < x)
        class_test.append(valid == (k % 48 == 4))
    check(all(class_test), "complete_two_arm_template_class")
    path = [128]
    while path[-1] != 1:
        path.append(T(path[-1]))
    check([n for n in path if n % 27 == 20] == [128]
          and iterate(128, 4) == iterate(20, 3) == 8,
          "merger_without_forward_selected_return")
    return {"source_affine_states": source, "smaller_affine_states": smaller,
            "invalid_formal_control": {"x": 290, "y": 47,
                                       "actual_endpoints_at_claimed_lengths": [164, 161]}}


def base_and_translation_controls():
    path = [20]
    for _ in range(6):
        path.append(T(path[-1]))
    check(path == [20, 10, 5, 8, 4, 2, 1],
          "selected_induction_base")
    check((2 ** 1 - 1) % 3 == 1 and (2 ** 2 - 1) % 3 == 0
          and pow(2, 2, 3) == 1,
          "Mersenne_sources_do_not_cover_S")
    totals = (0, 4, 7, 10, 11, 15)
    C5 = 13 * 3 ** 5 + 128 * sum(3 ** (4 - i) * 2 ** totals[i]
                                  for i in range(5))
    check(C5 == 871639
          and C5 * pow(2 ** 21, -1, 27) % 27 == 20,
          "independent_ordered_prefix_translation")
    L = 163
    z = (3 ** (L + 2) + 13) // 128
    selected_numerator = 3 ** (L + 7) + C5
    check(selected_numerator % 2 ** 21 == 0
          and selected_numerator // 2 ** 21 == iterate(z, 14)
          == iterate(2 * z, 15),
          "inherited_prefix_translation_actual_base_clock")
    check(z % 27 == 2 and selected_numerator // 2 ** 21 % 27 == 20,
          "source_residue_and_selected_checkpoint_are_distinct")


def main():
    graph = graph_controls()
    merger = membership_controls()
    base_and_translation_controls()
    controls = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "graph": graph, "merger": merger,
        "scope": {
            "finite_graph_reconstructs_known_hitting_conclusion": True,
            "complete_guarded_template_class_checked": "k=4 modulo48",
            "universal_smaller_S_merger_coverage_proved": False,
            "raw_algebraic_triples_claimed_to_be_actual_words": False,
            "actual_old_source_control_is_only_r4": True,
            "historical_suite_or_Lean_replay": False,
        },
    }
    controls_path = HERE / "global_review_controls.json"
    controls_path.write_text(json.dumps(controls, indent=2, sort_keys=True) + "\n")

    canonical = json.loads((GLOBAL / "validation.json").read_text())
    if canonical["status"] != "passed":
        raise AssertionError("canonical status")
    bound = set()
    for relative, expected in canonical["sha256"].items():
        path = ROOT / relative
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise AssertionError("canonical binding mismatch: " + relative)
        bound.add(path)
    bound.update({GLOBAL / "validation.json", HERE / "global_review.md",
                  Path(__file__).resolve(), controls_path})

    audit = json.loads((GLOBAL / "primary_source_audit.json").read_text())
    if (audit["pdf_sha256"] != PDF_HASH
            or audit["render_sha256"] != RENDER_HASHES
            or audit["directly_viewed_printed_pages"] != [16, 22, 23]):
        raise AssertionError("primary inspection metadata changed")
    primary = ROOT / "research_report/build/sufficient-set-next/primary"
    local_primary_checks = {}
    targets = {"monks-1204.3904v2.pdf": PDF_HASH}
    targets.update({f"monks-page-{page}.png": digest
                    for page, digest in RENDER_HASHES.items()})
    for name, expected in targets.items():
        path = primary / name
        if path.is_file():
            if sha256(path.read_bytes()).hexdigest() != expected:
                raise AssertionError("primary local bytes changed: " + name)
            local_primary_checks[name] = "matched"
        else:
            local_primary_checks[name] = "not locally present; original inspection retained"
    for path in bound:
        if path.suffix in (".md", ".tex", ".py") and any(
                b < 32 and b not in (9, 10, 13) for b in path.read_bytes()):
            raise AssertionError("unexpected control character: " + str(path))
    receipt = {
        "status": "accepted_with_stated_hypotheses",
        "independent_assertions": controls["assertions"],
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in sorted(bound)},
        "canonical_receipt": {
            "assertions_inspected_not_added": canonical["assertions"],
            "input_hash_entries_checked": len(canonical["sha256"]),
            "author_driver_replayed_by_this_review": False,
        },
        "primary_inspection": {
            "reviewer": "source_inverse",
            "pdf_sha256": PDF_HASH,
            "actual_local_images_directly_viewed_at_review": [16, 22, 23],
            "image_sha256": RENDER_HASHES,
            "title_page_version_header_read_by_text_extraction": True,
            "whole_paper_visually_inspected": False,
            "automated_rerun_is_a_new_visual_inspection": False,
            "local_hash_checks_this_run": local_primary_checks,
        },
        "resolved_wording": [
            "The report fragment now starts the contraction on the eventual residual tail, with x its initial state."
        ],
        "limitations": [
            "The published theorem supplies forward and cycle sufficiency, not size-ordered merger coverage.",
            "The finite potential verifies a known hitting theorem; it is not a new proof of Collatz.",
            "The induction is conditional on every nonbase S member having a smaller S merger.",
            "No external peer review, whole-paper audit, historical-suite replay or Lean replay is claimed.",
        ],
    }
    (HERE / "global_review.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"],
                      "independent_assertions": controls["assertions"],
                      "bindings": len(receipt["sha256"]),
                      "canonical_hashes_checked": len(canonical["sha256"]),
                      "primary_images_directly_viewed_at_review": [16, 22, 23]},
                     sort_keys=True))


if __name__ == "__main__":
    main()
