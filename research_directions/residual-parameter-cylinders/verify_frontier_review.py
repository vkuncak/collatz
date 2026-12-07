#!/usr/bin/env python3
"""Independent replay of the bounded-suffix frontier review.

Uses direct extremal sums and naive last-sum enumeration; does not import the
prefix-suffix production driver or the parameter-cylinder production driver.

After integration, the default certificate is in the adjacent research
directory. In separate worktrees, supply --certificate with a relative or
absolute path. --check-only verifies the retained receipt without writing it.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


def verify(certificate_path: Path) -> dict:
    certificate_path = certificate_path.resolve()
    certificate = json.loads(certificate_path.read_text())
    counts = Counter()

    def check(name: str, value: bool) -> None:
        if not value:
            raise AssertionError(name)
        counts[name] += 1

    def v2(value: int) -> int:
        return (value & -value).bit_length() - 1

    r, L, n, p, s, k = 4, 163, 346, 16, 639, 9
    N = (1 << L) - 1
    H = (3 ** (L + 2) + 13) // 64
    b = v2(H)
    z = H >> b
    T0 = L + 6 + b
    U = [(3 ** (L + i + 2)).bit_length() - 1 - T0 for i in range(n + 1)]
    x, t = z, 0
    for letter in certificate["known_prefix_valuations"]:
        check("exact_prefix", v2(3 * x + 1) == letter)
        x = (3 * x + 1) >> letter
        t += letter
        check("exact_prefix", x >= N)
    m, u = n - p, s - t
    powers_three = [3 ** i for i in range(n + 1)]

    def upper(length: int, total: int) -> int:
        assert length <= total <= U[p + length] - t
        return powers_three[length - 1] + sum(
            powers_three[length - 1 - i]
            * (1 << min(U[p + i] - t, total - length + i))
            for i in range(1, length)
        )

    def lower(length: int) -> int:
        return powers_three[length] - (1 << length)

    def numerator(word: tuple[int, ...]) -> int:
        result = total = 0
        for letter in word:
            result = 3 * result + (1 << total)
            total += letter
        return result

    Y = int(certificate["terminal_candidate"])
    initial_D = (Y << u) - powers_three[m] * x
    check("certificate_identity",
          initial_D == int(certificate["required_middle_numerator"]))
    trace_by_path = {
        tuple(row["reverse_valuations"]): row
        for row in certificate["complete_rejection_tree"]
    }
    for path, row in trace_by_path.items():
        length, total, D, state = m, u, initial_D, Y
        for letter in path:
            w = total - letter
            check("certificate_exact_reverse",
                  (D - (1 << w)) % 3 == 0
                  and ((state << letter) - 1) % 3 == 0)
            D = (D - (1 << w)) // 3
            state = ((state << letter) - 1) // 3
            length -= 1
            total = w
            check("certificate_guards", state >= N and t + total <= U[p + length])
        check("certificate_node", (length, total) == (row["m"], row["u"]))
        check("certificate_node", lower(length) <= D <= upper(length, total))
        if D % 3 == 0:
            check("certificate_leaf",
                  row["reason"] == "remaining_endpoint_divisible_by_three")
            continue
        choices = []
        for w in range(length - 1, min(total - 1, U[p + length - 1] - t) + 1):
            remainder = D - (1 << w)
            if (remainder % 3 == 0
                    and lower(length - 1) <= remainder // 3 <= upper(length - 1, w)):
                choices.append(w)
        if row["reason"] == "branch":
            check("certificate_complete_branch",
                  choices == list(range(row["w_start"],
                                        row["w_stop_exclusive"], row["w_step"])))
            actual_children = {
                candidate for candidate in trace_by_path
                if len(candidate) == len(path) + 1 and candidate[:-1] == path
            }
            check("certificate_complete_branch",
                  actual_children == {path + (total - w,) for w in choices})
        else:
            check("certificate_leaf",
                  row["reason"] == "empty_last_sum_interval" and not choices)
    check("certificate_all_nodes", len(trace_by_path) == 9)

    rule = {1: 2, 2: 3, 4: 2, 5: 3, 7: 4, 8: 5}
    for residue, letter in rule.items():
        check("mod9_rule",
              pow(2, letter, 3) * residue % 3 == 1
              and pow(2, letter, 9) * residue % 9 != 1)
    raw_maximum = powers_three[n - 1] + sum(
        powers_three[n - 1 - i] * (1 << U[i]) for i in range(1, n)
    )
    linear_numerator = powers_three[n] * z
    Ystar = 2 * ((linear_numerator // (1 << s) + 1) // 2) + 1
    Jmax = (raw_maximum - (Ystar * (1 << s) - linear_numerator)) // (2 << s)
    Gamma = Fraction(3 ** (L + n + 2), 1 << (T0 + s))
    Lambda = Fraction(powers_three[m], 1 << u)
    A = Fraction(upper(m, u), 1 << u)
    bulk = []
    for J in range(Jmax + 1):
        Y = Ystar + 2 * J
        F = Y - Lambda * x
        if Y % 3 == 0 or not (1 + Lambda <= F <= A - Gamma * (7 * k - 1) / 3):
            continue
        state, reverse_total, reverse_word = Y, 0, []
        for depth in range(1, k + 1):
            letter = rule[state % 9]
            check("bulk_exact_inverse", ((state << letter) - 1) % 3 == 0)
            previous = ((state << letter) - 1) // 3
            check("bulk_exact_inverse",
                  previous % 2 == 1 and previous % 3 != 0 and previous >= state >= N)
            state = previous
            reverse_word.append(letter)
            reverse_total += letter
            length, total = m - depth, u - reverse_total
            D = (state << total) - powers_three[length] * x
            check("bulk_total_and_barrier", length <= total <= U[p + length] - t)
            check("bulk_middle_extrema", lower(length) <= D <= upper(length, total))
            check("bulk_ternary_frontier", D % 3 != 0)
        C = numerator(tuple(reversed(reverse_word)))
        length, total = m - k, u - reverse_total
        conditional_maximum = Fraction(
            powers_three[k] * upper(length, total) + (C << total), 1 << u)
        conditional_minimum = Fraction(
            powers_three[k] * lower(length) + (C << total), 1 << u)
        check("bulk_strict_bounds", conditional_minimum < F < conditional_maximum)
        check("bulk_cap_loss", A - conditional_maximum < Gamma * (7 * k - 1) / 3)
        bulk.append(J)

    return {
        "status": "passed",
        "scope": "Independent naive replay of the nine-node rejection certificate and direct bounded-inverse construction for the r4,p16,k9 symbolic bulk",
        "checks": dict(counts),
        "total_checks": sum(counts.values()),
        "rejection_tree_nodes": len(trace_by_path),
        "symbolic_bulk_count": len(bulk),
        "symbolic_bulk_J": bulk,
        "input_certificate": str(certificate_path),
    }


def main() -> None:
    component = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", type=Path,
        default=component.parent / "residual-prefix-suffix" / "r4_J73_rejection_certificate.json",
        help="Path to the sibling rejection certificate; relative paths use the working directory.")
    parser.add_argument("--output", type=Path,
                        default=component / "frontier_review_receipt.json")
    parser.add_argument("--check-only", action="store_true",
                        help="Compare substantive results with the retained receipt; do not write.")
    args = parser.parse_args()
    result = verify(args.certificate)
    if args.check_only:
        saved = json.loads(args.output.read_text())
        keys = ("status", "scope", "checks", "total_checks", "rejection_tree_nodes",
                "symbolic_bulk_count", "symbolic_bulk_J")
        assert all(result[key] == saved[key] for key in keys), "retained receipt differs"
    else:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items()
                      if key != "symbolic_bulk_J"}, indent=2))


if __name__ == "__main__":
    main()
