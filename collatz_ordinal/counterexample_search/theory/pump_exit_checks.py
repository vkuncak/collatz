"""Independent direct-orbit checks of the exact periodic-prefix exit formula."""

from __future__ import annotations

import json
from pathlib import Path

from compressed_cycles import affine_exact


def v2(nonzero: int) -> int:
    nonzero = abs(nonzero)
    assert nonzero > 0
    return (nonzero & -nonzero).bit_length() - 1


def direct_matching_bits(start: int, word: str, limit: int) -> int | None:
    n = start
    for step in range(limit):
        parity = n & 1
        if parity != int(word[step % len(word)]):
            return step
        n = (3 * n + 1) // 2 if parity else n // 2
    return None


def main():
    checked = 0
    cycle_checks = 0
    for length in range(1, 9):
        for code in range(1 << length):
            word = format(code, f"0{length}b")
            a, d, b = affine_exact(word)
            for n in (*range(1, 129), (1 << 71) + 1, (1 << 256) - 1,
                      (1 << 300) - 5, (1 << 511) + 12345):
                defect = (d - a) * n - b
                if defect == 0:
                    assert direct_matching_bits(n, word, 4 * length) is None
                    assert n in (1, 2)
                    cycle_checks += 1
                else:
                    predicted = v2(defect)
                    assert direct_matching_bits(n, word, predicted + 1) == predicted
                checked += 1
    family_checks = []
    for repetitions in (1, 2, 3, 10, 100, 1000):
        n = (1 << (3 * repetitions)) - 5
        endpoint = pow(9, repetitions) - 5
        actual = n
        for index in range(3 * repetitions):
            assert (actual & 1) == int("110"[index % 3])
            actual = (3 * actual + 1) // 2 if actual & 1 else actual // 2
        assert actual == endpoint and actual % 2 == 0
        assert direct_matching_bits(n, "110", 3 * repetitions + 1) == 3 * repetitions
        family_checks.append({"r": repetitions, "n_bit_length": n.bit_length(),
                              "endpoint_bit_length": endpoint.bit_length(),
                              "matching_bits": 3 * repetitions,
                              "next_parity": 0})
    record = {"theorem": "For T=(2^k-3^s)*n-B != 0, initial matching bits with w^infinity equal v2(T).",
              "word_lengths_through": 8, "word_input_pairs_checked": checked,
              "integer_cycle_controls": cycle_checks,
              "explicit_family": "n=2^(3r)-5; after (110)^r, endpoint=9^r-5; next parity=0",
              "family_direct_checks": family_checks, "status": "passed"}
    path = Path(__file__).with_name("pump_exit_results.json")
    path.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
