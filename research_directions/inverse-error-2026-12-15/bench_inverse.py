"""Time the complete screens in a different order on each pass."""
from statistics import median
import subprocess
import sys

# (max inverse odd steps, initial odd budget, switches)
# switch 1 = delete the initial 1^a00 pattern, 2 = prune prefixes as well.
CASES = [(0, 2, 1), (1, 2, 3), (2, 2, 3), (4, 2, 3), (8, 2, 1),
         (8, 2, 3), (8, 8, 3), (12, 2, 3), (0, 8, 1)]


def run(binary, k, b, case):
    args = (k, b, *case)
    result = subprocess.check_output([binary, *map(str, args)], text=True)
    fields = result.strip().split()
    assert tuple(map(int, fields[:5])) == args and len(fields) == 15
    assert fields[10:12] == ['0', '0'], fields
    return tuple(map(int, fields[5:10])), tuple(map(float, fields[12:]))


def compare(n, binary):
    records = {}
    timings = {c: [] for c in CASES}
    for i in range(n):
        for case in CASES[i % len(CASES):] + CASES[:i % len(CASES)]:
            counts, times = run(binary, 32, 20, case)
            assert records.setdefault(case, counts) == counts
            timings[case].append(times)
    print('J P mode leaves calls sum_mod_2^64 table_B build_payload_B build_ms scan_ms total_ms')
    for case in CASES:
        t = [f'{1000*median(values):.3f}' for values in zip(*timings[case])]
        print(*case, *records[case], *t)


if __name__ == '__main__':
    compare(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
            sys.argv[2] if len(sys.argv) > 2 else './inverse')
