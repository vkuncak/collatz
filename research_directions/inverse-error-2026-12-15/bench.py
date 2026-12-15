"""Compare the four screens on identical 32-bit convergence workloads."""
import statistics
import subprocess
import sys


def sample(k, b, z, mode, smaller):
    line = subprocess.check_output(
        ['./screen', *map(str, (k, b, z, mode, smaller))], text=True)
    fields = line.split()
    assert list(map(int, fields[:4])) == [k, b, smaller, mode]
    return tuple(map(int, fields[4:8])), tuple(map(float, fields[8:]))


def benchmark(n):
    print('smaller mode z leaves calls checksum bytes build_ms scan_ms total_ms')
    for smaller in (0, 1):
        cases = [(0, 6), (1, 6), (2, 6), (3, 11)]
        measurements = {m: [] for m, _ in cases}
        counts = {}
        for i in range(n):
            for mode, z in cases[i%4:]+cases[:i%4]:
                res, timings = sample(32, 20, z, mode, smaller)
                assert counts.setdefault(mode, res) == res
                measurements[mode].append(timings)
        assert counts[1][:3] == counts[2][:3] == counts[3][:3]
        for mode, z in cases:
            m = [statistics.median(ts) for ts in zip(*measurements[mode])]
            print(smaller, mode, z, *counts[mode], *m, flush=True)


if __name__ == '__main__':
    benchmark(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
