"""Independent elementary replay of the GMP binary-splitting evaluator."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import random
import subprocess
import time

HERE = Path(__file__).resolve().parent


def construct(encoding: str) -> int:
    parts = encoding.split(":")
    kind = parts[0]
    if kind == "integer":
        return int(parts[1])
    if kind == "mersenne":
        return (1 << int(parts[1])) - 1
    if kind == "nines":
        return 10 ** int(parts[1]) - 1
    if kind == "repunit":
        return (10 ** int(parts[1]) - 1) // 9
    if kind == "defect":
        return (1 << int(parts[1])) - int(parts[2])
    if kind == "reset":
        numerator = (1 << (6 * int(parts[1]) + 2)) - 13
        assert numerator % 9 == 0
        return numerator // 9
    if kind == "repeat":
        return int(parts[1] * int(parts[2]), 2)
    if kind == "lift":
        word, depth = parts[1], int(parts[2])
        a, b, d = 1, 0, 1
        for bit in word:
            if bit == "1":
                a, b = 3 * a, 3 * b + d
            d *= 2
        assert a > d
        mod = 1 << depth
        return (-b * pow(a - d, -1, mod)) % mod or mod
    raise ValueError(encoding)


def elementary(n: int) -> tuple[int, int]:
    steps = odd = 0
    while n != 1:
        assert steps < 1_000_000, "verification limit exhausted"
        if n & 1:
            n = (3 * n + 1) // 2
            odd += 1
        else:
            n //= 2
        steps += 1
    return steps, odd


def main() -> None:
    started = time.monotonic()
    rng = random.Random(20261206)
    encodings = [f"integer:{n}" for n in (2, 3, 7, 27, 703, 927, 99999, 100001)]
    encodings += [f"integer:{rng.getrandbits(b) | (1 << (b - 1)) | 3}" for b in (74, 128, 257, 1024) for _ in range(20)]
    encodings += [f"{kind}:{p}" for kind in ("mersenne", "nines", "repunit") for p in (75, 127, 256, 1000)]
    encodings += [f"repeat:{block}:100" for block in ("1011", "11011", "11100011", "1110111")]
    encodings += [f"reset:{j}" for j in (6, 38, 102, 518)]
    encodings += [f"defect:{p}:{c}" for p in (75, 256, 1000) for c in (5, 17)]
    encodings += [f"lift:{word}:2048" for word in ("110", "111001", "110110", "111110100")]
    for encoding in encodings:
        n = construct(encoding)
        actual = json.loads(subprocess.check_output([str(HERE / "large_patterns"), encoding, "15"], text=True))
        expected_steps, expected_odd = elementary(n)
        assert actual["status"] == "reached_one", actual
        assert actual["initial_bits"] == n.bit_length()
        assert actual["shortcut_steps"] == expected_steps, (encoding, actual, expected_steps)
        assert actual["odd_steps"] == expected_odd, (encoding, actual, expected_odd)
        assert actual["ordinary_steps"] == expected_steps + expected_odd
        assert int(actual["input_mod_1000000007"]) == n % 1000000007
    result = {
        "status": "passed",
        "independent_elementary_trajectory_checks": len(encodings),
        "seed": 20261206,
        "compared": ["initial integer bit length and residue", "exact stopped shortcut count", "exact odd-step count", "exact ordinary count", "endpoint one"],
        "source_sha256": hashlib.sha256((HERE / "large_patterns.cpp").read_bytes()).hexdigest(),
        "elapsed_seconds": time.monotonic() - started,
    }
    (HERE / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
