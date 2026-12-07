#!/usr/bin/env python3
"""Read verified actual parity runs or extract an exact finite bit string."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path

from trajectories import decode_runs


HERE = Path(__file__).resolve().parent


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("runs", "bits"))
    parser.add_argument("--r", type=int, required=True)
    parser.add_argument("--start", type=int, default=0,
                        help="Zero-based step offset, or phase offset for runs.")
    parser.add_argument("--length", type=int, default=256,
                        help="Number of parity bits, or number of phase records.")
    parser.add_argument("--canonical", action="store_true",
                        help="For bits, measure start after the common H_r checkpoint.")
    parser.add_argument("--plain", action="store_true", help="For bits, emit only the bit string.")
    args = parser.parse_args()
    if args.start < 0 or args.length < 0:
        parser.error("start and length must be nonnegative")
    receipt = json.loads((HERE / "receipt.json").read_text())
    rows = {row["r"]: row for row in receipt["cases"]}
    if args.r not in rows:
        parser.error("r is not in the stored receipt")
    row = rows[args.r]
    raw = gzip.decompress((HERE / row["phase_trace"]["path"]).read_bytes())
    assert hashlib.sha256(raw).hexdigest() == row["phase_trace"]["uncompressed_sha256"]
    iterator = decode_runs(raw)
    assert next(iterator) == (args.r, row["L"])
    if args.kind == "runs":
        if args.canonical or args.plain:
            parser.error("canonical and plain apply only to bit extraction")
        records = []
        for index, (odd, even) in enumerate(iterator):
            if args.start <= index < args.start + args.length:
                records.append({"phase": index + 1, "odd": odd, "even": even})
            if index >= args.start + args.length:
                break
        print(json.dumps({"r": args.r, "L": row["L"], "maximal_phases": records}, indent=2))
        return

    start = args.start + (row["L"] + 6 if args.canonical else 0)
    end = start + args.length
    source = "verified maximal-phase trace"
    if end > row["recorded_steps"]:
        if args.canonical and args.start + args.length <= 256:
            value = row["canonical_tail_first_256_bits"][args.start:args.start + args.length]
            source = "independent 256-step elementary replay from the actual H_r checkpoint"
        else:
            parser.error("requested interval exceeds the stored trajectory")
    else:
        output, position = [], 0
        for odd, even in iterator:
            for bit, length in (("1", odd), ("0", even)):
                left, right = max(start, position), min(end, position + length)
                if right > left:
                    output.append(bit * (right - left))
                position += length
            if position >= end:
                break
        value = "".join(output)
    assert len(value) == args.length
    if args.plain:
        print(value)
    else:
        print(json.dumps({"r": args.r, "start_step": start, "length": args.length,
                          "source": source, "bits": value}, indent=2))


if __name__ == "__main__":
    main()
