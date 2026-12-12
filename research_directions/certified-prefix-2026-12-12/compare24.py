#!/usr/bin/env python3
"""Compare uncompressed masks from check_inverse24.cpp and collatz-sieve."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from sys import argv


def read(path, digest):
    raw = Path(path).read_bytes()
    if len(raw) != 2**21 or sha256(raw).hexdigest() != digest:
        raise ValueError(f"Unexpected bitmap {path}")
    print(digest, sum(b.bit_count() for b in raw))
    return raw


def hard_row(general):
    # Require ratio at least 9/4 from step two onward. Keep only
    # low residues that also survive the complete 24-step search.
    row = Counter()
    for j, byte in enumerate(general):
        while byte:
            i = (byte & -byte).bit_length()-1
            byte &= byte-1
            y = 8*j+i
            # Finish testing even the end of the initial run by time 24.
            # The inverse mask already excludes every 1^a00 with a<=22.
            a = ((y+1) & -(y+1)).bit_length()-1
            if a > 22:
                continue
            assert 3**a*((y+1) >> a)%4 != 1
            o = 0
            for t in range(1, 25):
                o += y%2
                y = (3*y+1)//2 if y%2 else y//2
                if t >= 2 and 4*3**o < 9*2**t:
                    break
            else:
                row[o] += 1
    return row


def lower_bound(general):
    row = hard_row(general)
    print("hard residues by odd count at 24", sorted(row.items()))
    for j in range(25, 62):
        new = Counter()
        for o, ways in row.items():
            for t in (o, o+1):
                if 4*3**t >= 9*2**j:
                    new[t] += ways
        row = new
    n = sum(ways for o, ways in row.items() if 4*3**o >= 9*2**64)
    print("hard 61-bit prefixes with eight lifts", n)
    assert min(sum((r+q*2**61)%9 not in (2, 4, 5, 8) for q in range(8))
               for r in range(9)) == 4
    print("lower bound after initial mod 9", 4*n)


if __name__ == "__main__":
    equal = read(argv[1], "9eb2620d56bfd8045f07c09300300163125c0b955c93171909b4709a60eb4de7")
    general = read(argv[2], "71c67342a0fced0e7f3b4abb6a0d032c0a60167b165171ec18c5189ace16178f")
    if len(argv) > 3:
        h2 = read(argv[3], "266d78791594274ccc1b4415444ce3afd0eff3ae66821c759ab8d470c873ff9a")
        if any((g & ~h) or (h & ~e) for g, h, e in zip(general, h2, equal)):
            raise ValueError("Expected nested masks")
        print("general subset of h2 subset of equal")
        extra = [8*j+i for j, (g, h) in enumerate(zip(general, h2))
                 if h != g for i in range(8) if ((g^h) >> i)&1]
        print("extra removals", len(extra), "first", extra[0],
              "passing initial mod 9 in first block",
              sum(x%9 not in (2, 4, 5, 8) for x in extra))
    lower_bound(general)
