"""Exact sufficient sets and matching obstruction certificates for GRAPH.md."""
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Each entry gives target indices modulo m and a packing of expanding walks.
# The words are read in chronological order, 0 for even and 1 for odd.
CASES = {
    2: ([0, 1], "011101 101"),
    3: ([0, 2], "1101 101"),
    4: ([0, 1, 2, 3], "001111101 1101 011101 101"),
    6: ([0, 3, 5], "011101 1101 101"),
    8: (list(range(8)), "001111101 11101 010111101 100111101 00011111101 1101 011101 101"),
    9: ([0, 6, 8], "1101 11101 101"),
    12: ([0, 3, 6, 9, 11], "001111101 100111101 011101 1101 101"),
    18: ([0, 6, 9, 15, 17], "011101 0111101 1101 11101 101"),
    27: ([6, 9, 15, 18, 24, 26], "111101 1101 111100 011101 11101 101"),
    81: ([6, 9, 17, 18, 24, 33, 36, 42, 60, 71, 78, 80],
         """111101 011101 11101 1111100 1101 111100 1111101 0111101 101
            011011101 10011101101 01011101101"""),
    243: ([6, 9, 18, 24, 33, 36, 42, 60, 71, 87, 90, 99, 105, 114, 117,
           141, 150, 159, 168, 179, 186, 195, 198, 204, 206, 222, 233, 240, 242],
          """111101 11101 1111100 111100 11111101 01111101 011101 11111100
             010111101 100111101 011111100 1101 1111101 0111101 101
             01010110111101 10100111101 00111011101 10101111100 01110101101
             10011101101 01110011101 11010111100 01101111100 01011101101
             11010101101 11001101101 00101110111 11100101101"""),
    729: ([6, 9, 18, 24, 33, 36, 42, 60, 71, 87, 90, 99, 105, 117, 141, 159,
           186, 198, 204, 222, 233, 240, 249, 260, 261, 267, 276, 285, 303, 323,
           330, 333, 342, 348, 360, 384, 402, 411, 422, 429, 438, 441, 465, 483,
           485, 492, 495, 510, 519, 522, 528, 546, 573, 576, 584, 585, 591, 603,
           627, 654, 681, 684, 690, 708, 726, 728],
          """111100 11111101 01111101 11111100 01010111101 1101 011111101
             0111101 11101 111111100 0101111101 011101 0111111100 010111101
             01100111101 01011111100 1111101 111101 1111100 111111101
             10001111101 001111101 100111101 011111100 1001111101 101
             011011111100 11101010101011101 01110100111101 110101101
             11110100101 01011101101 01100101111101 01111100101 11101010101101
             110111100 11101011100 10011101101 110011101 11110001011101
             11010101111100 011101101 011010111101 01011011101 00110111101
             01111001101 11010101011101 11111001100 11100011101 10100111101
             01001111011101 01110101101 11101100101 11101101 10011011101
             11110011100 11010110011101 01111011100 11010001111101101
             01101101011 01111011011011101100 00110110111 11100101101
             01101111100011 11001011101 01101111100101"""),
}


def rank(m, target):
    """Find an integer rank and verify it directly on the full edge list."""
    M = 27*m
    H = M
    while H % 2 == 0:
        H //= 2
    stop = {20 + 27*k for k in target}
    assert all(x in stop for x in range(M) if (4*x + 1) % H == 0)
    stop.update(x for x in range(M) if ((x + 1) % H == 0 or (2*x + 1) % H == 0))
    edges = []
    for x in range(2, 2*M + 2):
        y = (3*x + 1)//2 if x % 2 else x//2
        if x % M not in stop:
            edges.append((x % M, y % M, x, y))
    w = [4]*M
    for sweep in range(200):
        changed = False
        for i, j, x, y in edges:
            if x*w[i] <= y*w[j]:
                w[i] = y*w[j]//x + 1
                changed = True
        if not changed:
            break
    assert min(w) > 0
    assert all(x*w[i] > y*w[j] for i, j, x, y in edges)
    return len(edges), max(w)


def support(m, word):
    """Return the S indices along an expanding projected closed walk."""
    M = 27*m
    assert set(word) == {'0', '1'}
    d = 2**len(word) - 3**word.count('1')
    assert d < 0 and gcd(d, M) == 1
    # The affine numerator at 0 is B. The rational fixed point is B/d.
    B = 0
    for i, b in enumerate(map(int, word)):
        B = (1 + 2*b)*B + (b << i)
    c = B
    residues = set()
    for b in map(int, word):
        assert (c - d*b) % 2 == 0
        r = c*pow(d, -1, M) % M
        if r % 27 == 20:
            residues.add(r//27)
        c = ((1 + 2*b)*c + d*b)//2
    assert c == B
    return residues


def verify():
    for m, (target, words) in CASES.items():
        assert target == sorted(set(target)) and 0 <= min(target) <= max(target) < m
        edges, maximum = rank(m, target)
        used = set()
        assert len(words.split()) == len(target)
        for word in words.split():
            indices = support(m, word)
            assert indices & set(target) and not indices & used
            used |= indices
        print(f"m={m:3} minimum={len(target):2} edges={edges:5} max weight={maximum:4}")


if __name__ == "__main__":
    verify()
