"""Compare padded inverse languages with the forward arithmetic at a fixed cut."""
import argparse
from backward import Table


def column(x, d):
    h = 0
    for _ in range(d):
        if x % 2:
            h += 1
            x = 3*x+1
        x //= 2
    return h,x


def forward(d):
    return [column(x,d) for x in range(1 << d)]


def layer(table, root, d):
    states = [root]
    for _ in range(d):
        states = [table.edges[s][b] for b in (0,1) for s in states]
    return states


def rows(table, root, d, k):
    """Partition by the answers to all high parts 0 through 2^k - 1."""
    states = layer(table, root, d)
    return [tuple(table.accepts(s,q) for q in range(1 << k)) for s in states]


def first_hits(size, cap):
    """True first visit, even at 1. None means still unknown."""
    hits = [None]*size
    for x in range(1,size):
        y = x
        for i in range(cap+1):
            if y == 1:
                hits[x] = i
                break
            y = (3*y+1)//2 if y % 2 else y//2
    return hits


def small_rows(hits, d, k, n):
    return [tuple(hits[x+(q<<d)] is not None and hits[x+(q<<d)] <= n
                  for q in range(1<<k)) for x in range(1<<d)]


def widths(depth, steps, cumulative):
    table = Table()
    roots = list(table.roots(steps,cumulative))
    if cumulative:
        hits = first_hits(1 << 12, max(steps, 500))
        print("four low bits, cumulative, all or k high bits by deadline n")
        print("n  all k=0 k=1 k=2 k=4 k=8")
        for n in sorted({0, 4, 8, 12, 13, 14, 16, 32, 48, steps}):
            if n > steps:
                continue
            widths_here = [len(set(layer(table,roots[n],4)))]
            for k in (0,1,2,4,8):
                observed = rows(table,roots[n],4,k)
                assert observed == small_rows(hits,4,k,n)
                widths_here.append(len(set(observed)))
            print(n,*widths_here)
        print("k, first date when every positive cell is accepted")
        for k in range(9):
            part = hits[1:1<<(4+k)]
            if None in part:
                print(k, "unknown")
                continue
            last = max(part)
            assert len(set(small_rows(hits,4,k,last))) == 2
            print(k,last)
    print("by" if cumulative else "exactly")
    print("d  columns  first-full  last-miss  final")
    for d in range(1,depth+1):
        columns = forward(d)
        count = len(set(columns))
        first, last = None, None
        for n in range(d+1,steps+1):
            states = layer(table,roots[n],d)
            assert len(set(zip(columns,states))) == count
            width = len(set(states))
            if width == count:
                if first is None:
                    first = n
            else:
                last = n
        print(d,count,first,last,width,flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--depth', type=int, default=16)
    parser.add_argument('--steps', type=int, default=64)
    a = parser.parse_args()
    if not 1 <= a.depth < a.steps:
        parser.error('require 1 <= depth < steps')
    for cumulative in (False,True):
        widths(a.depth,a.steps,cumulative)
