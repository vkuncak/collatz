"""Exact ternary cylinders and tail bounds for the three-halving families."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")

W = (0, 204719104, 818876416, 0, 53493568, 201576256, 0, 12794944,
     213974272, 0, 806305024, 251919616, 0, 2580372889, 51179776,
     0, 50394064, 3225210832, 0, 62979904, 3225220096, 0, 806302708,
     15744976, 0, 3936244, 10321491556)
K, U, N = 13, 26, 200
ROWS = [(16, Q(8), Q(0)), (73, Q(32, 3), Q(-8, 3))]
KIDS = [[v for v in range(27) if v%3 and (3*v+1-2*i)%27 == 0] for i in range(27)]


def centers():
    """C[e][c] is the least number of odd updates using e doublings."""
    C = [{1: 0}]
    for _ in range(1, U):
        row = {}
        for c, used in C[-1].items():
            c *= 2
            while True:
                row[c] = min(used, row.get(c, used))
                if c%3 != 1:
                    break
                c = (2*c+1)//3
                used += 1
        C.append(row)
    return C


def small(row, C):
    """Rule out incoming odd excess at most row."""
    A, G, B = ROWS[row]
    assert 2**4 > G and Q(3, 2)**6 > G
    for h in (0, 1):
        for e in range(4):
            for c in C[e]:
                for k in range(6):
                    scale = 2**(e+h)*Q(3, 2)**k
                    y = scale*(A+1)-c
                    if scale < G:
                        assert y.numerator*pow(y.denominator, -1, 27)%27 != 20
    if row == 1:
        # A single extra odd inversion, possibly followed by doublings.
        for h in (0, 1):
            for e in range(5-h):
                for c in C[e]:
                    for f in range(5-h-e):
                        length = e+h+1+f
                        top = ((A+1)<<length)-((2*c+1)<<f)
                        if top%81 == 60:
                            assert length == 5 and top//3 >= G*A+B
        assert 2*G*(1001-Q(3, 2)) > 1000*G+B


def exact(row, C):
    """Exact cover through K. Index by m in a=A+27*3^row*m."""
    A, G, B = ROWS[row]
    stride = 27*3**row
    assert all((a+1)%2**(6+row) for a in range(A, 1001, stride))
    low, high = bytearray(1), bytearray(1)
    counts = []
    for j in range(row+1, K+1):
        low *= 3
        high *= 3
        m = int(G*3**j).bit_length()-1
        scale = Q(2**m, 3**j)
        assert scale < G < 2*scale
        assert scale*1001 < G*1000+B
        assert 2*scale*(1001-Q(3, 2)**j) > G*1000+B
        assert m-j < len(C)
        p = 3**(j+3)
        offset = 20*3**j
        inv = [pow(2, -i, p) for i in range(m+1)]

        def visit(o, length, c, reachable):
            # Value (2^length*(a+1)-c)/3^o. Insert the next odd
            # inversion after every allowed number of doublings.
            if o == j:
                while length <= m:
                    a = (inv[length]*(c+offset)-1)%p
                    if a%stride == A:
                        high[a//stride] = 1
                        if reachable:
                            low[a//stride] = 1
                    c *= 2
                    length += 1
                return
            while length+j-o <= m:
                visit(o+1, length+1, 2*c+3**o, reachable)
                c *= 2
                length += 1

        for h in (0, 1):
            for e in range(m-j-h+1):
                for c, used in C[e].items():
                    if ((A+1)*2**(e+h)-c)%9 in (2, 8):
                        visit(1, e+h+1, 2*c+1, used <= 6+row+h)
        assert low == high
        counts.append(sum(low))
    print("AB"[row], "cumulative counts", *counts)
    assert counts[-1] == (506739, 191118)[row]
    return low


def tail(row, C):
    A, G, _ = ROWS[row]
    for i in range(27):
        assert (W[i] > 0) == (i%3 != 0)
        assert 4*W[i] == W[2*i%27] + 3*sum(W[k] for k in KIDS[i])

    def zero():
        return [[0]*27 for _ in range(N+1)]

    # Each row of the transfer matrix is indexed by l=e+h+f,
    # where f counts doublings after the first extra odd inversion.
    nodes = zero()
    for e, cs in enumerate(C):
        for h in (0, 1):
            for c in cs:
                v = (A+1)*2**(e+h)-c
                if v%9 not in (2, 8):
                    continue
                children = KIDS[v%27] if row == 0 else [((2*v-1)//3)%27]
                for k in children:
                    nodes[e+h][k] += 1

    # All initial centers with e>=U. Row B fixes one extra ternary digit.
    omitted = 3**row * Q(max(W), W[20]) * G**2 * Q(5, 4)*Q(2, 2**U)
    hit, cut = Q(0), Q(0)
    for j in range(1, N+1):
        nxt = zero()
        for l in range(N):
            good = 2**(l+j) < G*3**j
            for i, n in enumerate(nodes[l]):
                if not n:
                    continue
                if i == 20 and good:
                    if j > K:
                        hit += Q(n, 3**(j-row))
                    continue
                nodes[l+1][2*i%27] += n
                for k in KIDS[i]:
                    nxt[l][k] += n
        cut += sum(n*w for n,w in zip(nodes[N],W))*G**2*Q(3**(j+row),4**(N+j)*W[20])
        nodes = nxt
    cut += sum(Q(sum(n*w for n,w in zip(ns,W)),4**l)
               for l,ns in enumerate(nodes))*G**2*Q(3**(N+1+row),4**(N+1)*W[20])
    print("AB"[row], "late hits, cuts, omitted roots", *map(float, (hit, cut, omitted)))
    return omitted + hit + cut


if __name__ == "__main__":
    C = centers()
    for row in (0, 1):
        small(row, C)
        flags = exact(row, C)
        mass = Q(sum(flags), len(flags))
        upper = mass + tail(row, C)
        print("AB"[row], "density bounds", float(mass), float(upper))
        assert mass > Q((3178, 3596)[row], 10000)
        assert upper < Q((361, 425)[row], 1000)
