"""Symbolic image verification in dyadic bands, with unbounded integer heights.
The finite sets are represented by low-digit-first reduced graphs with high
zero padding, ignoring the empty high tail. Terminal 0 is empty, 1 is {0}.
"""
import argparse
import time


class Graph:
    def __init__(self):
        self.sons = [(0,0),(1,0)]
        self.index = {pair:i for i,pair in enumerate(self.sons)}
        self.size = [0,1]
        self.high = [-1,0]
        self.images = {}
        self.diffs = {}
        self.unions = {}

    def node(self, a, b):
        key = (a,b)
        if key not in self.index:
            self.index[key] = len(self.sons)
            self.sons.append(key)
            self.size.append(self.size[a]+self.size[b])
            self.high.append(max(2*self.high[a],2*self.high[b]+1))
        return self.index[key]

    def join(self, i,j):
        if i==j or j==0: return i
        if i==0: return j
        if i>j: i,j = j,i
        if (i,j) not in self.unions:
            a,b = self.sons[i]
            c,d = self.sons[j]
            self.unions[i,j] = self.node(self.join(a,c),self.join(b,d))
        return self.unions[i,j]

    def diff(self, i,j):
        if i==j or i==0: return 0
        if j==0: return i
        if (i,j) not in self.diffs:
            a,b = self.sons[i]
            c,d = self.sons[j]
            self.diffs[i,j] = self.node(self.diff(a,c),self.diff(b,d))
        return self.diffs[i,j]

    def triple(self, i, c):
        """Image of node i under q -> 3q+c. Has at most three carries."""
        if i==0 or i==1 and c==0: return i
        k=3*i+c
        if k not in self.images:
            a,b = self.sons[i]
            l = self.triple(a, c//2)
            r = self.triple(b, (3+c)//2)
            self.images[k] = self.node(r,l) if c%2 else self.node(l,r)
        return self.images[k]

    def step(self, i):
        a,b = self.sons[i]
        return self.join(a,self.triple(b,2))

    def digits(self, i, n):
        for _ in range(n):
            i = self.node(i,i)
        return i

    def compact(self, *roots):
        new = Graph()
        mark = {0:0,1:1}
        def copy(i):
            if i not in mark:
                a,b = self.sons[i]
                mark[i] = new.node(copy(a),copy(b))
            return mark[i]
        return new, tuple(map(copy, roots))

    def level_size(self, i):
        """Nodes in the ordinary ROBDD over the minimal width of this set."""
        if i == 0: return 0
        layer, result = {i}, 0
        for _ in range(self.high[i].bit_length()):
            result += sum(self.sons[j][0] != self.sons[j][1] for j in layer)
            layer = {v for j in layer for v in self.sons[j]}
        return result

    def members(self, i):
        if i < 2:
            if i==1: yield 0
            return
        for bit,child in enumerate(self.sons[i]):
            for x in self.members(child):
                yield bit+2*x


def direct(x):
    return (3*x+1)//2 if x%2 else x//2


def run(k, credit, test, verbose, cap=2000, budget=1500000):
    """Start with [2^(k-1),2^k) and assume the smaller positives checked."""
    assert k>=2
    t0 = time.perf_counter()
    low = 1 << (k-1)
    g = Graph()
    known = g.digits(1,k-1)
    pending = g.digits(g.node(0,1),k-1)
    if test:
        safe = set(range(low))
        live = set(range(low,2*low))
    for _ in range(credit):
        known = g.join(known,g.step(known))
        if test:
            safe |= set(map(direct,safe))
            assert safe == set(g.members(known))
        if len(g.sons)>budget: return 'credit-cap'
        g,(known,pending) = g.compact(known,pending)
    pre = len(g.sons)
    pending = g.diff(pending,known)
    if test: live -= safe
    peak = (0,0)
    layer_peak = 0
    work = 0
    at_k = None
    for t in range(cap+1):
        if test: assert live == set(g.members(pending))
        if pending == 0:
            if verbose: print('empty',t)
            return (k,credit,t,pre,peak[0],peak[1],layer_peak,work,at_k,round(time.perf_counter()-t0,4))
        nodes = g.level_size(pending)
        if t==k: at_k = (g.size[pending],nodes)
        if verbose: print(t,g.size[pending],g.high[pending],nodes,len(g.sons),flush=True)
        peak = max(peak,(nodes,t))
        pending = g.diff(g.step(pending),known)
        work += len(g.sons)
        layer_peak = max(layer_peak,len(g.sons))
        if test: live = set(map(direct,live))-safe
        if len(g.sons)>budget: return (k,credit,'node-cap',t,peak,len(g.sons))
        g,(known,pending) = g.compact(known,pending)
    return (k,credit,'time-cap')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('bits',type=int,nargs='+')
    p.add_argument('--credit',type=int,nargs='+',default=[0])
    p.add_argument('--test',action='store_true')
    p.add_argument('--verbose',action='store_true')
    a = p.parse_args()
    for k in a.bits:
        for c in a.credit:
            print(run(k,c,a.test,a.verbose),flush=True)
