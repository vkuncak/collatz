// Instrumented search corresponding to lean/BandScan.lean.
// This code supplies experimental counts only. Lean needs no C++ output.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;

constexpr U L=U(1)<<63, H=L/4, Q=U(1)<<40;
constexpr unsigned M=25, B=33;
constexpr U D=U(1)<<B, P=847288609443, G=531441;
constexpr U unit=751766645600, moved=749619161952;
static_assert(Wide(unit)*D%P==1);
static_assert((moved+2*Wide(L)*unit)%P==unit);
static_assert(P/G==1594323 && P%G==0);

std::array<std::vector<U>, P/G> buckets;
U words=0, groups=0, states=0, candidates=0, fast=0, replay=0;
U lastDrop=0, lastExit=0;

U half(U v) { return (v+(v%2)*P)/2; }

// Possible odd-to-odd histories. [a,b) is in units of 2^23.
// Key r is the current odd value divided by D modulo 3^(M-left).
void build(unsigned left, U a, U b, U r) {
    if (b<=a) return;
    if (left==0) {
        buckets[r/G].push_back(r);
        ++words;
        return;
    }
    U clear=half((3*r+unit)%P);
    build(left-1,3*a/2,std::min(Q,(3*b+1)/2),clear);
    build(left-1,std::max(Q/4,3*a/4),std::min(Q/2,(3*b+3)/4),half(clear));
    if ((3*b+1)/2 > Q+Q/4)
        build(left-1,std::max(Q+Q/4,3*a/2)-Q,(3*b+1)/2-Q,half((3*r+moved)%P));
}

// The unsigned 64-bit numerator intentionally wraps.
U step(U x) { return ((x&1) ? 3*x+1 : x)/2; }

void trial(U x) {
    assert(H<=x && x<L);
    U y=x;
    unsigned t=0;
    while (t<87 && y>=x) {
        y=step(y);
        ++t;
    }
    assert(y<x);
    if (t==87) {
        assert(x==2307338723196512327 && lastDrop==0);
        ++lastDrop;
    }
    while (t<95 && y>=H) {
        y=step(y);
        ++t;
    }
    assert(y<H);
    if (t==95) {
        assert(x==5140273982168969631 && lastExit==0);
        ++lastExit;
    }
}

// z is the 26th odd state. Its image after B steps is y.
void check(U z, U y) {
    ++candidates;
    for (unsigned i=0;i<3;++i) {
        y=step(y);
        if (y<H) {
            ++fast;
            return;
        }
    }
    for (unsigned i=0;i<M;++i) {
        U k=z/3, r=z%3;
        if (r!=2 && z>=L/2) return;
        if (r==2) z=2*k+1;
        else if (r==1) z=4*k+1;
        else z=6148914691236517205+2*k;
        if (z<H || z>=L) return;
    }
    ++replay;
    trial(z);
    if (z<L/2) trial(2*z);
}

void join(U x, U y, U p, U n) {
    ++groups;
    states+=n;
    U s=Wide(x)*unit%P;
    assert(n<P && x+Wide(D)*(n-1)<L && y+Wide(p)*(n-1)<L);
    for (U j=s/G;j<=(s+n)/G;++j) {
        for (U r : buckets[j%buckets.size()]) {
            U k=(r+P-s)%P;
            if (k<n) check(x+D*k,y+p*k);
        }
    }
}

U cut(U v, U z, U p) { return z>=v ? 0 : (v-z-1)/p+1; }

// At time t, x+d*j is at y+p*j, 0<=j<n, and all these paths stayed high.
// The initial split keeps only odd sources. Later splits use both parities.
void scan(unsigned t, U x, U y, U d, U p, U n) {
    if (t==B) return join(x,y,p,n);
    for (U r=(t==0 ? 1 : 0);r<2;++r) {
        U count=(n+1-r)/2;
        if (!count) continue;
        U z=y+p*r, source=x+d*r;
        U f=(z&1) ? U((3*Wide(z)+1)/2) : z/2;
        U q=(z&1) ? 3*p : p;
        assert(f+Wide(q)*(count-1)<2*Wide(L));
        U a=cut(H,f,q), b=std::min(count,cut(L,f,q));
        if (a<b) scan(t+1,source+2*d*a,f+q*a,2*d,q,b-a);
        if (b<count) {
            U c=cut(L+H,f,q);
            if (c<count) scan(t+1,source+2*d*c,f+q*c-L,2*d,q,count-c);
        }
    }
}

int main() {
#ifdef NDEBUG
#error "Compile with assertions enabled."
#endif
    build(M,Q/4,Q,0);
    scan(0,H,H,1,1,L-H);
    assert(lastDrop==1 && lastExit==1);
    std::cout << "keys " << words << " groups " << groups << " states " << states
              << " matches " << candidates << " early " << fast << " replay " << replay
              << " drop_ties " << lastDrop << " exit_ties " << lastExit << '\n';
}
