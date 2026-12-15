// Interrupted Collatz cycles in fixed-width unsigned arithmetic.
// The numerator wraps before division. Run without -DNDEBUG.
// g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra cyclic.cpp -o cyclic
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <omp.h>
using U = std::uint64_t;
using W = unsigned __int128;
W pw[81], unit[81];
W inverse(W d) {
    W z=d;
    for (int i=0;i<6;++i) z*=2-d*z;
    assert(z*d==1);
    return z;
}
struct Bucket {
    // Bucket by the top bits. Each query covers at most two buckets,
    // including the case where the key interval wraps across zero.
    std::vector<U> entries, cells;
    std::vector<unsigned> at;
    int sh;
    void fill(int w,int a) {
        assert(entries.size()<(1ULL<<32));
        unsigned bits=0;
        while (bits<unsigned(a) && (4ULL<<bits)<entries.size()) ++bits;
        if (!bits) bits=1;
        sh=w-bits;
        at.assign((1ULL<<bits)+1,0);
        for (auto x:entries) ++at[x>>sh];
        unsigned sum=0;
        for(auto &i:at) { sum+=i; i=sum; }
        assert(sum==entries.size());
        cells.resize(sum);
        for (auto x:entries) cells[--at[x>>sh]]=x;
        entries.clear();
    }
};
struct Run {
    int w,n,h,a,j,b,g;
    U L,mask;
    W inv,first;
    U coeff;
    U segments=0,tested=0,found=0;
    Bucket tab;

    U step(U x) const {
        return ((x&1?3*x+1:x)&mask)>>1;
    }
    void check(U x) {
        ++tested;
        assert(x<L);
        if (x<=1) return;
        U y=x;
        for(int i=1;i<n;++i) {
            y=step(y);
            if(y<=1 || y==x) return;
        }
        if (step(y)!=x) return;
        // At small regression widths several different long words can
        // propose the same start. Only count an actual rotated witness.
        int rises=0;
        y=x;
        for (int i=1;i<=n;++i) {
            rises+=int(y&1);
            if(rises*n>h*i) return;
            y=step(y);
        }
        if (rises!=h) return;
        ++found;
        #pragma omp critical
        {
            std::printf("period %d width %d cycle",n,w);
            for(int i=0;i<n;++i) { std::printf(" %lu",y); y=step(y); }
            std::puts("");
            std::fflush(stdout);
        }
    }

    // Build the right word from right to left. Every suffix has
    // odd density at least h/n after a suitable rotation.
    void right(int i,int k,U c) {
        if (i==b) {
            assert(k==g);
            tab.entries.push_back(U(inv)*c & mask);
            return;
        }
        if (k<g) right(i+1,k+1,2*c+U(pw[k]));
        if (i-k<b-g && k*n>=(i+1)*h) right(i+1,k,2*c);
    }

    void bucket(U id, U start,U len,U base) {
        for (unsigned i=tab.at[id]; i<tab.at[id+1]; ++i) {
            U d=(tab.cells[i]-start)&mask;
            if (d<len) check(base+(d<<a));
        }
    }

    void query(W c,U q,U lo,U hi) {
        ++segments;
        // X = r + 2^a (A + inv*C(right)) modulo 2^(w+a).
        W p=c*first;
        U span=1ULL<<a;
        U r=U(p)&(span-1);
        U v=(lo+span-1-r)>>a;
        U end=(hi+span-1-r)>>a;
        if(v==end) return;
        U len=end-v;
        // The machine lost q*2^w in its first scaled equation.
        // Solve 3^j (X-x) = -q*2^w modulo 2^(w+a).
        U start=(v-(q*coeff<<(w-a))-U(p>>a)) & mask;
        U base=r+(v<<a);
        U left=start>>tab.sh, right=((start+len-1)&mask)>>tab.sh;
        bucket(left,start,len,base);
        if (left!=right) bucket(right,start,len,base);
    }

    // For a<=38, c,q < 3^a < 2^61. In particular the split
    // threshold and both endpoint tests fit in 128 bits. Overflow
    // of the inverse and key products elsewhere is intentional.
    // On [lo,hi) the chosen prefix has fixed overflow decisions.
    // 2^i y = 3^k x + c - 2^w q. Split exactly where an odd
    // numerator would cross the modulus. There is no split for even.
    void left(int i,int k,W c,U q,U lo,U hi) {
        if (i==a) {
            assert(k==j);
            query(c,q,lo,hi);
            return;
        }
        if (i-k<a-j) left(i+1,k,c,q,lo,hi);
        if (k<j && (k+1)*n<=(i+1)*h) {
            U v=1ULL<<i;
            W d=3*c+v;
            U t=3*q;
            W target=W(t+v)<<w;
            W p=pw[k+1];
            if(p*hi+d<=target) left(i+1,k+1,d,t,lo,hi);
            else if(p*lo+d>=target) left(i+1,k+1,d,t+v,lo,hi);
            else {
                U cut=U((target-d+p-1)/p);
                if (lo<cut) left(i+1,k+1,d,t,lo,cut);
                if (cut<hi) left(i+1,k+1,d,t+v,cut,hi);
            }
        }
    }

    void calculate(int w_,int n_,int h_,int a_,int j_) {
        w=w_;n=n_;h=h_;a=a_;j=j_;b=n-a;g=h-j;
        assert(2<=w && w<=64 && 2<=n && n<=80 && 0<h && h<=n);
        assert(1<=a && a<w && a<=38 && 0<=g && g<=b && 0<=j && j<=a);
        L=1ULL<<(w-1); mask=2*(L-1)+1;
        inv=inverse((W(1)<<n)-pw[h]);
        first=inv*pw[g];
        coeff=U(unit[j]);
        right(0,0,0);
        tab.fill(w,a);
        left(0,0,0,0,0,L);
    }
};

int main(int argc,char**argv) {
    for(int i=0;i<=80;++i) {
        pw[i]=i?3*pw[i-1]:1;
        unit[i]=inverse(pw[i]);
    }
    assert(argc==4 || argc==5);
    int width=std::atoi(argv[1]),start=std::atoi(argv[2]),end=std::atoi(argv[3]);
    assert(2<=width && width<=64 && 2<=start && start<=end && end<=64);
    if(argc==5) {
        const int a=std::atoi(argv[4]);
        assert(1<=a && a<width && a<start && a<=38);
    }
    std::puts("bits period first_h suffixes intervals replays hits");
    for(int n=start;n<=end;n++) {
        // For the 64 bit search use a proved bound on the odd count.
        // Other widths here are small regression tests, with all odd counts.
        int lo=1;
        if (width==64) {
            while(pw[lo]<(W(1)<<n))++lo;
            ++lo;
        }
        U total=0,segments=0,tested=0,found=0;
        #pragma omp parallel for reduction(+:total,segments,tested,found) schedule(dynamic,1)
        for(int h=lo;h<=n;h++) {
            int a=(argc==5?std::atoi(argv[4]):std::clamp((n*71-h*40+50)/100,1,std::min({38,width-1,n-1})));
            for(int j=std::max(0,h-(n-a));j<=h*a/n;j++) {
                Run search;
                search.calculate(width,n,h,a,j);
                total+=search.tab.cells.size();
                segments+=search.segments;
                tested+=search.tested;
                found+=search.found;
            }
        }
        std::printf("%d %d %d %lu %lu %lu %lu\n",width,n,lo,total,segments,tested,found);
        std::fflush(stdout);
    }
}
