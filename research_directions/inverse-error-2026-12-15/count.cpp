// Count starts below 2^k whose FIRST strict drop is at time t>k.
// Four lists of modular partial sums. See the accompanying derivation.
// Build with g++ -O3 -march=native -std=c++17 -Wall -Wextra [-fopenmp].
// Finite numerical experiment. Does not supply any Lean premise.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using U=std::uint64_t;
using W=unsigned __int128;
using Seq=std::vector<U>;
using Timer=std::chrono::steady_clock;
constexpr int limit=80;

std::string decimal(W x) {
    if (x<10) return std::to_string(unsigned(x));
    return decimal(x/10)+char('0'+x%10);
}
U bit(int n) { assert(n>=0 && n<63); return U{1}<<n; }
int barrier(int t) { return 47468*t/75235; }
W inv[limit+1];
W ways[limit+1][limit+1];
void setup() {
    W r=1;
    for (int j=0;j<7;++j) r*=2-3*r;
    assert(r*3==1);
    inv[0]=1;
    for (int i=1;i<=limit;++i) inv[i]=inv[i-1]*r;
    ways[0][0]=1;
    for (int i=1;i<=limit;++i) for (int h=barrier(i)+1;h<=i;++h)
        ways[i][h]=ways[i-1][h-1]+ways[i-1][h];
}
W growing(int t) {
    W n=0;
    for (int i=0;i<=t;++i) n+=ways[t][i];
    return n;
}

// A piece of word starts just after date from, with h odd inputs so far.
// Its odd steps at positions i (starting from zero) contribute
// 2^(i-from)/3^(number of odd inputs THROUGH i), modulo a power of 2.
// Only the very last date may cross the barrier.
template<class F>
void paths(int from,int i,int h,int end,int want,int t,W v,F &emit) {
    if (h>want || h+end-i<want) return;
    if (i>0 && i<t && h<=barrier(i)) return;
    if (i==end) { emit(v);return; }
    paths(from,i+1,h,end,want,t,v,emit);
    if (h<want) paths(from,i+1,h+1,end,want,t,v+(inv[h+1]<<(i-from)),emit);
}
template<class F>
Seq piece(int from,int start,int end,int want,int t,F change) {
    Seq z;
    auto put=[&](W v){z.push_back(change(v));};
    paths(from,from,start,end,want,t,0,put);
    std::sort(z.begin(),z.end());
    return z;
}

struct Pair {
    Seq x,y;
    U size;
    Pair(Seq u,Seq v,U m): x(std::move(u)), y(std::move(v)),size(x.size()*y.size()) {
        assert(x.size() && y.size());
        std::reverse(x.begin(),x.end());
        auto n=y.size();
        y.reserve(2*n+1);
        for (size_t i=0;i<n;++i) y.push_back(m+y[i]);
        y.push_back(2*m);
    }
};
struct Stream {
    int bits,discard;
    std::vector<Pair> pairs;
    U size=0;
    Stream(int bits,int discard):bits(bits),discard(discard) {assert(bits<62);}
    void add(Seq u,Seq v) {
        if (!u.empty() && !v.empty()) {
            pairs.emplace_back(std::move(u),std::move(v),bit(bits));
            size+=pairs.back().size;
        }
    }
    // Output all sums in a chosen high-bit bucket. x is decreasing so the
    // lower endpoint on the doubled y-list only moves to the right.
    template<class F> void bucket(U j,int d,F emit) const {
        U width=bit(bits-d), base=bit(bits)+j*width;
        for (auto &p:pairs) {
            auto a=p.y.data();
            for (U x:p.x) {
                U lo=base-x;
                while (*a<lo) ++a;
                for (auto c=a;*c<lo+width;++c) emit((*c-lo)>>discard);
            }
        }
    }
};
struct Rank {
    Seq bits;
    std::vector<std::uint32_t> below;
    Rank(int n):bits(bit(std::max(0,n-6))),below(bits.size()) {assert(n<=31);}
    U read(const Stream &s,U j,int d) {
        std::fill(bits.begin(),bits.end(),0);
        // Distinct suffixes at fixed h give distinct sums modulo 2^b.
        s.bucket(j,d,[&](U z){ bits[z>>6] |= U{1}<<(z&63); });
        U n=0;
        for (size_t i=0;i<bits.size();++i) {
            below[i]=n;
            n+=__builtin_popcountll(bits[i]);
        }
        return n;
    }
    U less(U z) const {
        return below[z>>6]+__builtin_popcountll(bits[z>>6]&((U{1}<<(z&63))-1));
    }
};

// For each q count suffixes in [q,q+2^(k-a)), cyclically. The two
// boundaries have the same offset within their respective buckets.
W count(const Stream &P,const Stream &S,int b,int lag,int d) {
    U n=bit(d);
    if (lag>d) {
        // A short window lies in one bucket or straddles a boundary.
        // Accumulate in 128 bits even if all queries hit one bucket.
        U span=bit(b-d),width=bit(b-lag),np=0,ns=0;
        W found=0;
        Rank left(b-d),right(b-d);
        U m=left.read(S,0,d);
        for (U j=0;j<n;++j) {
            U r=right.read(S,(j+1)&(n-1),d);
            ns+=m;
            P.bucket(j,d,[&](U z) {
                ++np;
                U end=z+width;
                U stop=end>=span?m+right.less(end-span):left.less(end);
                found+=stop-left.less(z);
            });
            std::swap(left,right);
            m=r;
        }
        assert(np==P.size && ns==S.size);
        return found;
    }
    U shift=bit(d-lag);
    Seq pn(n),sn(n);
    W plus=0,minus=0;
    Rank initial(b-d),scratch1(b-d),scratch2(b-d);
    for (U i=0;i<shift;++i) {
        sn[i]=initial.read(S,i,d);
        auto left=&initial;
        auto right=&scratch1;
        for (U j=i;j<n;j+=shift) {
            if (j+shift==n+i) right=&initial;
            else sn[j+shift]=right->read(S,j+shift,d);
            U p=0,u=0,v=0;
            P.bucket(j,d,[&](U z) {
                ++p;
                u+=right->less(z);
                v+=left->less(z);
            });
            pn[j]=p;plus+=u;minus+=v;
            left=right;
            right=left==&scratch1?&scratch2:&scratch1;
        }
    }
    U np=0,ns=0,window=0;
    for (U i=0;i<shift;++i) window+=sn[i];
    for (U i=0;i<n;++i) {
        np+=pn[i];ns+=sn[i];
        plus+=W(pn[i])*window;
        window-=sn[i];window+=sn[(i+shift)&(n-1)];
    }
    assert(np==P.size && ns==S.size && plus>=minus);
    return plus-minus;
}

struct Group {
    W answer=0,product=0;
    U heads=0,tails=0,stored=0;
    Group()=default;
    Group(int t,int k,int a,int d,int h) {
        int b=t-a,p=(a+1)/2,m=(a+t)/2;
        Stream P(t-p,a-p), S(b,0);
        U mp=bit(t-p)-1, ms=bit(b)-1;
        // q = ceil(prefix sum / 2^a) mod 2^b. Round up at the
        // first split, then add 2^(a-p)-1 BEFORE discarding a-p bits.
        for (int g=barrier(p)+1;g<=std::min(h,p);++g) {
            Seq x=piece(0,0,p,g,t,[&](W v) {
                return (U((v+bit(p)-1)>>p)+bit(a-p)-1)&mp;
            });
            Seq y=piece(p,g,a,h,t,[&](W v){return U(v)&mp;});
            P.add(std::move(x),std::move(y));
        }
        // s = -suffix sum mod 2^b.
        for (int g=std::max(h,barrier(m)+1);g<=std::min(h+m-a,barrier(t));++g) {
            Seq x=piece(a,h,m,g,t,[&](W v){return -U(v)&ms;});
            Seq y=piece(m,g,t,barrier(t),t,[&](W v){return (-U(v)<<(m-a))&ms;});
            S.add(std::move(x),std::move(y));
        }
        assert(P.size==ways[a][h]);
        product=W(P.size)*S.size;
        heads=P.size;tails=S.size;
        if (product) answer=count(P,S,b,t-k,d);
        assert(answer<=product);
        for (auto stream:{&P,&S}) for (auto &pair:stream->pairs)
            stored+=pair.x.size()+pair.y.size();
    }
};

W direct(int k,int t) {
    assert(k<=23);
    W n=0;
    for (U x=2;x<bit(k);++x) {
        W y=x;
        for (int i=1;i<=t;++i) {
            y=y&1?(3*y+1)/2:y/2;
            if (y<x) {n+=i==t;break;}
        }
    }
    return n;
}
W measure(int k,int t,int a,int d,bool verbose=true) {
    assert(2<=k && k<=64 && k<t && t<=limit && a>=2 && a<=k && a<=42 && 2<=t-a && t-a<=40);
    assert(0<=d && d<=t-a && d<=22 && t-a-d<=30);
    assert(t-(a+1)/2<62);
    auto start=Timer::now();
    int final_h=barrier(t);
    W prod=0,all=0;
    U heads=0,tails=0,largest=0;
    if (final_h>barrier(t-1)) {
        std::array<Group,limit+1> groups;
        #ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic,1)
        #endif
        for (int h=barrier(a)+1;h<=std::min(a,final_h);++h)
            groups[h]=Group(t,k,a,d,h);
        for (auto &v:groups) {
            prod+=v.product;all+=v.answer;
            heads+=v.heads;tails+=v.tails;
            largest=std::max(largest,v.stored);
        }
    }
    assert(prod==2*growing(t-1)-growing(t));
    if (k<=23) assert(all==direct(k,t));
    if (verbose) std::cout<<k<<" "<<t<<" "<<a<<" "<<d<<" "<<heads<<" "<<tails
        <<" "<<largest<<" "<<decimal(prod)<<" "<<decimal(all)<<" "
        <<std::chrono::duration<double>(Timer::now()-start).count()<<std::endl;
    return all;
}
// count k t a d. Use no arguments to run all direct small checks.
// k = input bits, t = exact date, a = early steps, d = bucket bits.
int main(int argc,char**argv) {
    setup();
    if (argc==1) {
        for (int k=4;k<=15;++k) for (int t=k+1;t<=k+7;++t)
            for (int a=2;a<=std::min(t-2,k);++a) measure(k,t,a,t-k,false);
        for (int k=4;k<=15;++k) for (int t=k+1;t<=k+7;++t)
            for (int a=2;a<=std::min(t-2,k);++a) measure(k,t,a,(t-k)/2,false);
        std::cout<<"All small checks passed.\n";
        return 0;
    }
    assert(argc==5);
    measure(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]),std::atoi(argv[4]));
}
