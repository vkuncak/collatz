// Chronological parity ROBDD. Input: width k, deadline t.
// g++ -std=c++20 -O3 -Wall -Wextra windows.cpp -o /tmp/windows
// Restrict initial x to [0,2^k); never truncate the orbit.
// Every number represented is >= 2 since t >= 2.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using U = std::uint64_t;
using Big = unsigned __int128;
using Id = std::uint32_t;
struct Node {int d; Id child[2]; U mass;};
struct Arc {Id id; U length;};
struct Reply {Id id; U before, after;};
struct Counts {U prefixes=0, suffixes=0; std::map<U,Arc> arcs;};

class Builder {
    int k,t,show;
    U M, mask, N;
    std::vector<std::vector<Counts>> cost;
    std::vector<Big> powers;
    std::vector<U> inverse;
    std::vector<Node> nodes;
    std::vector<std::unordered_map<U,Id>> unique;
    U put=0, hit=0;
    bool passes(int d, int h) const {return d==0 || powers[h]>(Big(1)<<d);}
    bool enough(int h) const {return powers[h]>M;}
    Reply constant(Id ans) const {return {ans,mask,mask};}

    U count(Id x,int d) const {
        assert(d<=nodes[x].d);
        return nodes[x].mass<<(nodes[x].d-d);
    }
    Id node(int d,Id lo,Id hi) {
        if (lo==hi) return lo;
        if (d>=show) {
            assert(lo<=1 && hi<=1);
            return lo|hi; // existentially quantify the two terminal decisions
        }
        assert(nodes.size()<UINT32_MAX);
        U key=(U(lo)<<32)|hi;
        auto [i,fresh]=unique[d].try_emplace(key,Id(nodes.size()));
        if (fresh) nodes.push_back({d,{lo,hi},count(lo,d+1)+count(hi,d+1)});
        return i->second;
    }
    Reply solve(int d,int h,U p) {
        auto &c=cost[d][h];
        assert(p<M);
        // Non-viable prefixes give the same answer on the whole circle.
        if (c.suffixes==0 || c.prefixes==0 || !passes(d,h)) return constant(0);
        if (d<=k && show==k && enough(h)) return constant(1);
        if (d==t) {
            if (M==N) return constant(1);
            if (p<N) return {1,p,N-1-p};
            return {0,p-N,M-1-p};
        }
        auto &A=c.arcs;
        if (!A.empty()) {
            auto i=A.upper_bound(p);
            if (i==A.begin()) i=A.end();
            --i;
            auto [key,a]=*i;
            U z=(p-key)&mask;
            if (z<a.length) {
                ++hit;
                if (a.length==M) return constant(a.id);
                return {a.id,z,a.length-1-z};
            }
        }
        auto low=solve(d+1,h,p);
        auto high=solve(d+1,h+1,(p-(inverse[h+1]<<d))&mask);
        Id ans=node(d,low.id,high.id);
        U left=std::min(low.before,high.before);
        U right=std::min(low.after,high.after);
        bool all=left==mask && right==mask;
        U len=all?M:left+right+1;
        assert(all || len<M);
        // Store the whole cyclic arc by its first marked offset.
        bool fresh=A.emplace(all?0:(p-left)&mask,Arc{ans,len}).second;
        assert(fresh);
        ++put;
        return {ans,left,right};
    }

public:
    Builder(int k,int t,int show)
      : k(k),t(t),show(show),M(U(1)<<t),mask(M-1),N(U(1)<<k),
        cost(t+1),powers(t+1,1),inverse(t+1,1),unique(show) {
        assert(show==k || show==t);
        U third=1;
        for (int i=0;i<6;++i) third*=2-3*third; // Newton step in Z/(2^64)
        assert(3*third==1);
        for (int d=1;d<=t;++d) {
            powers[d]=3*powers[d-1];
            inverse[d]=third*inverse[d-1];
        }
        for (auto &v:cost) v.resize(t+2);
        cost[0][0].prefixes=1;
        for (int d=1;d<=t;++d)
            for (int h=1;h<=d;++h) if (passes(d,h))
                cost[d][h].prefixes=cost[d-1][h].prefixes+cost[d-1][h-1].prefixes;
        for (int d=t;d>=0;--d)
            for (int h=0;h<=d;++h) if (passes(d,h))
                cost[d][h].suffixes=d==t ? 1 :
                    cost[d+1][h].suffixes+cost[d+1][h+1].suffixes;
        nodes.push_back({show,{0,0},0});
        nodes.push_back({show,{1,1},1});
    }
    bool answer(Id x,U w) const {
        while (x>=2) x=nodes[x].child[(w>>nodes[x].d)&1];
        return x==1;
    }
    // Exhaustive or sampled check using actual integer orbits.
    void verify(Id root) const {
        U width=std::min(U(1)<<show,U(1)<<18), ok=0;
        for (U j=0;j<width;++j) {
            U x=(j*0x9e3779b97f4a7c15ULL)&((U(1)<<show)-1), par=0;
            bool live=x>=2 && x<N;
            Big y=x;
            for (int d=0;d<t;++d) {
                bool odd=y&1;
                if (odd) par|=U(1)<<d;
                // y+1 <= (3/2)^t 2^show < 2^100 here.
                y=odd?(3*y+1)/2:y/2;
                live=live && y>=x;
            }
            assert(answer(root,par)==live);
            ok+=live;
        }
        if (show<=18) assert(ok==count(root,0));
    }

    void report() {
        Id root=solve(0,0,0).id;
        verify(root);
        U total=0, bound=0, maxLayer=0;
        for (int d=0;d<t;++d) {
            U B=0, cells=0;
            for (int h=0;h<=d;++h) {
                auto &c=cost[d][h];
                U p=c.prefixes,s=c.suffixes;
                auto limit=std::min(p,2*s);
                assert(c.arcs.size()<=limit);
                B+=p*s;
                bound+=limit;
                cells+=c.arcs.size();
            }
            assert(B==cost[0][0].suffixes);
            total+=cells;
            if (d<show) {
                maxLayer=std::max(maxLayer,U(unique[d].size()));
                assert(unique[d].size()<=cells);
            }
        }
        assert(total==put && nodes.size()-2<=put && put<=bound);
        std::cout<<k<<' '<<t<<' '<<show<<' '<<cost[0][0].suffixes<<' '<<count(root,0)
                 <<' '<<bound<<' '<<put<<' '<<hit<<' '<<nodes.size()-2<<' '<<maxLayer<<std::endl;
    }
};
int main(int argc,char **argv) {
    std::cout<<"k t shown words count bound sectors reuse nodes max_layer"<<std::endl;
    if (argc%2!=1) throw std::invalid_argument("Supply pairs k t");
    for (int i=1;i<argc;i+=2) {
        int k=std::stoi(argv[i]), t=std::stoi(argv[i+1]);
        if (k<2 || k>t || t>48) throw std::invalid_argument("2 <= k <= t <= 48");
        Builder(k,t,k).report();
        if (t>k) Builder(k,t,t).report();
    }
}
