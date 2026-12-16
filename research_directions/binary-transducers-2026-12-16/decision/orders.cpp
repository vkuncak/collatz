// Compare reduced ordered binary decision diagrams (ROBDDs), with and
// without complemented edges. Counts are internal nodes, no terminals.
// g++ -std=c++20 -O3 -Wall -Wextra orders.cpp -o /tmp/orders
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=std::uint64_t;
using W=unsigned __int128;
using Vec=std::vector<unsigned>;
using Order=std::vector<int>;

W step(W x) {
    if (x%2==0) return x/2;
    assert(x<(W(1)<<126));
    return (3*x+1)/2;
}

struct Sample {unsigned x,parity; W y;};
// Enumerate the growing tree once, testing arithmetic directly thereafter.
// At depth d the multiplier numerator is at most 3^d, the low carry
// is strictly smaller, and d <= 28. Later heights fit by (3/2)^(4k)
// times 2^k for k <= 28. The even branch uses only a shift.
void visit(std::vector<Sample>& out,int k,int d=0,U x=0,U y=0,U p=1,unsigned par=0) {
    if (d==k) {
        out.push_back({unsigned(x),par,y});
        return;
    }
    for (int b:{0,1}) {
        U z=y+p*b;
        U m=p*(z%2 ? 3 : 1);
        if (m>(U(1)<<(d+1))) visit(out,k,d+1,x+(U(b)<<d),U(step(z)),m,par|(unsigned(z&1)<<d));
    }
}

unsigned order_size(const Vec& xs,const Order& order,bool complemented) {
    struct Cell { unsigned prefix,edge; };
    std::vector<Cell> words;
    words.reserve(xs.size());
    for (unsigned x:xs) {
        unsigned rank=0;
        for (int i:order) rank=rank*2+((x>>i)&1);
        words.push_back({rank,1});
    }
    std::sort(words.begin(),words.end(),[](Cell x,Cell y){return x.prefix<y.prefix;});
    unsigned count=0;
    for (unsigned d=unsigned(order.size());d;--d) {
        std::unordered_map<U,unsigned> names;
        size_t write=0;
        for (size_t i=0;i<words.size();) {
            unsigned row=words[i].prefix/2,child[2]={0,0};
            do {child[words[i].prefix&1]=words[i].edge; ++i;}
            while(i<words.size() && words[i].prefix/2==row);
            unsigned rem=child[0];
            if (child[0]!=child[1]) {
                unsigned sign=complemented ? (child[0]&1):0;
                U key=(U(child[0]^sign)<<32)|(child[1]^sign);
                auto [it,created]=names.try_emplace(key,2*(count+1));
                count+=created;
                rem=it->second^sign;
            }
            words[write++]={row,rem};
        }
        words.resize(write);
    }
    return count;
}

struct Hash {
    size_t operator()(const Vec& v) const {
        size_t h=1;
        for (auto x:v) h=h*0x9e3779b97f4a7c15ULL+x;
        return h;
    }
};

// Cost of asking i after the variables S. The distinct nonempty
// residual sets depend only on S. An i-test is needed unless a row is
// invariant under flipping i. Dynamic programming optimizes all orders.
Order best_order(Vec xs,int k,unsigned &size) {
    std::sort(xs.begin(),xs.end());
    unsigned M=1U<<k;
    Vec cost(M),first(M);
    std::vector<Vec> row(M);
    Vec used;
    for (unsigned mask=M-1;mask--;) {
        for (auto x:xs) {
            auto a=x&mask;
            if (row[a].empty()) used.push_back(a);
            row[a].push_back(x^a);
        }
        std::unordered_set<Vec,Hash> distinct;
        Vec need(k,0);
        for (auto a:used) {
            const Vec &v=row[a];
            if (distinct.insert(v).second) {
                for (unsigned m=(M-1)^mask;m;m&=m-1) {
                    unsigned i=std::countr_zero(m);
                    bool skip=v.size()%2==0;
                    if (skip) for (auto x:v) if (!std::binary_search(v.begin(),v.end(),x^(1U<<i))) {
                        skip=false;
                        break;
                    }
                    need[i]+=!skip;
                }
            }
            row[a].clear();
        }
        used.clear();
        cost[mask]=UINT32_MAX;
        for (unsigned m=(M-1)^mask;m;m&=m-1) {
            unsigned i=std::countr_zero(m), bill=need[i]+cost[mask|(1U<<i)];
            if (bill<cost[mask]) { cost[mask]=bill;first[mask]=i; }
        }
    }
    Order order;
    for (unsigned m=0;m!=M-1;m|=1U<<first[m]) order.push_back(first[m]);
    size=cost[0];
    assert(size==order_size(xs,order,false));
    return order;
}

void report(int k,int t,const std::vector<Sample>& live) {
    Vec xs,ys;
    for (auto s:live) {xs.push_back(s.x);ys.push_back(s.parity);}
    if (k<=20) {
        Vec actual;
        for (unsigned x=2;x<(1u<<k);++x) {
            W y=x;
            for (int i=0;i<t && y>=x;++i) y=step(y);
            if (y>=x) actual.push_back(x);
        }
        std::sort(xs.begin(),xs.end());
        assert(xs==actual);
    }
    Order lo(k),hi,zip,swap;
    std::iota(lo.begin(),lo.end(),0);
    hi=Order(lo.rbegin(),lo.rend());
    for (int i=0;i<k;++i) {
        zip.push_back(i%2==0 ? i/2 : k-1-i/2);
        swap.push_back((i^1)<k ? i^1 : i);
    }
    auto size=[&](const Vec& v,const Order& o,bool c=false){return order_size(v,o,c);};
    std::cout<<k<<' '<<t<<' '<<xs.size()<<' '<<size(xs,lo)<<' '<<size(xs,lo,true)
             <<' '<<size(xs,hi)<<' '<<size(xs,zip)<<' '<<size(xs,swap)<<' '<<size(ys,lo);
    if (k<=16) {
        unsigned c;
        auto order=best_order(xs,k,c);
        std::cout<<' '<<c<<"  ";
        for (int i:order) std::cout<<i<<',';
    }
    std::cout<<std::endl;
}
int main(int argc,char**argv) {
    std::cout<<"k t count low signed high ends adjacent parities best order"<<std::endl;
    for (int arg=1;arg<argc;++arg) {
        int k=std::stoi(argv[arg]);
        if (k<2 || k>28) throw std::invalid_argument("2..28");
        std::vector<Sample> live;
        visit(live,k);
        int t=k;
        for (int target:{k,k+1,k*3/2,2*k,4*k}) {
            for (;t<target;++t) {
                for (auto &s:live) s.y=step(s.y);
                std::erase_if(live,[](Sample s){return s.y<s.x;});
            }
            report(k,t,live);
        }
    }
}
