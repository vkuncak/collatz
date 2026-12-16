// Ordered binary decision diagrams for surviving parity words of exact T.
// Build backwards from the remaining question. All paths of the same
// rise count and ternary residue use identical child lookups.
// g++ -O3 -std=c++20 -Wall -Wextra parity_obdd.cpp -o /tmp/parity
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U = std::uint64_t;
using W = unsigned __int128;
using Clock = std::chrono::steady_clock;
using Id = std::uint32_t;
using Row = std::vector<Id>;
constexpr int gain=27767, loss=47468, full=gain+loss;
// At most 125 letters, so a count, including a fully free suffix,
// fits in W. The independent exhaustive check uses U on k<=18.

std::string str(W n) {
    if (n<10) return std::to_string(unsigned(n));
    return str(n/10)+char('0'+n%10);
}

struct Rewards {
    std::vector<std::vector<int>> best;
    explicit Rewards(int J) : best(J+1) {
        best[0]={0};
        for (int j=1;j<=J;++j) {
            unsigned n=unsigned(best[j-1].size()), m=3*n;
            best[j].resize(m);
            for (unsigned r=0;r<m;++r) {
                unsigned z=r;
                for (int e=0;e*loss<j*gain;++e) {
                    if (z%3==2) best[j][r]=std::max(best[j][r],
                        gain-e*loss+best[j-1][(2*(z/3)+1)%n]);
                    z=2*z%m;
                }
            }
        }
    }
};

struct Diagram {
    struct Node {int level; Id zero,one; W count;};
    int k;
    std::vector<Node> nodes;
    std::unordered_map<U,Id> unique;
    explicit Diagram(int width) : k(width),nodes{{k,0,0,0},{k,1,1,1}} {}
    W count(Id u,int start) const {
        assert(nodes[u].level>=start);
        return nodes[u].count<<(nodes[u].level-start);
    }
    Id make(int d,Id lo,Id hi) {
        if (lo==hi) return lo;
        assert(nodes.size()<UINT32_MAX);
        auto [entry,new_key]=unique.try_emplace((U(lo)<<32)|hi,Id(nodes.size()));
        if (new_key) nodes.push_back({d,lo,hi,count(lo,d+1)+count(hi,d+1)});
        return entry->second;
    }
    bool accepts(Id i,W bits) const {
        while (i>=2) {
            auto &p=nodes[i];
            i=((bits>>p.level)&1)?p.one:p.zero;
        }
        return i;
    }
    std::pair<U,unsigned> sizes(Id root) const {
        std::vector<bool> seen(nodes.size());
        seen[root]=true;
        std::vector<unsigned> layer(k);
        U n=0;
        for (Id i=root;i>=2;--i) if (seen[i]) {
            auto &u=nodes[i];
            ++layer[u.level];
            ++n;
            seen[u.zero]=seen[u.one]=true;
        }
        return {n,*std::max_element(layer.begin(),layer.end())};
    }

    Id build(const Rewards& R,int J) {
        std::vector<Row> next(k+2);
        for (int d=k;d>=0;--d) {
            unique.clear(); // the level is implicit in the current interning table
            for (int h=0;h<=d;++h) {
                int score=h*full-d*loss;
                auto &r=R.best[std::min(h,J)];
                unsigned m=unsigned(r.size());
                Row out(m);
                if (score>=0) {
                    for (unsigned c=0;c<m;++c) if (r[c]<=score) {
                        if (d==k) { out[c]=1; continue; }
                        // Split on the actual parity, and divide modulo
                        // an odd power of 3 with the corresponding lift.
                        unsigned even=c+((c&1)?m:0), odd=c+((c&1)?0:m);
                        auto low=next[h][even/2];
                        auto high=next[h+1][((3*odd+1)/2)%next[h+1].size()];
                        out[c]=make(d,low,high);
                    }
                }
                next[h].swap(out); // need old rows h and h+1, so go up
            }
            Row().swap(next[d+1]);
        }
        return next[0][0];
    }
};

U T(U y) {return y%2 ? (3*y+1)/2 : y/2;}

// Independent recursion on actual integer predecessors, no memoized residues.
int inverse_best(U y,int j) {
    int best=0;
    for (int e=0;loss*e<j*gain;++e,y*=2)
        if (y%3==2) best=std::max(best,gain-e*loss+inverse_best((2*y-1)/3,j-1));
    return best;
}
void verify(const Diagram &d,Id root,int k,int j) {
    assert(k<=18 && j<=12);
    U count=0;
    for (U x=0;x<(U(1)<<k);++x) {
        U y=x,w=0;
        int h=0;
        bool keep=true;
        for (int i=1;i<=k;++i) {
            w|=(y&1)<<(i-1);
            h+=y&1;
            y=T(y);
            if (keep && inverse_best(y,std::min(j,h)) > h*full-i*loss) keep=false;
        }
        assert(d.accepts(root,w)==keep);
        count+=keep;
    }
    assert(d.count(root,0)==count);
}

int main(int argc,char **argv) {
    if (argc<3) {std::cerr<<"usage: parity k j...\n";return 1;}
    int k=std::stoi(argv[1]);
    if (k<1 || k>125) throw std::invalid_argument("1..125 bits");
    std::cout<<"width J accepted nodes max_layer constructed seconds\n";
    for (int i=2;i<argc;++i) {
        int j=std::stoi(argv[i]);
        if (j<0||j>12) throw std::invalid_argument("J in 0..12");
        auto start=Clock::now();
        Rewards r(j);
        Diagram d(k);
        Id root=d.build(r,j);
        auto [live,peak]=d.sizes(root);
        auto seconds=std::chrono::duration<double>(Clock::now()-start).count();
        if (k<=18) verify(d,root,k,j);
        std::cout<<k<<' '<<j<<' '<<str(d.count(root,0))<<' '<<live<<' '<<peak
                 <<' '<<d.nodes.size()-2<<' '<<seconds<<std::endl;
    }
}
