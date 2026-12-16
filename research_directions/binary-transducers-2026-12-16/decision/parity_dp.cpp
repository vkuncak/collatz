// Independent check of the 64-bit solution counts. No BDD construction.
// For each exact rise count a, determine the shortest inverse duration
// D_a(r) up to floor(J log_2 3). Compare integer multipliers by products.
// Count *prefixes* forward by modular inverses, keeping two adjacent layers.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;
using W = unsigned __int128;
using Row = std::vector<U>;

U count(int k, int J) {
    std::vector<W> three(k+J+1,1);
    for (int i=1;i<=k+J;++i) three[i]=3*three[i-1];
    std::vector<std::vector<int>> dist(J+1);
    dist[0]={0};
    int limit=0;
    while ((W(1)<<(limit+1))<three[J]) ++limit;
    for (int a=1;a<=J;++a) {
        unsigned m=unsigned(three[a]);
        dist[a].assign(m,1000);
        for (unsigned z=0;z<m;++z) {
            for (int e=0;e<limit;++e) {
                U twice=U(z)<<(e+1);
                if (twice%3!=1) continue;
                U pred=(twice-1)/3;
                int dt=dist[a-1][pred%dist[a-1].size()]+e+1;
                if (dt<=limit) dist[a][z]=std::min(dist[a][z],dt);
            }
        }
    }
    // win[a][r] stores the index b of a best choice among 0,...,a.
    std::vector<std::vector<int>> win(J+1);
    win[0]={0};
    for (int a=1;a<=J;++a) {
        win[a].resize(dist[a].size());
        for (unsigned z=0;z<win[a].size();++z) {
            int b=win[a-1][z%win[a-1].size()];
            int t=dist[b][z%dist[b].size()];
            int s=dist[a][z];
            if (s<=limit && (three[a]<<t)>(three[b]<<s)) b=a;
            win[a][z]=b;
        }
    }
    std::vector<Row> layer(1,Row(1,1));
    for (int d=1;d<=k;++d) {
        std::vector<Row> next(d+1);
        for (int h=0;h<=d;++h) {
            if (three[h]<(W(1)<<d)) continue;
            int j=std::min(h,J);
            U m=U(three[j]);
            next[h].resize(m);
            for (int b=0;b<=1;++b) if (0<=h-b && h-b<d) {
                auto &old=layer[h-b];
                for (U z=0;z<old.size();++z) if (old[z]) {
                    U r=(((b?3:1)*z+b)*((m+1)/2))%m;
                    int a=win[j][r];
                    int s=dist[a][r%dist[a].size()];
                    // Equivalent to 3^h/2^d >= 3^a/2^s.
                    if (d<=s || three[h-a]>=(W(1)<<(d-s)))
                        next[h][r]+=old[z];
                }
            }
        }
        layer.swap(next);
    }
    U total=0;
    for (const auto &l:layer) for (U c:l) total+=c;
    return total;
}

int main(int argc,char **argv) {
    if (argc<3) return 1;
    int k=std::stoi(argv[1]);
    if (k<1 || k>64) throw std::invalid_argument("1..64 bits");
    for (int i=2;i<argc;++i) {
        int j=std::stoi(argv[i]);
        if (j<0 || j>12) throw std::invalid_argument("0..12 rises");
        std::cout<<k<<' '<<j<<' '<<count(k,j)<<std::endl;
    }
}
