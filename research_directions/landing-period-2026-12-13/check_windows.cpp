// Exact check of the first 12 entries of the height schedule in PERIOD.md.
// No floating point, cycle search or assumptions on the distribution of parity words.
// Compile with g++ -O3 -std=c++17 -fopenmp check_windows.cpp -o check_windows
// OpenMP is optional. Omitting -fopenmp gives the same rows in one thread.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Bits = unsigned __int128;
using Count = std::uint64_t;

constexpr int K = 12;
constexpr int max_skips = 8;
constexpr int f[27] = {0,2,1,0,0,1,0,2,0,0,2,1,0,0,2,0,2,0,0,2,1,0,0,1,0,2,-1};
constexpr int budget[K + 1] =
  {72250,76250,81000,87435,97635,113802,139427,180042,244417,346451,508175,764508,1170796};

struct Edge { int residue, gain; };
Edge edges[27][2];
int limit[K + max_skips + 1];

[[noreturn]] void failure(const char *msg) {
    std::cerr << "Unproved window. " << msg << '\n';
    std::abort();
}

struct Check {
    int i, width;
    Count nodes = 0;
    int most = 0, depth = 0;

    // There are j visits since the cut. The current value has residue v
    // modulo 27, and g bounds 1000 times its potential. Its low 128-t
    // bits are n for the least odd u in the current progression.
    // Adding 2^t to u adds a to that value. All earlier parities stay fixed.
    void follow(int t, int j, int v, int g, Bits n, Bits a) {
        for (;;) {
            ++nodes;
            if (j > max_skips) failure("Too many visits");
            if (j > 0 && g <= limit[i+j]) {
                most = std::max(most, j);
                depth = std::max(depth, t);
                return;
            }
            if (t == 128) failure("No parity bit left");

            // Until t bits specify u, visit both choices for its next bit.
            // Unsigned arithmetic modulo 2^128 is intentional. Division
            // by 2 then retains at least 128-(t+1) correct bits.
            if (t < width) {
                const Bits other = n+a;
                const int b = int(other & 1);
                const Edge e = edges[v][b];
                follow(t+1, j+(e.residue == 20), e.residue, g+e.gain,
                       (b ? 3*other+1 : other) >> 1, b ? 3*a : a);
            }
            const int b = int(n & 1);
            const Edge e = edges[v][b];
            v = e.residue;
            j += (v == 20);
            g += e.gain;
            n = (b ? 3*n+1 : n) >> 1;
            if (t+1 < width && b) a *= 3;
            ++t;
        }
    }
};

int main() {
    for (int v=0; v<27; ++v) for (int b=0; b<2; ++b) {
        const int w = 14*((b ? 3 : 1)*v + b)%27;
        edges[v][b] = {w,(b ? 585 : -999) + 585*(f[w]-f[v])};
        if (v%3 && edges[v][b].gain > 1170*(w==20)+585*(w==26 && v==26))
            failure("Bad residue inequality");
    }
    for (int i=0; i<=K; ++i) limit[i]=budget[i];
    for (int i=K+1; i<=K+max_skips; ++i)
        limit[i]=int((317LL*limit[i-1]+199)/200)+1170;

    std::cout << "i budget next min_r max_r nodes max_visits max_depth\n";
    for (int i=0; i<K; ++i) {
        // If there is no loop, or at most lo-1 loop steps, the potential
        // inequality already gives the required bound at the next visit.
        if (budget[i]+1170 > budget[i+1]) failure("Insufficient increment");
        const int lo = (budget[i+1]-budget[i]-1170)/585+1;
        const int hi = budget[i]/1000;
        Count nodes=0;
        int most=0,depth=0;
        #pragma omp parallel for schedule(dynamic) reduction(+:nodes) reduction(max:most,depth)
        for (int r=lo; r<=hi; ++r) {
            // If the loop starts at 27*2^r*u-1, then 0<u<2^width and u
            // is odd. After r rises the forced even step leads to residue 13.
            const int width = std::max(1,(budget[i]-1000*r+999)/1000);
            if (width >= 128) failure("Factor too wide");
            Bits a=27;
            for (int t=0; t<r; ++t) a*=3;
            Check h{i,width};
            h.follow(1,0,13,budget[i]+585*r+edges[26][0].gain,(a-1)>>1,a);
            nodes+=h.nodes;
            most=std::max(most,h.most);
            depth=std::max(depth,h.depth);
        }
        std::cout << i << ' ' << budget[i] << ' ' << budget[i+1] << ' '
                  << lo << ' ' << hi << ' ' << nodes << ' ' << most << ' '
                  << depth << std::endl;
    }
}
