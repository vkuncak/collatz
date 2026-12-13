// Independent replay. Divide the congruence for the unknown odd factor
// by powers of three and follow parity words instead of lifting values.
// g++ -O3 -std=c++17 -fopenmp check_inverse.cpp -o check_inverse
// The output must agree with windows.txt, including every node count.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using U = unsigned __int128;
using N = std::uint64_t;
U reciprocal[1024];
int H[21] = {72250,76250,81000};

int potential(int v) {
    switch (v) {
      case 26: return 0;
      case 4: case 8: case 13: case 17: case 22: return 1;
      case 2: case 5: case 11: case 20: case 23: return 2;
      default: return 3;
    }
}

int residue[27][2];
int weight[27];

struct Tree {
    int idx, r, digits;
    N count = 0;
    int last = 0, depth = 0;

    // c = -sum_{even i<t} 2^i / 3^(r+3+h_i), with h_i preceding
    // odd steps after the run. We keep floor((c mod 2^128)/2^t).
    // An even choice toggles bit t, an odd choice leaves it alone.
    // From 'digits' onwards this bit of u must be zero.
    void test(U c, int v, int h, int t, int visits) {
        for (;;) {
            ++count;
            if (visits > 8) std::abort();
            if (visits && H[idx] + 585*(r+h+weight[v]) - 999*(t-h) <= H[idx+visits]) {
                last = std::max(last, visits);
                depth = std::max(depth, t);
                return;
            }
            if (t >= 128) std::abort();
            if (t < digits) {
                const int w = residue[v][1];
                test(c >> 1, w, h+1, t+1, visits+(w==20));
            }
            if (t < digits || (c&1)) {
                c = (c-reciprocal[r+3+h]) >> 1;
                v = residue[v][0];
            } else {
                c >>= 1;
                ++h;
                v = residue[v][1];
            }
            ++t;
            visits += (v==20);
        }
    }
};

int main() {
    U inverse = 1;
    for (int k=0; k<7; ++k) inverse *= 2-3*inverse;
    if (3*inverse != 1) std::abort();
    reciprocal[0] = 1;
    for (int i=1; i<1024; ++i) reciprocal[i] = inverse*reciprocal[i-1];
    for (int v=0; v<27; ++v) {
        weight[v] = potential(v);
        for (int b=0; b<2; ++b) {
            const int t = b ? 3*v+1 : v;
            residue[v][b] = ((t+(t%2)*27)/2)%27;
        }
    }
    for (int i=3; i<=20; ++i) {
        const int offset = i<=12 ? 70000 : -2000;
        H[i] = offset+int((317LL*(H[i-1]-offset)+199)/200);
    }
    std::cout << "i budget next min_r max_r nodes max_visits max_depth\n";
    for (int i=0; i<12; ++i) {
        int lo=0;
        while (H[i]+585*lo+1170 <= H[i+1]) ++lo;
        if (lo==0 || H[i]/1000+3+128 >= 1024) std::abort();
        int last=0, depth=0;
        N count=0;
        #pragma omp parallel for schedule(dynamic) reduction(+:count) reduction(max:last,depth)
        for (int r=lo; r<=H[i]/1000; ++r) {
            int width=1;
            while (1000*(r+width) < H[i]) ++width;
            Tree q{i,r,width};
            q.test((-reciprocal[r+3])>>1, residue[26][0], 0, 1, 0);
            count += q.count;
            last = std::max(last,q.last);
            depth = std::max(depth,q.depth);
        }
        std::cout << i << ' ' << H[i] << ' ' << H[i+1] << ' ' << lo << ' '
                  << H[i]/1000 << ' ' << count << ' ' << last << ' ' << depth << std::endl;
    }
}
