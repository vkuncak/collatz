// C++17. Produce and check the finite inverse-policy certificate in README.md.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int M = 531441; // 3^12
constexpr int N = 3*M;

// For each unit u mod 3^13 choose e doublings and one odd inversion.
// Costs and allowable choices are read only modulo 3^13. The output
// residue after the division is known modulo 3^12.
int main() {
    std::vector<int> v, child;
    int x=1;
    do {
        v.push_back(x%M);
        child.push_back((x%9==2 || x%9==8) ? (2*x-1)/3%M : 0);
        x=(x%2 ? x+N : x)/2;
    } while (x!=1);
    if (v.size()!=2*M) throw std::logic_error("unit cycle length");
    std::vector<int> H(M), next(M);
    int passes=0;
    for (; passes<250; ++passes) {
        // Sweep the inverse doubling cycle twice. The first lap allows
        // the second to see paths across the cut at residue 1.
        next=H;
        int cost=1000000;
        for (int lap=0; lap<2; ++lap) {
            for (int i=0; i<2*M; ++i) {
                cost+=6;
                if (child[i]) cost=std::min(cost,H[child[i]]);
                if (lap) next[v[i]]=std::max(next[v[i]],cost-7);
            }
        }
        if (next==H) break;
        H.swap(next);
    }

    // Independent verification. No reliance on convergence or optimality
    // of the preceding relaxation. Check each unit in ordinary order.
    int longest=0;
    for (int r=1; r<N; ++r) {
        if (r%3==0) continue;
        if (H[r%M]<0 || H[r%M]>47) throw std::logic_error("range");
        int u=r;
        for (int e=0; ; ++e) {
            if (e>9) throw std::logic_error("no permitted move");
            if ((u%9==2 || u%9==8) &&
                6*e+H[(2*u-1)/3%M]<=7+H[r%M]) {
                longest=std::max(longest,e);
                break;
            }
            u=2*u%N;
        }
    }
    std::cout << "Checked " << 2*M << " units modulo " << N
              << ", maximum potential " << *std::max_element(H.begin(),H.end())
              << ", longest doubling count " << longest
              << ", updating passes " << passes << "\n";
}
