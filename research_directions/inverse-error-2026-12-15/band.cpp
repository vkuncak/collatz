// Independent forward-only check. States after the first step are below L.
// Compile with GCC or Clang (unsigned __int128). See README, checkpoint 35.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

using U = std::uint64_t;
using Wide = unsigned __int128;

constexpr unsigned horizon = 160;
enum Goal { drop, leave, exact };

struct Census {
    U L, H;
    std::array<U, horizon+1> freq{}, first{};
    U undecided = 0, nodes = 0, singletons = 0;

    explicit Census(unsigned w) : L(U(1) << (w-1)), H(L/4) {}

    // Each removed part starts at x and is ordered by increasing source.
    void record(unsigned t, U x, U count) {
        if (count == 0) return;
        if (freq[t] == 0 || x < first[t]) first[t] = x;
        freq[t] += count;
    }

    static U next(U y) {
        return (y & 1) ? U((3*Wide(y)+1)/2) : y/2;
    }

    template<Goal mode> void path(unsigned t, U x, U y) {
        ++singletons;
        while (t < horizon) {
            ++t;
            y = next(y);
            if (y >= L) {
                if (mode == exact) return record(t,x,1);
                y -= L;
            }
            if (y < (mode == drop ? x : H)) return record(t,x,1);
        }
        ++undecided;
    }

    // All sources x+d*i have reached y+p*i at time t, 0 <= i < n.
    // Inputs here are already below L. Remove the low side, or the
    // side with image below its own source. Both tests are linear.
    template<Goal mode> void group(unsigned t, U x, U y, U d, U p, U n) {
        if (n == 0) return;
        U target = mode == drop ? x : H;
        U slope = mode == drop ? d : 0;
        if (y < target) {
            if (p <= slope) return record(t,x,n);
            U a = 1 + (target-y-1)/(p-slope);
            if (a >= n) return record(t,x,n);
            record(t,x,a);
            x += a*d;
            y += a*p;
            n -= a;
        } else if (p < slope) {
            U b = 1 + (y-target)/(slope-p);
            if (b < n) {
                record(t,x+d*b,n-b);
                n = b;
            }
        }
        ++nodes;
        if (n == 1) return path<mode>(t,x,y);

        assert(t < 63 && x+Wide(d)*(n-1)<L && y+Wide(p)*(n-1)<L);
        for (U r=0; r<2; ++r) {
            U s=x+d*r, z=y+p*r, m=(n+1-r)/2;
            U f=next(z);
            // Now i = r+2*j. The new stride is p or 3*p.
            // With a single child both strides can be dummy values.
            if (m == 1) {
                if (mode == exact && f >= L) record(t+1,s,1);
                else group<mode>(t+1,s,f>=L ? f-L : f,1,1,1);
                continue;
            }
            Wide qWide=(z&1) ? 3*Wide(p) : p;
            assert(f+qWide*(m-1) < 2*Wide(L));
            U q=U(qWide);
            // Exact images are increasing and below 2L, so at most one split.
            U b = f>=L ? 0 : std::min(m,1+(L-1-f)/q);
            if (b) group<mode>(t+1,s,f,2*d,q,b);
            if (b<m) {
                if (mode == exact) record(t+1,s+2*d*b,m-b);
                else group<mode>(t+1,s+2*d*b,f+q*b-L,2*d,q,m-b);
            }
        }
    }

    template<Goal mode> void run() { group<mode>(0,H,H,1,1,L-H); }

    int report() const {
        U total = undecided;
        unsigned last = 0;
        for (unsigned t=0; t<=horizon; ++t) {
            total += freq[t];
            if (freq[t]) last=t;
        }
        if (total != L-H) std::abort();
        std::cout << "states " << total << " unresolved " << undecided
                  << " nodes " << nodes << " singletons " << singletons
                  << " latest_observed " << last << " ties " << freq[last]
                  << " least " << first[last] << '\n';
        for (unsigned t=1; t<=last; ++t)
            if (freq[t]) std::cout << t << ' ' << freq[t] << ' ' << first[t] << '\n';
        return undecided ? 1 : 0;
    }
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "band WIDTH drop|leave|exact\n";
        return 2;
    }
    char *p = nullptr;
    long w = std::strtol(argv[1], &p, 10);
    if (*p != '\0' || w<3 || w>64) return 2;
    Census c(w);
    std::string command = argv[2];
    if (command == "drop") c.run<drop>();
    else if (command == "leave") c.run<leave>();
    else if (command == "exact") c.run<exact>();
    else return 2;
    return c.report();
}
