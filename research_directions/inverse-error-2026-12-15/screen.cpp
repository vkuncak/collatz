// Modular screening before a bounded exact drop check. C++17, BMI2 optional.
// The low-bit tree and the order of the bits follow Angeltveit (arXiv:2602.10466).
// Compares a plain scan, a bitmap and two factorizations of the same bitmap.
// A benchmark, not an axiom of the Lean development.
#ifdef NDEBUG
#error Keep the budget, arithmetic and comparison checks enabled
#endif
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using U = std::uint64_t;
using W = unsigned __int128;
using namespace std::chrono;
using Timer = steady_clock;
using std::vector;

constexpr int gain = 27767, cost = 47468;
constexpr U all = ~U{0};
U bit(int n) { assert(n >= 0 && n < 64); return U{1} << n; }
template<class T> T step(T v) { return (v >> 1) + ((v & 1) ? v+1 : 0); }
int pop(U m) { return __builtin_popcountll(m); }
int low(U m) { assert(m); return __builtin_ctzll(m); }
U deposit(U x, U positions) {
#ifdef __BMI2__
    return _pdep_u64(x, positions);
#else
    U y = 0;
    for (; positions; positions &= positions-1, x >>= 1)
        if (x & 1) y |= positions & -positions;
    return y;
#endif
}
U join(U u, U v, unsigned offset) {
    return offset == 0 ? u : (u >> offset) | (v << (64-offset));
}
U inverse(U odd) {
    U y = 1;
    for (int i=0; i<6; ++i) y *= 2 - y*odd;
    assert(y*odd == 1);
    return y;
}
U pow3(int n) {
    U p = 1;
    for (; n; --n) p *= 3;
    return p;
}

// All or none once the next z parities cannot affect the outcome.
// Remainder cases have an offset and a stride for the lookup on z bits.
struct Lane {
    U y, p;
    int score;
    void advance(int n) {
        for (int i=0; i<n && score>0; ++i) {
            if (y&1) { score += gain; p *= 3; }
            else score -= cost;
            y = step(y);
        }
    }
};
// Shared by all rows of the factored (mode 3) sieve. Each 16-bit code
// indexes one short cyclic table. Remapping l -> phase+l is local to it.
struct Last {
    U mask=0;
    vector<U> bits;
    int floor=0;
    U init(int a,int d,int z) {
        mask=bit(z)-1;
        floor=cost*(a+d)/(gain+cost);
        for (int j=floor+1;(gain+cost)*j<=cost*(a+d+z);++j) {
            U p=pow3(j);
            for (U r=0; r<=mask; ++r) {
                if (r%64==0) bits.push_back(0);
                Lane v{(r*p)&mask,p,(gain+cost)*j-cost*(a+d)};
                v.advance(z);
                bits.back()|=U(v.score>0)<<(r&63);
            }
        }
        return sizeof(U)*bits.size();
    }
    std::uint16_t pack(int a,int d,Lane v) const {
        int j=(v.score+cost*(a+d))/(gain+cost);
        U idx=(j-floor-1)*(mask+1) + ((inverse(v.p)*v.y)&mask);
        assert(idx<bit(16) && (idx>>6)<bits.size());
        return idx;
    }
    U test(U idx,U l) const {
        U ix=(idx&~mask)|((idx+l)&mask);
        return (bits[ix>>6]>>(ix&63))&1;
    }
} last;
struct Dir { U fixed, mixed, offset; };
struct Table {
    int b=0, d=0, credit=0;
    U slope=0, inv=0;
    vector<Dir> dir;
    vector<std::uint16_t> codes;
    vector<U> words;
    Lane prefix(U r, int length) const {
        // Only the low b bits of the input are relevant. Modular wraps in
        // the phase and stride are intentional. b<=24 makes step safe.
        Lane v{(r*slope)&(bit(b)-1),slope,credit};
        v.advance(length);
        return v;
    }
    void init(int a, int h, int look, int z, int mode) {
        credit = (gain+cost)*h-cost*a;
        b = look; d=b-z;
        assert(credit > 0);
        if (!mode || credit > cost*b) { b=0; return; }
        slope = pow3(h);
        inv = inverse(slope);
        if (mode==1) words.resize(bit(b-6));
        // Evaluate each low lane once. The high z-bit alphabet has a shared
        // table of maximum score deficits, irrespective of the low lane.
        vector<int> dip(mode==3?0:bit(z));
        for (U r=0; r<dip.size(); ++r) {
            U y=r;
            int loss=0;
            for (int j=0; j<z; ++j) {
                loss += (y&1) ? -gain : cost;
                dip[r] = std::max(dip[r],loss);
                y=step(y);
            }
        }
        if (mode!=1) dir.reserve(bit(d-6));
        for (U r=0;r<bit(d);r+=64) {
            Dir e{0,0,mode==3?codes.size():words.size()};
            Lane lanes[64];
            int m=0;
            for (int j=0; j<64; ++j) {
                Lane v=prefix(r+j,d);
                if (v.score>cost*z) e.fixed |= bit(j);
                else if (v.score>0) {
                    lanes[m++]=v;
                    e.mixed |= bit(j);
                }
            }
            if (mode!=1) {
                dir.push_back(e);
                if (m==0) continue;
            }
            if (mode==3) {
                for (int j=0; j<m; ++j) codes.push_back(last.pack(a,d,lanes[j]));
                continue;
            }
            if (mode==2) words.resize(e.offset + m*bit(z-6));
            for (U l=0; l<bit(z); ++l) {
                U w=0;
                for (int j=0; j<m; ++j) {
                    auto &v=lanes[j];
                    w |= U(dip[v.y&(bit(z)-1)] < v.score) << j;
                    v.y += v.p;
                }
                if (mode==1) {
                    words[(r>>6)+(l<<(d-6))]=e.fixed|deposit(w,e.mixed);
                    continue;
                }
                auto ix=e.offset+(l*m>>6);
                int off=l*m&63;
                words[ix] |= w << off;
                if (off+m>64) words[ix+1] |= w >> (64-off);
            }
        }
        codes.shrink_to_fit();
        if (mode==2) words.push_back(0); // permits one word of read-ahead
        words.shrink_to_fit();
    }
    template<int mode> U block(U r) const {
        if constexpr (mode==1) return words[r>>6];
        auto &e=dir[(r&(bit(d)-1))>>6];
        if (!e.mixed) return e.fixed;
        if constexpr (mode==3) {
            U z=0;
            auto at=e.offset;
            for (U u=e.mixed;u;u&=u-1) z|=last.test(codes[at++],r>>d)<<low(u);
            return e.fixed|z;
        }
        U pos=(r>>d)*pop(e.mixed), idx=e.offset+(pos>>6);
        return e.fixed | deposit(join(words[idx],words[idx+1],pos&63),e.mixed);
    }
    template<int mode> U mask(U y) const {
        if (mode==0 || !b) return all;
        U r=(y*inv)&(bit(b)-1);
        return join(block<mode>(r),block<mode>((r+64)&(bit(b)-1)),r&63);
    }
    U bytes() const { return dir.size()*sizeof(Dir)+words.size()*sizeof(U)+codes.size()*sizeof(codes[0]); }
};
constexpr int jump = 11;
struct Jump { unsigned y,p; };
Jump skip[1<<jump];
void setup() {
    for (unsigned r=0; r<1<<jump; ++r) {
        unsigned p=1,y=r;
        for (int i=0; i<jump; ++i) {
            if (y&1) p*=3;
            y=step(y);
        }
        skip[r]={y,p};
    }
}
// Successful exit requires an actual smaller iterate. Sampling once per
// jump can postpone detection. It cannot invent an earlier drop.
void tail(U x,U y) {
    for (unsigned i=0;i+jump<=2048;i+=jump) {
        auto j=skip[y&((1<<jump)-1)];
        if (y >= bit(57)) {
            W v=y;
            for (unsigned t=i; t<2048; ++t) {
                assert(v<(W{1}<<126));
                v=step(v);
                if (v<x) return;
            }
            break;
        }
        y=j.p*(y>>jump)+j.y;
        if (y<x) return;
    }
    std::abort();
}
struct Check {
    int k,a,b,z;
    bool validate, ancestry;
    U leaves=0, visits=0, digest=0;
    U initial[9]{};
    Table tab[40];
    template<int mode> void tree(int d,int h,U x,U y,U p,bool stillOdd=false,bool firstEven=false) {
        if ((gain+cost)*h<=cost*d) return;
        if (d==a) {
            ++leaves;
            U m=tab[h].mask<mode>(y);
            if (ancestry) m &= initial[x%9];
            if (validate && mode!=0) {
                for (int j=0; j<64; ++j) {
                    W v=y+W(p)*j;
                    U u=x+(U(j)<<a);
                    bool alive=true;
                    for (int t=0; t<b; ++t) {
                        v=step(v);
                        if (v<u) { alive=false;break; }
                    }
                    if (ancestry) alive &= u%3!=2 && u%9!=4;
                    assert(((m>>j)&1)==alive);
                }
            }
            while (m) {
                U r=low(m);
                m&=m-1;
                U u=x+(r<<a), v=y+r*p;
                ++visits;
                digest+=u;
                tail(u,v);
            }
            return;
        }
        for (int i=0;i<=1;i++) {
            U v=y+i*p;
            bool odd=v&1;
            if (ancestry && firstEven && !odd) continue;
            tree<mode>(d+1,h+odd,x+(U(i)<<d),step(v),odd?3*p:p,
                       stillOdd && odd,stillOdd && !odd);
        }
    }
    template<int mode> void run() {
        // k<=40, so at the split y + p*m < 64*3^34 <= 2^60.
        assert(k>=9 && k<=40 && b>=12 && b<=24 && z>=6 && z<=12 && b-z>=6);
        auto start=Timer::now();
        U bytes=0;
        if constexpr (mode==3) bytes=last.init(a,b-z,z);
        for (int i=0;i<9;++i) for (int j=0;j<64;++j) {
            U u=i+(U(j)<<a);
            if (u%3!=2 && u%9!=4) initial[i]|=bit(j);
        }
        for (int h=0;h<=a;h++) if ((gain+cost)*h>cost*a) {
            tab[h].init(a,h,b,z,mode);
            bytes+=tab[h].bytes();
        }
        auto ready=Timer::now();
        tree<mode>(2,2,3,8,9,true,false);
        auto end=Timer::now();
        auto ms=[](auto d){return duration_cast<microseconds>(d).count()/1000.0;};
        std::cout << k << ' ' << b << ' ' << ancestry << ' ' << mode << ' '
                  << leaves << ' ' << visits << ' ' << digest << ' ' << bytes
                  << ' ' << ms(ready-start) << ' ' << ms(end-ready) << ' '
                  << ms(end-start) << '\n';
    }
};
template<int mode> void test(int k,int b,int z,bool check,bool ancestry) {
    Check c{}; c.k=k;c.a=k-6;c.b=b;c.z=z;c.ancestry=ancestry;c.validate=check;
    c.run<mode>();
}
// screen k b [z [mode [smaller]]]. Modes 0 no screen, 1 dense,
// 2 packed, 3 factored, -1 all. For k<=22 compare every tested bit
// with a direct replay. The two extra sieves are enabled by smaller=1.
int main(int argc,char**argv) {
    assert(argc>=3 && argc<=6);
    int k=std::atoi(argv[1]), b=std::atoi(argv[2]);
    int z=argc>3?std::atoi(argv[3]):6;
    int mode=argc>4?std::atoi(argv[4]):-1;
    int anc=argc>5?std::atoi(argv[5]):0;
    setup();
    assert(mode>=-1 && mode<=3);
    for (int j=0; j<4; ++j) if (mode==-1 || mode==j) {
        if (j==0) test<0>(k,b,z,false,anc);
        if (j==1) test<1>(k,b,z,k<=22,anc);
        if (j==2) test<2>(k,b,z,k<=22,anc);
        if (j==3) test<3>(k,b,z,k<=22,anc);
    }
}
