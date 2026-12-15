// Modular verification experiment with arbitrary shorter inverse words.
// Fixed 64 lanes per low part. Checks CONVERGENCE, not a first-drop count.
// Build with g++ -std=c++17 -O3 -march=native -Wall -Wextra
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using W=unsigned __int128;
using Timer=std::chrono::steady_clock;
constexpr int gain=27767,cost=47468,point=gain+cost;
constexpr U ones=~U{0};
template<class T> T step(T v) { return (v>>1)+((v&1)?v+1:0); }
U bit(int i) { assert(i>=0 && i<64);return U{1}<<i; }
U pow3(int i) { U v=1;for (;i;--i) v*=3;return v; }
U inverse(U x) { U r=1;for (int i=0;i<6;i++) r*=2-x*r;assert(x*r==1);return r; }
U join(U lo,U hi,int i) {return i?(lo>>i)|(hi<<(64-i)):lo;}
constexpr int jump=11;
struct Jump { unsigned value, scale; };
Jump table[1<<jump];
void init() {
    for (unsigned x=0;x<1U<<jump;++x) {
        unsigned v=x,p=1;
        for (int i=0;i<jump;++i) {
            if (v&1) p*=3;
            v=step(v);
        }
        table[x]={v,p};
    }
}
bool drop(U x,U y) {
    for (int i=0;i+jump<=2048;i+=jump) {
        if (y>=bit(57)) {
            W v=y;
            for (;i<2048;++i) {
                assert(v<(W{1}<<126));
                v=step(v);
                if (v<x) return true;
            }
            break;
        }
        auto u=table[y&((1<<jump)-1)];
        y=u.value+(y>>jump)*u.scale;
        if (y<x) return true;
    }
    return false;
}

struct Reward {
    std::vector<int> best[14];
    U memory=0;
    void build(int J) {
        best[0]={0}; memory=4;
        for (int j=1;j<=J;++j) {
            unsigned m=pow3(j),n=m/3;
            best[j].resize(m);
            memory+=m*sizeof(int);
            for (unsigned y=0;y<m;++y) {
                // Invert e halvings, then an odd step. Anything longer
                // has nonpositive total score even with all j odd steps.
                unsigned z=y;
                int value=0;
                for (int e=0;e*cost<j*gain;e++) {
                    if (z%3==2) value=std::max(value,gain-cost*e+best[j-1][(2*(z/3)+1)%n]);
                    z=z>=m-z?z-(m-z):2*z;
                }
                best[j][y]=value;
            }
        }
    }
    int get(int J,int h,U y) const {
        auto &z=best[std::min(J,h)];
        return z[y%z.size()];
    }
};

struct Bitmap {
    U inv=0;
    std::vector<U> words;
    U query(U y) const {
        if (words.empty()) return ones;
        U m=words.size()-1,r=y*inv;
        return join(words[(r>>6)&m],words[((r>>6)+1)&m],r&63);
    }
};
struct Scan {
    int k,a,b,J,P,mode;
    Reward reward;
    U tern=0;
    std::vector<U> mask;
    Bitmap bitmap[40];
    U leaves=0,calls=0,sum=0,limit=0,fail=0;
    U tables=0,peak=0;
    bool small;
    std::vector<bool> kept;
    Scan(int k,int b,int J,int P,int mode): k(k),a(k-6),b(b),J(J),P(P),mode(mode),small(k<=20) {
        assert(9<=k && k<=40 && 6<=b && b<=24 && 0<=P && P<=13 && J>=0 && J<=13);
        assert(mode>=0 && mode<=3);
        if (small) kept.resize(bit(k));
    }
    int required(U r,int steps) const {
        int h=0,v=0,need=0;
        for (int i=0;i<steps;i++) {
            bool odd=r&1;
            r=step(r);
            h+=odd;
            v+=odd?gain:-cost;
            // Local odd inputs alone supply enough ternary digits.
            int rival=(J && v<J*gain)?reward.get(J,h,r):0;
            need=std::max(need,rival-v);
        }
        return need;
    }
    void fill(std::vector<unsigned char> &cut,int d,int h,U r,U y,U p,int need) const {
        int val=h*point-d*cost;
        int opponent=(J && need+val<J*gain)?reward.get(J,h,y):0;
        need=std::max(need,opponent-val);
        if (d==b) {
            cut[r]=(cost*a+need+point-1)/point;
        } else {
            fill(cut,d+1,h+(y&1),r,step(y),(y&1)?3*p:p,need);
            y+=p;
            fill(cut,d+1,h+(y&1),r+bit(d),step(y),(y&1)?3*p:p,need);
        }
    }
    void build() {
        reward.build(std::max(J,P));
        tern=pow3(P);
        mask.resize(tern);
        for (U r=0;r<tern;++r)
            for (int m=0;m<64;m++)
                if (reward.best[P][(r+(U(m)<<a))%tern]==0) mask[r]|=bit(m);
        tables=reward.memory+sizeof(U)*mask.size();
        std::vector<unsigned char> cut(bit(b));
        fill(cut,0,0,0,0,1,0);
        if (small) for (U r=0;r<cut.size();++r)
            assert(cut[r]==(cost*a+required(r,b)+point-1)/point);
        // Reorder by the prefix slope. Under y -> y+3^h the lookup
        // position advances by one. Prefix survival implies h>cost*a/point.
        for (int h=cost*a/point+1;h<=a && h*point<cost*(a+b);h++) {
            U p=pow3(h),m=bit(b)-1;
            auto &u=bitmap[h];
            u.inv=inverse(p);
            u.words.resize(bit(b-6));
            tables+=sizeof(U)*u.words.size();
            for (U r=0;r<=m;r+=64) {
                U word=0;
                for (int i=0;i<64;++i) word|=U(cut[((r+i)*p)&m]<=h)<<i;
                u.words[r>>6]=word;
            }
        }
        peak=tables+cut.size();
    }
    void tree(int i,int h,U x,U y,U p,bool initial,bool afterRun) {
        int value=h*point-i*cost;
        if (value<=0) return;
        if ((mode&2) && J && value<J*gain && value<reward.get(J,h,y)) return;
        if (i==a) {
            ++leaves;
            U v=bitmap[h].query(y) & mask[x%tern];
            while (v) {
                int m=__builtin_ctzll(v);
                v&=v-1;
                U r=x+(U(m)<<a);
                ++calls;
                sum+=r;
                if (small) kept[r]=true;
                if (!drop(r,y+m*p)) {++fail;limit=r;}
            }
            return;
        }
        for (int bitval=0;bitval<=1;++bitval) {
            U z=y+bitval*p;
            bool odd=z&1;
            if ((mode&1) && afterRun && !odd) continue;
            tree(i+1,h+odd,x+(U(bitval)<<i),step(z),odd?3*p:p,initial&&odd,initial&&!odd);
        }
    }
    void run() {
        auto start=Timer::now();
        init();
        build();
        auto ready=Timer::now();
        tree(2,2,3,8,9,true,false);
        auto end=Timer::now();
        auto time=[](auto x){return std::chrono::duration<double>(x).count();};
        std::cout<<k<<" "<<b<<" "<<J<<" "<<P<<" "<<mode<<" "<<leaves<<" "<<calls<<" "
            <<sum<<" "<<tables<<" "<<peak<<" "<<fail<<" "<<limit<<" "
            <<time(ready-start)<<" "<<time(end-ready)<<" "<<time(end-start)<<std::endl;
    }
};
// inverse k b J P mode [list]
// k-bit interval, b binary steps, J internal and P initial inverse odd
// steps. Mode bit 0 removes initial 1^a00, bit 1 tests prefix rivals.
// Use J=0 for ordinary descent. The convergence argument for internal
// comparisons uses the existing checked small interval through 2^16.
int main(int argc,char **argv) {
    assert(argc==6 || argc==7);
    Scan x(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]),
           std::atoi(argv[4]),std::atoi(argv[5]));
    x.run();
    if (argc==7) {
        assert(x.small && std::string(argv[6])=="list");
        for (U i=0; i<x.kept.size(); ++i) if(x.kept[i]) std::cout << i << '\n';
    }
}
