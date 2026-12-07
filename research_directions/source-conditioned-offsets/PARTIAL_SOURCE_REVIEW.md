# Independent review of partial-source conditioning

Reviewed file: `../partial-conditioning/PARTIAL_SOURCE_CONDITIONING.md`.

## Result

**Passed.** The exact source-cylinder factorization, offset translation, rational restart, retained-conductor conclusions, fractional-moment bound, and conductor counterexamples are sound. The linear-precision corollary added subsequently also passes. The conclusions remain ensemble statements; no actual residual descent is inferred.

## 1. Source bits and censoring

For h<=s, reducing the exact-source filter modulo 2^h correctly removes the 2^s term. The strict stopping convention `T_p<h` is essential and is implemented consistently. A checkpoint at time h is not yet visible as a parity input.

The numerator expansion at a formal checkpoint with S_j<h forces valuation exactly S_j for every completed checkpoint. At the last checkpoint below h, the remaining congruence forces the next actual valuation to be at least h-S_j. Thus the event fixes the actual complete prefix and censors only the next valuation. Subtracting c-1, rather than c, gives positive adjusted parts and the exact total u=s-h+1.

The empty cases p>=n and u<m are correct. They cover the source prefix already containing more visible odd inputs than an n-step,total-s word could supply, and an insufficient remaining division budget respectively.

The binomial probability follows directly from the bijection and agrees with the binary-word count: the h-bit source prefix has p+1 ones, leaving s-h free interior positions with n-p-1 ones.

## 2. Translation and rational restart

Only the first forward-offset summand changes when the first remaining valuation is increased by c-1. Combining this with the fixed-prefix affine composition gives

    Delta = 3^(m-1)*2^(-s)*(3B_p+2^(T_p)-2^(h-1)).

The equality is over ordinary dyadic rationals, so it implies the translated residue laws at every power of three. Modulo3, the parenthesis is `2^(T_p)*(1-2^(c-1))`. Hence c odd gives an additional factor3, whereas c even gives valuation exactly m-1. The Fourier magnitude remains unchanged even when that phase is nontrivial, so the guarantee extends through conductor3^m.

The restart zeta is positive: the integer `2^(1-c)*(3z_p+1)` is even and at least2. Its numerator after subtracting1 is odd, so zeta is an odd 2-adic rational. Reducing modulo3 shows that it is an ordinary integer exactly when c is odd. The endpoint formula remains dyadic in either case; the text correctly avoids reducing zeta modulo3 when its denominator is3.

## 3. Linear source precision

For s/n in [a,b] above kappa and h-1<=delta*n with delta<min(1,a-kappa),

    p<=h-1<=delta*n<n,
    m=n-p>0,
    u>= (a-delta)n>kappa*n>n>=m.

Therefore every odd cylinder is nonempty. Also

    (a-delta)<=u/m<=b/(1-delta),

which lies in a fixed compact supercritical interval. The retained depth through floor((1-delta)n) follows from m>= (1-delta)n. The strict upper bound on delta is required to retain the uniform drift gap.

## 4. Uniform fractional moment

At theta=0, the derivative of log r_mu(theta) is log3-mu*log2, uniformly negative on a compact supercritical interval. A common positive theta and common rho<1 therefore exist.

For the first j<=m/2 letters, the negative-binomial maximum-mass / at-mean-mass ratio is O(sqrt(m/(m-j)))=O(1). For j>m/2, the crude O(sqrt(m)) loss is multiplied by rho^j and its sum is uniformly bounded. This includes j=m. Concavity/subadditivity of the positive fractional power justifies summing the terms. There is no remaining sqrt(m) factor in the final moment bound.

## 5. Conductor obstruction and examples

The primitive frequency2^u cancels the dyadic offset denominator before evaluating the character. The inequality `|exp(2*pi*i*x)-1|<=2*pi*|x|^theta` is valid for all real x: use the Lipschitz bound when |x|<=1 and the trivial bound2 otherwise. The resulting lower bound tends to one when the conductor outgrows the unspent division budget by a fixed linear margin.

For z=1,n=4q,s=8q,h=2q+1, the exact quantities are p=q,c=1,m=3q,u=6q. Both means are2. The ratio2^u/3^n=(64/81)^q gives the stated full-conductor failure. The explicit first-moment alternative follows from E F_m=m/3 and the central-binomial mass bound; its constant8*pi/3 is correct.

The censored example with odd n and z=(2^(n+1)-1)/3 has first valuation h=n+1, so p=0 but adjusted total u=n. The fiber is indeed the singleton (n+1,1,...,1). This is a partial-source example: for n>1 that completion need not be the full actual word of z. The draft does not claim otherwise.

The surviving depth is not claimed optimal. The exact positive theorem and the negative conductor regime leave an intervening range unclassified, as the scope section states.
