# Ordinary source height, exact selection, and the remaining target debt

## Status and purpose

The statements below are deterministic consequences of the established source filter and censored-restart identity. They identify an exact finite interface for the remaining source-specific problem. They do not prove a new uniform descent range for the residual family.

There are two separate restrictions. Prescribing about half the complete source bits can indeed identify the actual source once its ordinary height is imposed, but that height event already selects at most one word. Also, a supercritical adjusted valuation mean pays for contraction relative to the censored restart, while the original target can still be much smaller than that restart. The no-descent inequality below measures the remaining difference exactly.

All logarithms with subscript 2 are real logarithms. Put kappa=log_2(3).

## 1. Exact ordinary-height selection

Let y0 be a positive odd integer, let h=bitlength(y0), and suppose h<=s. Thus

    2^(h-1) <= y0 < 2^h.

For a positive composition a of s into n parts, let R_(n,s)(a) be its least positive odd exact-source representative modulo P=2^(s+1), and let

    E_h(y0)={a:R_(n,s)(a)=y0 mod2^h}.

### Theorem 1: height selection is the full source filter

On E_h(y0),

    R_(n,s)(a)<2^h  iff  R_(n,s)(a)<=y0  iff  R_(n,s)(a)=y0.

If the fiber is nonempty and the adjusted parameters are m=n-p and u=s-h+1, its exact conditional height probability is

    P(R_(n,s)<2^h | E_h(y0))
      = 1_{S_n(y0)=s} / binom(u-1,m-1).

Here S_n(y0) is the division total of the actual first n Syracuse valuations of y0.

#### Proof

The positive representatives in the prescribed h-bit residue class have the form

    y0+j*2^h,   0<=j<2^(s+1-h).

Only j=0 lies below 2^h, and no positive representative lies below y0. The exact-source theorem says that a word with R=y0 must be the unique actual first n valuations of y0. Such a word belongs to C_(n,s) precisely when its actual total is s. The fiber cardinality is binom(u-1,m-1), by the exact partial-source factorization. This proves all assertions.

The same conclusion holds with any ordinary interval of length less than 2^h containing y0 and no other point of its h-bit source class. In particular, half of the complete source precision is enough when y0<2^h and 2h<=s+1. This is not a loss of arithmetic information: the ordinary-height restriction supplies the missing selection.

### A sharp discrepancy restriction at this scale

Put M0=binom(u-1,m-1). The normalized interval [0,2^h/P) has length 2^(-u). If the actual word is present in C_(n,s), then

    |P(R/P<2^(-u) | E_h(y0))-2^(-u)|
      =1/M0-2^(-u) >= 1/(2M0).

Indeed M0<=2^(u-1). Therefore a source-uniform ordinary-interval error smaller than 1/(2M0) is impossible at this height window, even before imposing a bad-path condition. A source-specific estimate excluding bad words must use the bad-path restriction; general equidistribution cannot uniformly exclude every such height-selected point.

### Boundary family with adjusted mean exactly two

For every even k>=2, take

    y0=(2^k-1)/3,   n=k,   a=(k,2,...,2),
    s=3k-2,   h=k-1.

These are the actual valuations: the first step reaches 1 and every later valuation is 2. The source has bit length h, and h<(s+1)/2. Since its first valuation k exceeds h, one has p=0, c=h=k-1, m=k, u=2k. The adjusted word is (2,...,2), and its rational restart is the ordinary integer zeta=1.

Consequently the height event has probability

    1/binom(2k-1,k-1)

inside a uniform adjusted mean-two ensemble, while its normalized interval length is 2^(-2k). The source height grows without bound. This is an explicit obstruction to converting an arbitrary-mean supercritical source distribution into an error below the single-word scale. The example reaches one in its first step and descends strictly from its source when k>=4; it is a boundary example for information and discrepancy, not a nontrivial bad Collatz orbit.

## 2. Exact target debt after a censored source prefix

Fix an original descent target N>=1 and an actual positive odd source y0. Write its actual odd checkpoints as y_j, valuations a_j, and totals T_j. Choose h with 1<=h<=T_n and define

    p=max{j:T_j<h},   c=h-T_p,
    m=n-p,   u=T_n-h+1,
    b=(a_(p+1)-c+1,a_(p+2),...,a_n).

The censored restart is

    zeta=[2^(1-c)(3y_p+1)-1]/3.

It is positive and has denominator at most three. It is an ordinary odd integer exactly when c is odd. Define z_0=zeta and z_i=y_(p+i) for 1<=i<=m. Then

    z_i=(3z_(i-1)+1)/2^(b_i),
    y_n=Lambda*zeta+F_m(b),   Lambda=3^m/2^u.

### Theorem 2: exact no-descent debt and offset localization

Suppose the actual remaining checkpoints satisfy z_i>=N for 1<=i<=m. Then

    zeta >= (2N-1)/3,

and, with

    E_N(m)=(1+1/(2N-1))*(1+1/(3N))^(m-1),

one has

    N <= y_n <= Lambda*zeta*E_N(m),
    0<F_m(b)<=Lambda*zeta*(E_N(m)-1).

In particular,

    u-kappa*m <= log_2(zeta/N)+log_2 E_N(m).

In particular, if an actual total satisfies

    Lambda*zeta*E_N(m)<N,

then an actual checkpoint has descended below N by the end of this suffix. The claim is about the original target N, not merely descent below zeta.

#### Proof

The first adjusted endpoint is an actual integer at least N. Since b_1>=1,

    3zeta+1=2^(b_1) z_1 >=2N.

This gives the lower bound for zeta. Multiplying the actual affine ratios gives the exact real identity

    y_n/zeta=Lambda*product_(j=0)^(m-1)(1+1/(3z_j)).

The first correction factor is at most 1+1/(2N-1), and all later factors are at most 1+1/(3N). This proves the endpoint and logarithmic inequalities. Subtract Lambda*zeta from the endpoint identity to obtain the offset estimate. The descent implication is the contrapositive.

With

    t_N(m)=1/(2N-1)+(m-1)/(3N),

the same proof gives E_N(m)<=exp(t_N(m)) and

    F_m <= Lambda*zeta*t_N(m)*exp(t_N(m)).

Thus survival localizes the ordered real offset to relative size O(m/N) when m=o(N). This is a deterministic survival restriction, not an assertion that an actual offset samples its ensemble limiting law.

### The exact endpoint test and its unavoidable gap

For any positive formal word b of the stated total, put

    G=N-Lambda*zeta.

Then endpoint descent is exactly the inequality F_m(b)<G. If G<=0, no positive formal word with that multiplier can have endpoint below N, because F_m(b)>0. In particular, in the range

    0<u-kappa*m<=log_2(zeta/N),

the adjusted mean is supercritical, yet endpoint descent below N is impossible for every such formal word. This does not rule out a path that descended earlier and subsequently rose again; the statement concerns this endpoint test.

If G>0, a genuine endpoint certificate must exploit the ordered inequality F_m<G, or its equivalent source-specific arithmetic statement. The universal survival bound supplies a certificate when G>Lambda*zeta*(E_N(m)-1). The unresolved part is not removed by asserting a supercritical adjusted mean alone.

## 3. Monotonicity and a localized induction certificate

For a fixed word b, the endpoint is increasing in the initial real source: its derivative is Lambda>0. When Lambda<1, endpoint descent relative to that same source is equivalent to

    zeta > F_m/(1-Lambda).

This threshold does not replace the original-target condition F_m<N-Lambda*zeta.

If c is odd and 0<zeta<N, an ordinary-integer induction argument becomes available: if convergence to one is already established for every positive integer smaller than N, the actual orbit of zeta converges, and its first adjusted step joins the original suffix. Hence the original source also eventually descends below N. This is a conditional induction certificate, not a new proof that the needed smaller orbit is known.

Under the survival premise of Theorem 2, such an integer restart must lie in the narrow interval

    (2N-1)/3 <= zeta < N.

It cannot produce an arbitrarily small verified input while the actual suffix remains above N. For even c the restart has denominator three, so ordinary-integer induction does not apply to it.

## 4. Specialization to the actual residual source

Let

    L=2*3^r+1,  N=2^L-1,
    c_r=29 for odd r and13 for even r,
    H=(3^(L+2)+c_r)/64,
    b0=v_2(H),  y0=H/2^b0,
    h=bitlength(y0),  n=floor(17L/8).

If y0<N, normalization has already supplied an actual descent. Otherwise h>=L. The ordinary source formula gives the useful exact bound

    b0+h < kappa*L-1.

Indeed 2^(b0+h)<=2^(b0+1)y0=(3^(L+2)+c_r)/32<3^L/2, since c_r<7*3^L.

Since n>=2L and kappa<2, one has h<n. Thus **every positive composition total s>=n already satisfies h<=s**, so Theorem 1 applies to all candidate totals for the n-step objective. If additionally s/n>kappa, then

    2h<2kappa*L-2b0-2<=kappa*n-2<s-2,

so the height-selecting precision is strictly less than half of the complete source precision s+1.

For every s>=n,

    #{a in C_(n,s): E_h(y0), R_(n,s)(a)<2^h}
      =1_{S_n(y0)=s}.

In particular the original balance failure is the exact finite count

    sum_(s=n)^(4L-b0-1)
      #{a in C_(n,s): E_h(y0), R_(n,s)(a)<2^h}
       =1_{S_n(y0)<4L-b0}.

This is a precise finite reduction of the required valuation target. It is not an estimate: the source selects a single actual total as well as a single word, and choosing a favorable fixed total does not prove that the source chooses it.

### Cutoff survival and the number of completed valuations

Suppose every actual shortcut state x_0,...,x_h from y0 is at least N, including the endpoint at time h. Exactly k=p+1 odd inputs occur in these h steps. The affine offset of this binary prefix is at most (3/2)^k-1: its jth odd contribution has at least k-j+1 remaining divisions. Since y0<2^h, the state x_h satisfies

    N<=x_h<3^(p+1)+(3/2)^(p+1)-1<2*3^(p+1)-1.

For N=2^L-1 this yields

    kappa*p > L-1-kappa.

This lower bound, combined with b0+h<kappa L-1, can put fixed totals near4L-b0 into a supercritical adjusted ensemble. It must be compared with the full no-descent inequality before being interpreted as progress.

### Exact comparison with the existing balance gap

If every actual checkpoint through n remains at least N, the uncensored product identity gives

    s-kappa*n <= log_2(y0/N)+n*log_2(1+1/(3N)).

For this residual source, write

    eps_r=log_2(1+c_r/3^(L+2))-log_2(1-2^(-L))>0.

Then

    log_2(y0/N)
      =(kappa-1)L-b0+2kappa-6+eps_r.

At n=floor(17L/8), survival therefore gives

    s <= (25kappa/8-1)L-b0+2kappa-6+eps_r
           +n*log_2(1+1/(3N)).

The gap to the proposed total4L-b0 has leading coefficient

    5-25kappa/8>0,

which is exactly the already established balance margin, using3^25<2^40.

At the extremal lower p allowed by cutoff survival, the adjusted drift is

    u-kappa*m=s-kappa*n-(h-1-kappa*p).

The two elementary cutoff bounds guarantee only

    u-kappa*m > s-kappa*n-(kappa-1)L+b0-kappa+1.

For s=4L-b0 this becomes

    u-kappa*m > (5-25kappa/8)L-kappa+1.

This apparent gain is already beyond the no-descent coefficient threshold. More explicitly, the sufficient lower bound just obtained is positive only after

    s>kappa*n+(kappa-1)L-b0+kappa-1,

whereas full survival requires

    s<=kappa*n+(kappa-1)L-b0+2kappa-6+eps_r
          +n*log_2(1+1/(3N)).

These ranges are disjoint: their separating constant is

    5-kappa-eps_r-n*log_2(1+1/(3N))>0.

For L>=7, eps_r<1/4 and the last correction is <1/4, so positivity follows already from kappa<2. The eps_r bound follows from (1+c_r/3^(L+2))/(1-2^(-L))<=129/127 and (129/127)^4<2. The last bound follows from log2(1+x)<2x and17L<3(2^L-1); the latter holds at L=7 and its right-minus-left difference increases at every subsequent integer L.

If the actual p is larger than its extremal lower bound, the adjusted mean can be supercritical within a surviving path. Theorem 2 explains that case: the excess valuation pays the remaining height debt log2(zeta/N). It is not a new descent range.

## 5. An actual residual-family boundary example

Take r=2. Then

    L=19, N=524287, H=y0=163443019, b0=0.

The first three actual Syracuse valuations and checkpoints are

    a1=1:  3*163443019+1 = 2*245164529,
    a2=2:  3*245164529+1 = 4*183873397,
    a3=5:  3*183873397+1 = 32*17238131.

All displayed endpoints are odd, so these valuations are exact. Every intermediate shortcut state in each block is at least its endpoint, and all three endpoints exceed N. Yet the final endpoint is strictly below y0, with total s=8, mean8/3, multiplier27/256, and ordered offset23/256:

    17238131=(27/256)*163443019+23/256.

In fact27*y0>256*N, so no positive formal offset at this same multiplier could give endpoint descent below N. This is an actual residual trajectory, not a positive-real surrogate. It shows directly why relative-source ensemble descent, even at a strongly supercritical mean, does not discharge the accumulated growth from N.

## 6. Precise remaining interface

For the residual source, the needed estimate must exclude the exact height-selected word in an unfavorable total or prove a source-specific ordered-offset certificate that pays the original target debt. General ordinary-size discrepancy cannot resolve the height event below its inherent single-word granularity. A supercritical adjusted mean alone can leave a deterministically positive height debt, as the r=2 example illustrates.

A usable next bad-event theorem should therefore concern the joint restriction

    E_h(y0),  R<2^h,  actual path guards,  original target N,

and either the deficient-total range or the exact offset gap N-Lambda*zeta. The height-selection theorem, no-descent product bound, and localized integer-restart criterion provide exact tests for proposed improvements. They do not establish that this joint set is empty for every residual index.
