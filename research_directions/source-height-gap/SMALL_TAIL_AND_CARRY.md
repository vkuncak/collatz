# Exact lower tails, real support, and the integer carry interface

Status: self-contained continuation of the established real-offset results.
These are finite-composition identities and properties of the real limiting
law. The last section states exactly how they meet the prescribed source.
No pointwise residual descent theorem is claimed.

Write `kappa=log_2(3)`. On positive compositions `C_(n,s)`, let

    F_n = B_n/2^s,
    B_n = sum_(j=1)^n 3^(n-j) 2^(S_(j-1)).

Reversal preserves the uniform composition law and identifies the law of
`F_n` with

    G_n = sum_(j=1)^n 3^(j-1) 2^(-S_j).

For independent positive geometric letters of mean `mu>kappa`, write

    F_mu = sum_(j>=1) 3^(j-1) 2^(-(A_1+...+A_j)),
    H_mu(x)=P(F_mu<=x), p=1/mu, q=1-p.

The prior component proves finiteness, uniform positive fractional moments
on compact supercritical mean intervals, non-atomicity, and uniform
finite-prefix approximation. Only finiteness and the uniform fractional
moments are needed for most arguments below.

## 1. An exact dyadic lower-tail law

The geometric recursion can also be written as a two-map recursion:

    F_mu =_d f_0(F_mu') with probability q,
             f_1(F_mu') with probability p,
    f_0(x)=x/2, f_1(x)=(3x+1)/2.

This follows by separating the cases `A_1=1` and `A_1>1`, using the
memoryless geometric law in the latter case. Hence, with `H_mu(t)=0`
for `t<=0`,

    H_mu(x/2) = q H_mu(x) + p H_mu((x-1)/3).                 (1)

In particular, for every `0<x<=1`,

    H_mu(x/2)=q H_mu(x).                                    (2)

Put `beta_mu=-log_2(q)>0`. For `x=2^(-j)t`, `j>=0` and
`1/2<t<=1`, equation (2) gives the exact formula

    H_mu(x)=q^j H_mu(t)=x^(beta_mu) H_mu(t)/t^(beta_mu).       (3)

Thus the small-value law is a power times a bounded positive factor
periodic in the dyadic logarithmic coordinate. It is not a claim of a
density or of a constant asymptotic coefficient.

### Uniform positivity and two-sided bounds

Fix a compact `K` inside `(kappa,infinity)`. The existing fractional-moment
bound supplies `theta>0` and `C` such that `E F_mu^theta<=C` on `K`.
Choose `M` with `C M^(-theta)<=1/2`, and an integer `d` with
`2^(-d)(1+3M)<=1/2`. The events `F_mu'<=M` and `A_1>=d` imply
`F_mu<=1/2`, so

    inf_(mu in K) H_mu(1/2) >= (1/2) [inf_(mu in K)q]^(d-1)>0.

Equation (3) therefore gives uniform constants `0<c_K<C_K<infinity`
such that

    c_K x^(beta_mu) <= H_mu(x) <= C_K x^(beta_mu),  0<x<=1.   (4)

In particular `beta_mu<1` precisely when `mu>2`. This endpoint behavior
can be used in positive-kernel Fourier tests without assuming absolute
continuity of the limiting law.

## 2. Exact finite-composition lower-tail identity

**Proposition.** Let `n>=2`, `q_0>=0` be an integer, `s-q_0>=n`, and
`0<x<=1`. Then

    #{a in C_(n,s): F_n(a)<=2^(-q_0)x}
      = #{b in C_(n,s-q_0): F_n(b)<=x}.                       (5)

Consequently

    P_(n,s)(F_n<=2^(-q_0)x)
      = R_(n,s)(q_0) P_(n,s-q_0)(F_n<=x),                    (6)

where

    R_(n,s)(q_0)
      = binom(s-q_0-1,n-1)/binom(s-1,n-1)
      = product_(i=0)^(q_0-1) (s-n-i)/(s-1-i).               (7)

**Proof.** Use reversal and

    G_n=2^(-a_1)(1+3 G_(n-1)(a_2,...,a_n)).

The second term in parentheses is positive because `n>=2`. The threshold
`G_n<=2^(-q_0)x<=2^(-q_0)` therefore forces `a_1>=q_0+1`.
Subtract `q_0` from this first part. The resulting positive composition
has total `s-q_0` and its entire offset is multiplied by `2^(q_0)`.
Adding `q_0` back is the inverse map. This proves (5); division by the
composition counts proves (6). For `n=1` the law is the single value
`2^(-s)` and should be treated separately.

### Uniform positive probability at a fixed threshold

For every compact `K` inside `(kappa,infinity)` and every `x_0>0`, there
exist `c>0,N<infinity` such that

    P_(n,s)(F_n<=x_0)>=c   if n>=N and s/n in K.              (8)

Here is a direct proof from the established fractional-moment lemma.
Take a slightly larger compact supercritical interval `K'` and its
moment constants `theta,C`. Choose a fixed integer `d` so that
`C (2^d x_0)^(-theta)<=1/2`. For all sufficiently large `n`, requiring
the first `d` reversed binary positions to be zero leaves the exact
uniform law on `C_(n,s-d)`, whose mean lies in `K'`; the offset is
`2^(-d)` times that remaining offset. Markov's inequality then gives
conditional probability at least `1/2` of the desired threshold.
The probability of the zero prefix is `R_(n,s)(d)`, bounded below
uniformly for fixed `d`. This proves (8). The large-`n` qualification
is necessary for an arbitrary small fixed threshold: some short
composition ensembles have no offset below it.

### Polynomial scales: the exact exponent is available

Put `mu=s/n` and `q_mu=1-1/mu`. For
`q_0<=(s-n)/2`, each factor of (7) is at least

    q_mu (1-i/(s-n)).

Using `log(1-t)>=-2t` for `0<=t<=1/2` gives

    R_(n,s)(q_0)
      >=q_mu^(q_0) exp[-q_0(q_0-1)/(s-n)].                   (9)

For `q_0<=s/2`, the analogous upper bound is

    R_(n,s)(q_0)
      <=q_mu^(q_0) exp[q_0(q_0+1)/s].                       (10)

Indeed the numerator is at most `s-n` and the denominator is
`s(1-(i+1)/s)`; apply `-log(1-t)<=2t`.

Fix `D>0` and `K=[mu_-,mu_+]` inside `(kappa,infinity)`. For all
sufficiently large `n`, uniformly over `s/n in K` and
`n^(-D)<=epsilon<=1`, equations (6), (8), (9), and (10) yield

    c_(K,D) epsilon^(beta_mu)
       <= P_(n,s)(F_n<=epsilon)
       <= C_(K,D) epsilon^(beta_mu),                        (11)

where `beta_mu=-log_2(1-1/mu)`.

To see the exact exponent, write `epsilon=2^(-q_0)x` with
`q_0=floor(log_2(1/epsilon))` and `1/2<x<=1`. Then
`q_0=O_D(log n)`, the means `(s-q_0)/n` stay in a fixed compact
supercritical interval, and the correction factors in (9)–(10)
are bounded and tend uniformly to one. Also
`q_mu^(q_0)=epsilon^(beta_mu) x^(-beta_mu)`, whose final factor
is uniformly bounded above and below. This proves (11).

For `K` inside `(2,infinity)`, let

    beta_K=-log_2(1-1/mu_-)<1.

The lower bound in particular implies

    P_(n,s)(F_n<=epsilon)>=c_(K,D) epsilon^(beta_K)            (12)

on these polynomial scales. No enlargement of `beta_K` is needed.
This is the input supplied to the companion positive-Fejer-kernel
obstruction near the division budget.

### Exponential scales

If `s_n/n->mu`, `q_n/n->alpha>=0`, and `mu-alpha>kappa`, then for
any `x_n in [1/2,1]`,

    (1/n)log P_(n,s_n)(F_n<=2^(-q_n)x_n)
      -> H(mu-alpha)-H(mu),                                 (13)

where `H(v)=v log v-(v-1)log(v-1)`.
This follows from the exact binomial ratio (7), Stirling's formula,
and (8). Conversely, if `mu-alpha<kappa`, then eventually there are
no such words: every positive composition satisfies

    F_n >= (3^n-2^n)/2^s,                                   (14)

by placing the excess divisions in the last part to minimize the
forward numerator. Apply (14) to `C_(n,s_n-q_n)`. The critical
case `mu-alpha=kappa` is not classified here.

## 3. Quantitative full real support

### Literature attribution

The greedy real-support construction at fair branch probabilities already
appears in lyapunov_weaver, *Geometry, integer fibres, and dyadic
equidistribution of the joint Collatz affine law*, rStation paper 19,
version 2, 22 October 2026, Section 9.1, equations (B10)–(B11):
<https://rstation.ai/problems/collatz/papers/19>.
I inspected that passage directly. The short gap-count argument below
uses its stronger one-count bound. The extension here tracks general
geometric mean and the finite fixed-total law. No priority claim is made.
The paper's separate results using imported fusion and orbit-sparsity
estimates are not assumptions of this note.

The two maps in section 1 give a direct coding of every point in
`[0,1]`. Starting from `x_0=x`, use the inverse rule

    if x_i<1/2: choose digit 0 and x_(i+1)=2x_i;
    if x_i>=1/2: choose digit 1 and x_(i+1)=(2x_i-1)/3.

All states remain in `[0,1]`. A gap of two between ones leaves the
state at most `1/9`, requiring at least three zeros before the next
one. Pairing such gaps with the following gaps gives at most
`ell/3+1` ones in a prefix of length `ell`. If its affine composition
is `D_w+C_w t`, then

    x=D_w+C_w x_ell,
    C_w=3^(number of ones)/2^ell
        <=3 rho^ell,  rho=3^(1/3)/2<1.                      (15)

On the event that this random binary prefix occurs and the independent
remaining perpetuity is at most one, the resulting real offset lies
within `3rho^ell` of `x`. With `p=1/mu` and `q=1-p`, put

    d_mu=min(q,p^(1/3) q^(2/3)),
    c_mu=min(1,p/q),
    gamma_mu=log(1/d_mu)/log(2/3^(1/3)).

If `p>=q`, a prefix with `j` ones has probability
`q^ell(p/q)^j>=q^ell`. If `p<q`, the one-count bound gives
`p^j q^(ell-j)>=(p/q)(p^(1/3)q^(2/3))^ell`. Thus its probability
is at least `c_mu d_mu^ell`. Together with (4), this proves a uniform
constant `c_K>0` with

    P(|F_mu-x|<=epsilon)>=c_K epsilon^(gamma_mu)
       (mu in K, x in [0,1], 0<epsilon<=1).                 (16)

The fair case has `gamma_2=log(2)/(log(2)-log(3)/3)`, approximately
`2.12008`, as in the cited construction. For `x in [0,2]`, the first
inverse step places the state in `[0,1]`; allowing that one extra step
changes only the constant. Thus (16) holds uniformly on `[0,2]` as
well. A mean-independent exponent on `K` is obtained by taking
`gamma_K=max_(mu in K) gamma_mu`.

The support is all of `[0,infinity)`. Indeed it contains `[0,1]`
by (16), is invariant under `f_1`, and the intervals

    f_1^j([0,1])=[(3/2)^j-1, 2(3/2)^j-1]

overlap successively and cover `[0,infinity)`. Every bounded
positive real interval consequently has positive measure. This is
compatible with non-atomicity and makes no claim of absolute
continuity or an upper small-ball exponent.

## 4. A finite support bound down to exponential scales

The same coding gives a finite-composition statement without passing
through the limiting law.

**Proposition.** Fix `K=[mu_-,mu_+]` inside `(kappa,infinity)`.
There exist constants `delta,c_0,c_1,gamma>0` and `N` such that,
for `n>=N`, `s/n in K`, every `x in [0,2]`, and

    9 rho^(floor(delta*n)) <= epsilon <= 1,

one has

    P_(n,s)(|F_n-x|<=epsilon)>=c_0 epsilon^gamma.             (17)

**Proof.** Encode a reversed composition by a binary word of length
`s`, with ones at `S_1,...,S_n=s`. Its first `s-1` positions have
exactly `n-1` ones. For any prefix `w` of length `ell<s` having
`j` ones, its exact probability is

    binom(s-ell-1,n-j-1)/binom(s-1,n-1)
      = (n-1)_(falling j) (s-n)_(falling ell-j)
         /(s-1)_(falling ell).                              (18)

Conditional on that prefix, the remaining binary word is exactly
the composition law `C_(n-j,s-ell)` and

    G_n=D_w+C_w G_(n-j).

Choose a fixed

    0<delta<(1/2) min(1,mu_- -1,mu_- -kappa).

For `ell<=delta*n`, every prefix is feasible, every factor in (18)
is bounded below after normalization, and

    P(w)>=a_K^ell,
    (s-ell)/(n-j) in [mu_- -delta,mu_+/(1-delta)]
      inside (kappa,infinity).

One may take `a_K=min(1,mu_- -1)/(2mu_+)`. Equation (8), applied
to this remaining law at threshold one, gives conditional probability
at least a fixed `c>0` that its real offset is at most one, uniformly
for large `n`.

For `x in [0,2]`, use the inverse coding from section 3. After the
first step the state is in `[0,1]`; hence its length-`ell` prefix
has at most `ell/3+2` ones and slope at most `9 rho^ell`. On the
prefix event and the remaining offset event, `|G_n-x|<=9rho^ell`.
Choose

    ell=ceil(log(9/epsilon)/log(1/rho)).

The displayed lower bound on epsilon ensures `ell<=floor(delta*n)`.
Then `c a_K^ell>=c_0 epsilon^gamma` with
`gamma=log(1/a_K)/log(1/rho)`. Reversal transfers the result to
`F_n`. All constants are uniform on the stated compact mean interval.

This result is a lower bound on the number of approximate completions.
It is not a local limit theorem at the dyadic atom spacing `2^(-s)`.

On the polynomial range `n^(-D)<=epsilon<=1`, the sharper exponent
from (16) is available uniformly:

    P_(n,s)(|F_n-x|<=epsilon)
       >=c_(K,D) epsilon^(gamma_(s/n)),   x in [0,2].         (18a)

Indeed direct lower bounds for the numerator falling factorials in
(18), with the denominator bounded above by `s^ell`, give

    P(w)>=p^j q^(ell-j) exp(-C_K ell^2/n),
    p=n/s, q=1-n/s.                                        (18b)

For `ell=O_D(log n)` the last factor is bounded below. The bound
`j<=ell/3+2` gives `p^j q^(ell-j)>=min(1,(p/q)^2)d_mu^ell`,
and the preceding proof applies with the same `gamma_mu`.

## 5. Exact terminal carries and the residual source

Fix a positive odd integer `z`, and set `lambda=3^n/2^s`. Let `Y_*`
be the least positive odd integer strictly larger than `lambda*z`, and put

    delta_z=Y_*-lambda*z,  0<delta_z<2.

The strict bounds hold because `lambda*z` has odd numerator and
denominator `2^s`, with `s>=1`. The complete source filter is exactly

    a is the actual first n valuations of z
       iff F_n(a)=delta_z+2J for an integer J>=0.             (19)

Indeed the right side says that `lambda*z+F_n` is odd integral;
multiplication by `2^s` gives the established congruence
`B_n=2^s-3^n z mod 2^(s+1)`, whose sufficiency includes every
intermediate exact valuation. The endpoint is then `Y_*+2J`.

For the residual input,

    z=(3^(L+2)+c_r)/2^(b+6),
    lambda*z=(3^(L+n+2)+c_r 3^n)/2^(s+b+6).                  (20)

Thus the special leading power of three determines the carry phase
`delta_z` exactly. It does not put that phase outside the real support:
the limiting law has full support, and (17) gives approximate finite
completions near every such phase, uniformly on polynomial scales and
on the stated exponentially small scales. If `lambda*z>=N`, these
formal endpoints also fail endpoint descent below `N`, since `F_n>0`.
No claim is made that these approximate completions obey the exact
integrality equality (19) or all intermediate original-target guards.

### What the full no-descent guards do give

If the word is actual and every starting odd checkpoint of its `n`
steps is at least `N`, then the exact multiplicative identity gives

    lambda*z+F_n
      =lambda*z product_(j=0)^(n-1) (1+1/(3y_j)),

and therefore

    0<F_n<=lambda*z[(1+1/(3N))^n-1].                         (21)

Combining (19) and (21) restricts the integer carry to

    0<=J<=floor((lambda*z[(1+1/(3N))^n-1]-delta_z)/2).         (22)

Endpoint avoidance also imposes

    J>=max(0,ceil((N-Y_*)/2)).                               (23)

Near the crossing scale `lambda*z=O(N)` and `n=O(L)`, the number
of carries allowed by (22) is `O(L)`. This recovers a polynomial
integer-endpoint window from the full path guards, rather than
assuming a real interval is an integer residue set. Farther below the
required division total, `lambda*z/N` can be exponentially large
and the carry window correspondingly widens.

These identities identify the remaining arithmetic requirement: the
ordered dyadic offset must be shown to avoid the exact carry lattice
and its actual-path restrictions. Non-atomicity of a limiting real
law does not prove this: every point of (19) has limiting measure
zero, while a finite source fiber can still select its one actual
word. Conversely the quantitative full-support bounds show why
replacing exact terminal integrality by a coarse real neighborhood
does not exploit the residual source sufficiently.
