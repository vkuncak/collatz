# Quantitative targets for inverse certificates

## 1. The exact acceptance test

Let an actual word `P` take `N>1` to a checkpoint `Y`. Write

\[
F_P(N)=\frac{3^pN+\beta_P}{2^k},\qquad
\operatorname{Inv}_Q(Y)=\frac{2^\ell Y-\beta_Q}{3^q}.
\]

Here lengths, odd counts, and **ordered** offsets belong to the specified
words. Define

\[
A=2^\ell3^p,\quad D=2^k3^q,\quad
B=2^\ell\beta_P-2^k\beta_Q,
\qquad m=(AN+B)/D.
\]

Accept precisely when

\[
\boxed{D\mid AN+B,\qquad 0<AN+B<DN,}
\]

and all extra guards of the selected language hold. Positive integer
inversion enforces the specified parity word; maximal phases also need
their endpoints and boundaries checked. The integer reduction margin is
`(D-A)N-B=D(N-m)`, so strict reduction means margin at least `D`.
An estimate for `A/D` alone does not control the offset or divisibility.

## 2. Restrictions the design must respect

At anchors `A_(r,k)=3^k 2^(L_r)-1`, with fixed `k>=1`:

- A fixed source-word/anchor pair has at most one residual hit. A smaller
  source requires at least `k+r+2` odd steps.
- For fixed words `P,U,R`, `U` nonempty, the family `PU^jR`, `j>=0`,
  has only finitely many residual hits, even though `j` varies.
- At `k=1`, the same conclusion holds for a fixed bounded expression
  `P_0 U_1^(j_1) P_1 ... U_h^(j_h) P_h` when every `U_i` contains
  an odd bit. This theorem does not include arbitrary pure-even pumps.
- For fixed `k` and a fixed number of runs, fixed integer-polynomial
  run lengths in `3^r`, eventually nonnegative, also have only finitely
  many hits. The general theorem supplies no numerical cutoff for
  every polynomial description.

At the second completed checkpoint

\[
W_r=(3^{L_r+1}-1)/2^D,\qquad
D=5\ (r\text{ odd}),\quad D=4\ (r\text{ even}),
\]

every smaller **two-complete-phase** source
`1^a 0^b 1^c 0^d` has

\[
d=D,\quad c=L_r+1-K,\quad a=K+h,\quad1\le K\le r,
\]
\[
b\text{ even},\quad v_3(b)=K-1,\quad
b\le L_r-2,\quad a\le L_r-1.
\]

For positive integral inverses in this branch, the source comparison is
exactly `3^h>2^(h+b+1)`. Necessarily

\[
h>1+\frac{\log3}{\log(3/2)}r,\qquad
\log b>\sqrt{1+r/10^{15}}-1,
\qquad 3^{7K-6r}<10^{21}(r+1)^3.
\]

The entire `K=2` and `K=r` branches are excluded. Every fixed boundary
band `K=r-j` is eventually excluded effectively. The bound on `b`
excludes every fixed polynomial upper bound `b<=Ar^d` eventually,
uniformly in `K`; it does not exclude exponential-size runs.
The older fixed-template theorem also excludes either orientation
`1^(L_r+u)0^b1^a0^d` or `1^a0^b1^(L_r+u)0^d` for sufficiently
large `r` of fixed parity when `a,b,d>0` and `u` are fixed integers.
None of these statements covers arbitrary phase counts and checkpoints.

## 3. Terminal constraints before choosing a family

Write `L=L_r` and `A=3*2^L-1`. The initial proposal
`U_r in {10,110,1110}^{r+10}` is empty: `A=-1 mod3`, so its last
phase would require `3 | 2A+1`, whereas `2A+1=-1 mod3`.

A final `100` is integral:

\[
B=\operatorname{Inv}_{100}(A)=(8A-1)/3=8\cdot2^L-3.
\]

Indeed `4A+1=3(2^(L+2)-1)` has ternary valuation exactly one, since
`L+2` is odd. Thus a final `1^a00` requires `a=1`, for every `a>=1`.
The forward path `B -> 4A -> 2A -> A` proves this is a full phase.

However, merely replacing the terminal block does not suffice.
For `r>=4`, put `delta=4^(3^r)-1`, with `v_3(delta)=r+1`.
Then `2B+1=27+32delta` has valuation three. If the preceding phases
all have one even step, their last odd length must be three: using
one or two leaves a source `-1 mod3`, which cannot have another
single-even predecessor. The forced inverse is

\[
Z=7+256\delta/27,\qquad v_3(2Z+1)=1.
\]

The next forced block is `10`, giving
`(4Z-1)/3=9+1024delta/81`, a multiple of three. No odd phase can
end at that value. Therefore the corrected-but-still-single-even
language `V_r100`, `V_r in {10,110,1110}^{r+9}`, is also empty for
every `r>=4`. This is a proved elementary restriction, not search data.

An enlarged **unproved testbed** is consequently

\[
U_r=V_r100,\qquad
V_r\in\{1^a0^b:1\le a\le3,\ 1\le b\le4\}^{r+9},
\qquad r\ge4.
\]

Both block choices and their order may depend on `r`; the number of
runs grows. This avoids confinement to a fixed bounded expression or
fixed-run polynomial description. It asserts no smaller source.

Integrality alone now has no forced dead end. For positive odd `Z` coprime to
three, a one-odd-step predecessor is `(2^(b+1)Z-1)/3`. If `Z=1 mod3`,
choose `b` from `{1,3}`; if `Z=-1 mod3`, choose from `{2,4}`.
Both choices are integral, and at most one is divisible by three:
their division exponents differ by two, while `4!=1 mod9`.
The other positive odd predecessor permits continuation. This proves
arbitrarily long integral prefixes, but using only `a=1` gives
`t>=2s` and fails the smaller-source slope gate below.

Let `t=|U_r|`, `s=s(U_r)`, and retain its exact offset `beta`.
The length satisfies `t<=7r+66<=L_r`: the last inequality holds at
`r=4` and persists because `L_(r+1)-L_r=4*3^r>7`.
The short-cofactor theorem therefore gives the gates

\[
\boxed{3^s\mid2^t(3\cdot2^{L_r}-1)-\beta,
\qquad 3^s>3\cdot2^t.}
\]

If both pass, the inverse is automatically positive and below `N_r`.
Its endpoint is odd, and every displayed phase boundary is actual.
Append `1^(L_r)0^D` to obtain a common future `W_r`; the original
path is `1^(L_r)01 0^(D-2)`. Thus the full smaller-source path has
`r+11` complete phases and length `t+L_r+D`; the original path has
length `L_r+D`. The unresolved work is the growing prefix's congruence
and slope, not the already checked terminal phase.
Evaluate `2^(L_r)` modulo `3^s` directly rather than materializing
`N_r`. A residue search must retain word order; it may prune a branch
only with an exact impossibility argument. The unrestricted candidate
language has `12^(r+9)` block sequences, so no polynomial search cost is
being asserted.

**Infinite-subfamily milestone:** exhibit explicit even `r_0>=4`,
`q>=1`, and a computable choice of `U_(r_0+2qj)` satisfying both gates
for every `j>=0`. Prove the parameter rule, not merely termination of
a search at sampled indices. Any claimed extension to earlier indices
must supply their finite exceptions. If this particular language fails,
prove its obstruction or enlarge its explicit length/phase budget.

## 4. Gates for a Hensel-root/Yu argument

For a proposed exclusion or congruence reduction, retain the following
data through the entire argument:

1. **Exact numerator.** Derive `E_r=F_r(z_r)` from the ordered inverse
   expression, including cleared denominators and their valuations.
   Derive the required valuation from the actual guard and the full
   source inequality; a weaker preliminary depth may lose the result.
2. **Simple root.** Exhibit a root class with `F_r'=unit`. Prove the
   Hensel root `xi_r` exists and the difference quotient is a unit, so
   `v_p(E_r)=v_p(z_r-xi_r)` without losing precision.
3. **Arithmetic cost.** Bound the global field degree and every base's
   logarithmic height and principal complex logarithm. An embedding in
   `Q_3` gives local degrees one, not global degree one. In the existing
   two-phase argument the degree cost grows as `3^(r-K)`.
4. **Applicability.** Express the distance as a product of powers minus
   one, prove it nonzero, and verify Yu's ordered heights, exponent
   bound and auxiliary-height refinement. A logarithm introduced during
   truncation is not automatically an algebraic base.
5. **Conclusion.** Compare explicit required and permitted valuations,
   then settle all finite exceptions. For a constructive use, return to
   the boxed acceptance test: approximation never supplies positivity,
   strict reduction, or the actual guards by itself.

The resulting deliverable is either a proved infinite family with exact
certificates or a quantified obstruction to a precisely specified
language. Neither outcome alone establishes universal residual coverage.
