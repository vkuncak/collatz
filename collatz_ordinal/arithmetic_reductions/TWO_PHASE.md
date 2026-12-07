# Exact two-phase inversion and the first Mersenne checkpoint

This component studies a specified inverse language: exactly two complete
maximal odd/even phases, at a supplied odd endpoint `Y > 1`, with a source
strictly below an original bound `N > 1`. The intermediate odd checkpoint
is permitted to exceed `N`. The caller separately establishes that `Y` is
an actual forward checkpoint of `N` when interpreting a result as a
reduction certificate. No universal coverage assertion is made.

All decisions below use exact integer arithmetic. No floating-point
logarithm, numerical discrete logarithm, or conjectural distribution of
valuation classes enters the algorithm.

## 1. Full-phase inversion with an independent source bound

Write

\[
 I_{a,b}(Y)=2^a\frac{2^bY+1}{3^a}-1,
 \qquad a,b\ge1.
\]

For odd `Y > 1`, this is a positive integer precisely when
`3^a` divides `2^b Y+1`. The quotient is odd. Consequently
`v_2(I_{a,b}(Y)+1)=a`, and the first even state has valuation exactly `b`.
Thus the inverse realizes the complete maximal phase `1^a 0^b`, including
both maximality guards.

Let `B > 1` be a strict source bound, independent of `Y`. If
`0 < I_{a,b}(Y) < B`, then

\[
 A=\lfloor\log_2 B\rfloor,\qquad a\le A,
 \qquad
 2^bY\le\left\lfloor\frac{B3^A}{2^A}\right\rfloor-1.
\]

Indeed, `2^a <= source+1 <= B`, and

\[
 2^a(2^bY+1)\le B3^a.
\]

The ratio `(3/2)^a` increases with `a`, so the displayed even-exponent
cutoff follows. The implementation obtains `A` and the cutoff through
integer bit lengths and division, with no logarithmic approximation.

For a fixed `b`, every integral odd depth satisfies

\[
 1\le a\le v_3(2^bY+1).
\]

The inverse source decreases strictly as `a` increases. Therefore the
least source for that `b` uses

\[
 a=\min\{A,v_3(2^bY+1)\}.
\]

If that source is not below `B`, no smaller odd depth for the same `b`
can work. If every depth is needed, the next larger source is obtained
exactly by replacing `source+1` with `3(source+1)/2` and decreasing `a`
by one. Enumeration stops as soon as the source reaches `B`.

## 2. Complete two-phase cutoffs

Suppose

\[
 m\xrightarrow{1^a0^b} Z\xrightarrow{1^c0^d}Y,
 \qquad 0<m<N,\qquad a,b,c,d\ge1.
\]

Put `A=floor(log_2 N)`. The first full-phase endpoint satisfies

\[
 Z=\frac{3^a(m+1)/2^a-1}{2^b}
 \le
 M(N):=\left\lfloor
       \frac{N3^A-2^A}{2^{A+1}}
       \right\rfloor.
\]

This bound uses `m+1 <= N`, `a <= A`, and `b >= 1`. It imposes no
requirement that `Z < N`.

The complete minimum-source algorithm is therefore:

1. Apply the bounded full-phase inversion above to endpoint `Y` with
   strict source bound `M(N)+1`. Retain **every** admissible depth `c`
   and corresponding intermediate `Z`, for every admissible `d`.
2. At each such `Z`, apply bounded full-phase inversion with source bound
   `N`. For each `b`, its greatest admissible depth `a` gives the least
   possible source; retain it when it is below `N`.
3. Return the least source over these candidates. Once a source has been
   found, it is safe to tighten the inner strict bound to that incumbent
   while searching for a smaller one.

Every possible two-phase source passes the intermediate bound and hence
occurs in the first enumeration. The least source for its fixed outer
phase and first even run occurs in the second enumeration. Conversely,
the exact inverse identities and full-phase guards validate every returned
candidate. Thus an empty completed search is a proof of nonexistence in
this two-phase language at the specified endpoint, and a completed
nonempty search proves the minimum source.

The API also offers `first=True`, which stops at its first verified
witness. Such a nonempty result does not claim minimum-source completeness.
An empty result still exhausts the same finite language.

### A quadratic bound in the input bit length

Let `C,D` be the outer odd/even cutoffs supplied by the bounded inversion
lemma. Both are `O(log N)`. If `3` divides `Y`, no outer inverse exists.
Otherwise, for each `c`, the condition

\[
 2^dY\equiv-1\pmod{3^c}
\]

places `d` in a single residue class modulo `2*3^(c-1)`. This follows
because `2` generates the units modulo `3^c`: its order is exactly
`2*3^(c-1)`, by the lifting-the-exponent identity for powers of `4`.
Consequently the number of possible outer pairs obeys

\[
 \#\{(c,d)\}
 \le\sum_{c=1}^{C}
       \left(\frac{D}{2\cdot3^{c-1}}+1\right)
 <\frac{3D}{4}+C.
\]

Thus only `O(log N)` intermediate candidates occur. Each calls an inner
search with at most `O(log N)` even exponents. The complete search uses
`O((log N)^2)` integer candidate tests. This is a count of integer tests,
not a unit-cost bit-complexity claim; the integers and valuations grow
with the input size. Endpoints too large to satisfy the first outer
even-exponent cutoff are rejected immediately.

## 3. Exact ternary pruning

Before scanning an even exponent, derive the least necessary odd depth
`a_min` from the easiest even exponent `b=1`:

\[
 2^{a_{\min}}(2Y+1)\le B3^{a_{\min}}.
\]

Every possible source below `B` must have depth at least `a_min`, so its
even exponent belongs to the unique class

\[
 2^bY\equiv-1\pmod{3^{a_{\min}}}.
\]

The implementation constructs this class by successive ternary lifts.
At depth `j`, there is one exponent class modulo `2*3^(j-1)`; its three
possible lifts are tested modulo `3^(j+1)`, and exactly one remains.
As soon as the bounded exponent interval contains at most one candidate,
its exact valuation is computed directly. This avoids constructing an
unnecessarily large discrete logarithm. If no exponent remains, the
entire bounded inverse search is excluded.

Here the useful arithmetic is an exact congruence argument. A lower
bound for a linear form in real logarithms is not needed to make this
fixed-phase search complete. Such a bound would become relevant to a
uniform parameterized construction whose remaining obstacle is a small
nonzero real power gap; it would still require the integer guards and
ordered affine offset.

## 4. A symbolic barrier at the first Mersenne phase endpoint

**Theorem (classification of its smaller one-phase sources).** For odd
`L >= 3`, put

\[
 N=2^L-1,\qquad Y=\frac{3^L-1}{2}.
\]

The smaller positive sources of complete phases ending at `Y` are
exactly

\[
 Z_c=2^c3^{L-c}-1,
 \qquad c=2,\ldots,L,
\]

and their words are `1^c 0`. In particular every such source is at least
`N`.

**Proof.** If `Z=I_{c,d}(Y)<Y`, the exact one-phase comparison implies
`3^c>2^(c+d)`. To see necessity directly, rearrange the phase equation:

\[
 2^{c+d}(Y-Z)
 =(3^c-2^{c+d})Z+(3^c-2^c).
\]

If `3^c<2^(c+d)`, the right side is less than `2^(c+d)`, so the integer
`Y-Z` is less than one and cannot be positive. Equality of the two
powers is impossible. The same display proves sufficiency when the
inequality is reversed. It follows that `d<c` and, since
`2^c<=Z+1<=Y`, that `c<=floor(log_2 Y)<L log_2 3`.

For `d=1`, the inversion numerator is `2Y+1=3^L`. Thus `c<=L`, and
`3^c>2^(c+1)` holds exactly when `c>=2`. These are the displayed sources.

For `d>=2`, write

\[
 2^dY+1=2^{d-1}3^L-(2^{d-1}-1).
\]

If `d` is even this is not divisible by three. If `d` is odd, then
`d>=3` and

\[
 t=v_3(2^{d-1}-1)=1+v_3(d-1).
\]

The previously proved bound on `d` implies
`d-1<L log_2 3<2*3^(L-1)`. Since `d-1` is even, the contrary inequality
`t>=L` would make `d-1` a positive multiple of `2*3^(L-1)`. Thus
`t<L`. The two terms in the displayed numerator therefore have unequal
ternary valuations, and its valuation is exactly `t`. Hence

\[
 3^c\le3^t\le3(d-1)<2^{d+1}\le2^{c+d},
\]

contradicting the necessary contraction. This excludes every `d>=2`
and proves the classification. The elementary bound
`L log_2 3<2*3^(L-1)` can equivalently be verified by
`3^L<2^(2*3^(L-1))`, starting at `L=1` and inducting. \(\square\)

**Corollary (two phases at this checkpoint give only old initial
checkpoints).** A source `m<N` reaches `Y` through two full phases if
and only if it reaches one of the initial odd checkpoints

\[
 Y_p=3^p2^{L-p}-1,
 \qquad 0\le p\le L-2,
\]

through one full phase.

For the forward direction, the first full-phase endpoint of `m` obeys
`Z<3^(L-1)<Y`, because its odd length is at most `L-1`. The theorem
therefore identifies it as `Z_c=Y_(L-c)`. For the reverse direction,
the remaining `L-p` odd steps followed by one even step form a complete
phase from `Y_p` to `Y`. All words and endpoint comparisons are exact.

For the report's residual exponents `L_r=2*3^r+1`, the previous
forward-window theorem already restricts a smaller one-phase merger to
`p=1,...,r`; the case `p=0` is excluded by the proved direct one-phase
obstruction. Consequently a two-full-phase inverse search at the first
completed Mersenne phase cannot escape that earlier window. The checked
empty windows for `r=1,...,8` imply the corresponding first-endpoint
two-phase exclusions, but do not prove the windows empty for every `r`.

This identifies a concrete next place to search: a genuinely later
checkpoint, or a broader inverse language than two full phases at this
first endpoint.

## 5. Implementation and finite controls

`two_phase.py` exposes `search_two_phase(N,Y,first=False)` and
`verify_witness(N,Y,witness)`. The witness stores the source,
intermediate, and the two exact odd/even run lengths. The result records
the proved cutoffs, candidate counts, whether the search was completed,
and whether the minimum-source assertion applies.

Two controls prevent unsound simplifications:

- With `N=32,Y=91`, the least source is `31`, with phases
  `31 -> 121 -> 91` and lengths `(5,1),(1,1)`. The intermediate exceeds
  the original target. Imposing `Z<N` would lose this witness.
- With `N=110,Y=31`, the least source is `109`, with phases
  `109 -> 41 -> 31` and lengths `(1,2),(1,1)`. Keeping only the largest
  final odd depth would retain `I_(2,1)(31)=27` and discard
  `I_(1,1)(31)=41`. The retained `27` has no odd predecessor, so that
  shortcut would falsely report a gap.

The self-check independently enumerates actual shortcut steps from
every smaller odd source, then compares all 16,383 decisions for
original bounds `2<=N<=128` and 129 endpoint choices. It also checks
the displayed first-Mersenne-checkpoint classification for every odd
`3<=L<=39`. Run it with

```sh
python3 collatz_ordinal/arithmetic_reductions/two_phase.py --self-check
```

Complete targeted searches were additionally run at the eight residual
inputs `N_r`, `1<=r<=8`, both directly at `Y=N_r` and at their first
completed phase `Y=(3^L_r-1)/2`. All sixteen searches returned gaps in
the specified two-phase language. These are complete finite decisions
for the supplied inputs, not an exclusion for every parameter, every
later checkpoint, or arbitrary inverse phase counts. The first-endpoint
decisions also follow from the symbolic corollary and the previously
recorded empty initial windows. The direct two-phase decisions are
additional finite exclusions.
