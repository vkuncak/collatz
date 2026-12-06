# Cycle 10: uniform burst-count separation and input-derived coverage

## 1. Results and scope

This component supplies an independent flat arithmetic implementation
and a uniform theorem for a specified subclass of the generic finite
burst language. In that subclass:

* every nonfinal maximal tail remains above the original target;
* the exact minimum raw burst count is the number `R` of bursts;
* the exact minimum frozen hierarchy tier is the total number `M` of
  expanding phases;
* with `B=bit_length(original input)`,
  `M+R <= 2B-3` and `B >= R+2`;
* consequently the single, independently total cap
  `R(n)=max(3,bit_length(n))` covers the entire named subclass, including
  families requiring arbitrarily many bursts and source tiers.

These claims are attached to the named structural subclass below.
Generic finite burst certificates can have earlier successful tails,
lower source tiers, or different last-phase patterns. Their generic
carrier receives no exact-tier theorem. There is no claim that the
adaptive selector covers every input, or even the union of every
generic fixed-cap language.

The previous files remain unchanged. New files are `arithmetic.py`,
`test_arithmetic.py`, `experiments.py`, and `results.json` in this
directory. Eight test groups pass. Reproduction:

```sh
python -m unittest collatz_ordinal.multi_burst_arithmetic.test_arithmetic -v
python -m collatz_ordinal.multi_burst_arithmetic.experiments
```

The experiment output contains 14 lifts of mixed phase-list classes,
18 uniform-ladder lifts (including `R=20`), three lifts of a new
27-bit cylinder, and 13 reset-index audits. These checks validate
implementations of separately proved universal parameter statements.
They do not turn finite orbit evidence into a coverage theorem.

## 2. The generic language and its finite parsing bound

Use the shortcut map `C(n)=n/2` for even `n`, and `(3n+1)/2` for odd
`n`. Parity words are chronological. Write

\[
P_a=1^a0\quad(a\ge2),\qquad T_q=(10)^q\quad(q\ge1).
\]

A generic burst is a nonempty list of `P_a` phases followed by `T_q`.
There are finitely many bursts. The actual phase is one maximal odd
run followed by exactly one even step: the next block begins odd.
Its map is

\[
P_a(x)=\frac{3^a}{2^{a+1}}(x+1)-\frac12,
\]

which strictly increases every positive compatible input.

A tail has the exact guarded form

\[
u=1+4^q b,\quad b\ge1,
\qquad T_q(u)=x=1+3^q b.
\]

If another burst follows, its first odd run is at least two, so
`x=3 mod 4`. This forces `v_2(b)=1` and

\[
q=\left\lfloor v_2(u-1)/2\right\rfloor.
\]

Thus every nonfinal tail is maximal and ends odd. A final tail may be
extended to its maximal compatible length without losing descent.

Let `ell` be the number of phase bits, `Q` the sum of tail-pair counts,
and `K=ell+2Q`. As proved independently in Cycle 9, positivity of all
affine offsets, the endpoint inequality, and `3^12>2^19` imply

\[
2\ell<15Q,\qquad K<19Q/2.
\]

For a tail, `u<(4/3)^q x` and `(4/3)^(3q)<3^q<x`, so `u^3<x^4`.
If `x_i` is the endpoint of burst `i`, the next nonempty expanding
prefix gives `x_i<u_(i+1)`. Consequently

\[
x_i<x_{i+1}^{4/3},\qquad x_R<n.
\]

Since each `3^(q_i)<x_i`, multiplication gives

\[
3^Q<\prod_{i=1}^{R}x_i
 <n^{\sum_{j=0}^{R-1}(4/3)^j}
 =n^{3((4/3)^R-1)}.
\]

With `n<2^B` and `3^12>2^19`, this yields

\[
19Q<36((4/3)^R-1)B,
\qquad
\boxed{K<18((4/3)^R-1)B.}
\]

The implementation uses the equivalent integer inequality

\[
3^R K<18(4^R-3^R)B.
\]

Its finite budget is the floor of the right-hand rational bound.
Every phase consumes at least three bits, and every tail consumes its
exact number of bits. If a successful guarded word exists with at
most the permitted number of bursts, extending its final tail still
produces such a successful word. The bound applies to that maximal
word, so every charged prefix fits. This proves both totality and
completeness for the specified finite language, without assuming an
unknown Collatz stopping time.

The constants specialize to `6B` for one burst, `14B` for two, and
`(74/3)B` for three. The adaptive cap remains independently finite,
but its generic budget grows exponentially in `B`. No efficient
all-input Collatz algorithm is claimed.

## 3. Exact certificates and the named subclass

For any full word of length `K`, compute its affine data

\[
C^K(n)=\frac{3^s n+b_0}{2^K}.
\]

The flat constructor requires `2^K>3^s` and imposes the exact original
input cutoff

\[
N_0=\max\left(2,
\left\lfloor\frac{b_0}{2^K-3^s}\right\rfloor+1\right).
\]

The compatible dyadic residue and all affine fields are recomputed by
the existing independent integer checker. The whole certificate
asserts descent for every eligible member of that cylinder. No local
source target substitutes for the original input.

The **named subclass** has `R` nonempty phase lists. Every run is at
least two, and the **last run in every list is at least three**. Every
nonfinal tail is `T_1`; the final tail has `q>=4`. The only remaining
descent condition is the full exact cutoff above. The constructor is

```python
phase_delimited_family(phase_lists, final_pairs)
```

where `phase_lists` is a finite tuple of nonempty tuples. Define

\[
M=\sum_{i=1}^{R}\operatorname{length}(\text{phase list }i).
\]

### Every proper burst expands

If its last run is `h>=3`, its last phase and single pair have map

\[
P_hT_1(x)=A_h(x+1)-\frac18,
\qquad A_h=\frac{3^{h+1}}{2^{h+3}}\ge\frac{81}{64}>1.
\]

All earlier phases also increase. Thus each nonfinal burst increases
its own entry, and every proper tail endpoint remains strictly above
the original input. The next phase forces that tail to be the actual
maximal `T_1`. The final tail closes the original target by the full
certificate.

This proves that the raw parser's minimum required burst count is
exactly `R`. An earlier short final tail cannot create a different
successful parse: it ends at a larger value than the actual maximal
tail, which still exceeds the original input. Expansion phases also
cannot provide an earlier target crossing.

## 4. Complete frozen-source exclusion

The source hierarchy is unchanged from `repeated_transfer/closure.py`.
Every `S_r` is already an independently total function and can return
an explicit gap. We compare which inputs its certificates cover.

The named words avoid `00` and contain at least four consecutive
`10` pairs. The unchanged finite suffix-bank audit has 58 words,
36 starting odd. Every odd bank word ends `00`; no bank word contains
`10101010`. Hence neither a named word nor an odd bank word can prefix
the other. This excludes both shorter and longer source cylinders.

There is also a uniform exclusion for the **entire variable pumped
seed family**, improving the earlier case-by-case presentation. Each
pumped word has form

\[
(110)^t\;\texttt{SEED\_TAIL}\;0^e.
\]

The fixed seed ends `00`, begins with five ones, and avoids
`10101010`. The periodic prefix `(110)^t` also avoids that pattern.
A length-eight window crossing the prefix/seed boundary is one of
the windows in three copies of `110` followed by the seed; the finite
audit checks them all. Appended zeros cannot create four alternating
pairs. Thus every pumped word ends `00` and avoids the required
substring. The same two-direction prefix argument excludes every
pumped cylinder. In particular, run-five cases require no unproved
special exception.

For the remaining direct grammar, the ordinary odd-run source needs
at least two even steps, but every actual phase here has one. At a
nonlast phase, the next odd run is at least two, excluding an
interrupted `P_a T_1` pattern and the pullback to `1 mod 4`. A child
starting with run two has prefix `1101`, and one starting with a
longer run has prefix `111`, excluding the `1100` pullback.

At a last phase `h>=3`, the one-pair slope `A_h` exceeds one. An
accepted interrupted or `1 mod 4` pullback certificate would require
extra zeros absent from the actual word. The `1100` pullback fails
because the child starts `10`.

Finally consider S0's one-phase transfer alternative. At a nonlast
phase, the child has no direct known source by these same exclusions.
At a last phase, its `1 mod 4` child has the inherited `10` source;
the bank gives no alternative. But the composite `P_h T_1` increases
the current original target by the displayed formula. Therefore S0
also fails through this alternative. Every input in the named
subclass is an S0 gap.

The finite premises are replayed by `frozen_catalog_audit()`. The
parameter-wide consequence is mathematical prefix incompatibility;
it is not inferred by testing a finite list of starting integers.

## 5. Exact frozen hierarchy tier M

For every named-subclass member, the exact minimum frozen tier is

\[
\boxed{M}.
\]

Prove this by induction on the **total phase count** `M`, simultaneously
proving that the returned certificate is a prefix of the given full
word.

The base `M=1` is one terminal phase `P_h T_q`, `h>=3,q>=4`, whose
minimum tier is one by the already established Cycle-7 theorem. Its
S0 gap also follows from §4, while S1 uses `10` sources until the
retained original target closes.

If the first list has more than one phase, remove its first `P_a`.
That phase expands the input `n` to a child `y>n`. The remaining word
is a named class with `M-1` phases. Its complete endpoint satisfies
`z<n<y`, so its **own exact cutoff** is satisfied. This explicitly
justifies the child dependency rather than assuming a source covers
an arbitrary phase endpoint. By induction its exact source tier is
`M-1`. Parent tiers below `M` encounter a lower-tier gap; parent tier
`M` can obtain the child certificate.

If the first list consists only of its last phase and is nonfinal,
the initial `P_h` first reaches a `1 mod 4` tail entry. At every tier,
inheritance returns the existing `10` source there. It reaches the
next burst at `y=P_hT_1(n)>n`. That remaining class again has `M-1`
phases and satisfies its own cutoff because `z<n<y`. The same failure
and success argument applies.

In both cases, a child can first descend only within the final
alternating tail: all its proper bursts increase, and all its
expanding phases increase. The interpreter clips the source at its
own retained target. If the returned endpoint is still above the
parent's original input, it is a proper checkpoint of the remaining
final `10` tail. Existing `10` sources continue until the parent's
original target is crossed. The full endpoint inequality guarantees
this happens within the displayed word. This proves success, the
prefix property, and failure at every smaller tier together.

Every dependency is justified either by the decreasing integer `M`,
or by the existing tail recursion `(r,b)->(r-1,3b)`. The frozen
interpreter's own independently proved totality remains available;
no conjectural all-input certificate selector is invoked.

## 6. Input-derived bounds cover the whole named subclass

Put `nu=9/8` and `mu=81/64=nu^2`. A nonlast phase has multiplier at
least `nu`. A last phase has multiplier at least `27/16`; with its
nonfinal pair it has multiplier at least `mu`. Thus the multiplier
before the final tail is at least

\[
L_0=\nu^{M-R}\mu^{R-1}(27/16)
   =\nu^{M+R-2}(27/16).
\]

Descent and positive offsets imply `L_0<(4/3)^q`. The final tail guard
and target inequality imply `3^q<n`. Use the exact inequalities

\[
\nu^6>2,\qquad (27/16)^6>16,\qquad
(4/3)^{3q}<3^q.
\]

Raising the slope inequality to the sixth power gives

\[
2^{M+R+2}<(4/3)^{6q}<3^{2q}<n^2<2^{2B}.
\]

All counts are integers. Therefore

\[
\boxed{M+R\le2B-3}.
\]

Since `M>=R`, the same chain also yields `n>2^(R+1)` and

\[
\boxed{B\ge R+2}.
\]

The separate adaptive API uses `R(n)=max(3,B)`. It therefore accepts
every member of the named subclass, including an unbounded range of
burst counts and hierarchy tiers. The bound is proved from accepted
class structure and its exact original-target inequality. It is not
an assumption that all inputs eventually have that structure.

We have not established `R<=B` for every generic descending burst
word. Consequently adaptive coverage of the entire union of generic
fixed-cap languages remains an open obligation. The adaptive public
selector does preserve the fixed-three public domain, because its
cap is at least three and its fallback is unchanged.

## 7. A fully uniform family with an explicit endpoint

For `t>=0`, `R>=1`, and

\[
h\ge\max(3,t+2(R-1)),
\]

define

\[
W_{t,R,h}=P_2^t(P_3T_1)^{R-1}P_hT_{2h}.
\]

This constructor succeeds for **every** permitted parameter tuple;
the sufficient inequality makes a search for contracting parameters
unnecessary. It is a special case of the named subclass. When
`R>1`, the first phase list is `(2,...,2,3)`, the intermediate lists
are `(3)`, and the final list is `(h)`. When `R=1`, the single list is
`(2,...,2,h)`.

Set `m=R-1`, `mu=81/64`, `nu=9/8`, and

\[
\beta_h=\frac12(27/32)^h,\qquad
\gamma=(3/4)^{2h}.
\]

The repeated map `Q=P_3T_1` has fixed center `-73/17`:

\[
Q(x)=\mu(x+73/17)-73/17.
\]

Together with `P_2^t(n)+5=nu^t(n+5)`, this gives the exact full endpoint

\[
\boxed{
z=\beta_h\mu^m\nu^t(n+5)+1
 -\beta_h\frac{12\mu^m+56}{17}
 -\frac32\gamma.
}
\]

The leading coefficient is strictly less than one half because

\[
\nu(27/32)=243/256<1,
\qquad \mu(27/32)^2=59049/65536<1,
\]

and `h>=t+2m`. Every compatible input is at least seven: if the
initial run has length at least three this is immediate; otherwise
the sole smaller possible initial `110` value is three, which reaches
an even value before the next required odd block. Hence

\[
z<(n+7)/2\le n.
\]

The exact counts are

\[
K=3t+6(R-1)+5h+1,
\qquad s=2t+4(R-1)+3h.
\]

By §§3–5 its minimum raw burst count is `R` and minimum frozen tier is
`t+R`. Every proper tail fails the retained original target.

There is also unbounded necessary final-tail work. If `x` is the
input to the last `P_h`, then after only `h` of the final `2h` pairs,

\[
z_h=\tfrac12(9/8)^h(x+1)+1-\tfrac32(3/4)^h.
\]

For `h>=6`, the leading coefficient exceeds one (`9^6>2*8^6`) and
the remaining offset is positive. All preceding phases/bursts have
increased the input, so `z_h>x>=n`. Thus no original-target descent
has occurred through those `h` pairs. The full `2h` tail closes it.

The parser may use a longer **maximal** final tail than this prescribed
certificate. The experiment records distinguish full-word depth and
endpoint from maximal-parser depth and endpoint.

## 8. Strict public gains and separate phase orders

A second named helper is

```python
delayed_terminal_family(delays, preliminary_phases, h, q)
```

It constructs

\[
Q^d\left(\prod_{i=1}^t P_{a_i}\right)P_hT_q,
\qquad h\ge3,\quad q\ge4,
\]

with only the full exact cutoff. Its minimum burst count is `d+1`
and its exact tier is `d+t+1`. Its preliminary phases occur **after**
the repeated `Q` blocks; those of `W` occur before them. These two
constructors represent different parameter families.

The example `Q^2 P_2 P_3 T_4` yields the complete cylinder

\[
n\equiv46{,}435{,}143\pmod{2^{27}}.
\]

Its cutoff is 78, below its least positive residue. It has 27 parity
bits and 17 odd steps; that least member ends at `44,678,467`. Every
member has minimum three bursts and tier four. Consequently the old
two-burst public selector misses the entire class, while the
fixed-three selector accepts it. This is a whole-cylinder conclusion.

The density enumeration finds three minimal-parameter classes at
`R=3,M=4,S=11`, where `S` counts phase odd bits. Their phase lists and
least members are:

| Phase lists | Final pairs | Least member | Endpoint |
|---|---:|---:|---:|
| `(2,3); (3); (3)` | 4 | 10,444,635 | 10,049,509 |
| `(3); (2,3); (3)` | 4 | 57,393,223 | 55,221,994 |
| `(3); (3); (2,3)` | 4 | 46,435,143 | 44,678,467 |

All are distinct 27-bit cylinders with the same exact tier and burst
count. These are least members of their specified cylinders; no
global least-new-input theorem is asserted.

Let `U_R` denote public acceptance with fixed raw cap `R` and the
common Cycle-7/S3 fallback. For every old cap `R>=1`, the word

\[
Q^R P_2^t P_3T_q,
\quad t=\max(0,3-R),\quad q=R+t+2
\]

gives a uniform strictness witness. Its slope contracts because
`mu<4/3`, `nu<4/3`, and `27/16<(4/3)^2`. Its exact-cutoff cylinder is
therefore nonempty. Its minimum burst count is `R+1`, its minimum
frozen tier is `R+t+1>=4`, and its first failed one-pair tail excludes
the older raw terminal grammar. Thus

\[
U_R\subsetneq U_{R+1}\quad(R\ge1).
\]

The adaptive cap accepts every one of these witness cylinders by
the named-subclass bound. Its domain is not contained in any fixed
`U_R`. This does not reverse the unproved inclusion discussed in §6:
it is not asserted to contain every generic `U_R` when `R>3`.

## 9. Exact elementary density lower bounds

The broader symbolic count is implemented independently in
[multi_burst_density/DENSITY.md](../multi_burst_density/DENSITY.md).
I reviewed its ordered-composition count, canonical tail threshold,
infinite-cutoff-exception argument, common denominator, and rigorous
finite/infinite-burst tail bounds; no substantive correction was
needed. Its larger named-subclass densities are stronger gain bounds
than the elementary subunions computed here.

For a transparent exact control, fix `R>=2` and put
`T=max(0,4-R)`. The `W` classes with `t>=T` and
`h>=t+2(R-1)` have tier at least four and minimum burst count `R`.
Thus they are new over `U_(R-1)`. Their parity cylinders are disjoint:
the initial run-two count, the intervening one-pair delimiters, and
the final run determine the parameters. Summing their densities gives

\[
\sum_{t=T}^{\infty}\sum_{h=t+2(R-1)}^{\infty}
2^{-[3t+6(R-1)+5h+1]}
=\boxed{\frac{2^{28-16R-8T}}{7905}}.
\]

At `R=3`, this is `1/(7905*2^28)`. These strict-gain `W` classes start
`110`, while the fixed `Q^2 P_2 P_3 T_4` class starts `1110`, so they
are disjoint. They give the exact-subunion lower bound

\[
\frac1{2^{27}}+\frac1{7905\,2^{28}}
=\boxed{\frac{15811}{2{,}121{,}982{,}279{,}680}}
\]

for fixed-three gain over fixed two.

Different `R` values of the `W` family are also disjoint, because
their minimum required burst counts differ. The union with `R>=4`
is missed by the fixed-three public selector but accepted adaptively.
Its exact density is

\[
\sum_{R=4}^{\infty}\frac1{7905\,2^{16R-28}}
=\boxed{\frac1{7905\cdot65535\cdot2^{20}}}
=\frac1{543{,}219{,}174{,}604{,}800}.
\]

These infinite sums are natural densities, not only formal cylinder
sums. The final tail and descent imply `n>3^(2h)`. Inputs at most `X`
can involve only `O(log X)` values of `h`; `t<=h` and
`R<=h/2+1` leave `O(log^3 X)` active triples. Cylinder counting errors
divided by `X` tend to zero, and the omitted geometric density sum
also tends to zero. For fixed `R`, only `O(log^2 X)` parameter pairs
are active. The exact fractions, rather than rounded decimals, define
the stated subunion densities.

Neither calculation assigns a density to an entire generic selector.
The larger independently counted named subclass also remains only a
proved subset of its corresponding public gain.

## 10. Persistent obstruction and verification boundary

The reset family is

\[
n_j=(2^{6j+2}-13)/9,\qquad j\ge1.
\]

For every even `j>=2`, its first maximal alternating tail remains
above the original input and ends even at

\[
x_1=(3^{6j}-1)/8.
\]

No next `P_a`, `a>=2`, can start. This obstruction excludes the input
from every raw fixed-burst language and from the raw adaptive
language, regardless of the number of permitted bursts. It does not
imply a public gap: `j=2`, namely `1819`, is already certified by S3.

The necessary following even run has exact length `v_2(j)`. After
that run its odd endpoint still exceeds the original target, as
proved in the Cycle-9 arithmetic report. A broader transition grammar
could admit this connector, but its retained-target and source
obligations would need new proofs. No connector implementation or
coverage theorem is included in this cycle.

The 13 finite reset probes in `results.json` have zero raw adaptive
successes. Only the even-valuation obstruction has the uniform proof;
the other sampled failures do not establish an all-`j` result.

The independent tests check actual maximal phases, all parity bits,
full-target inequalities, compressed/flat field agreement, changed
guard rejection, source tiers, exact minimum burst counts, adaptive
inclusion, and the persistent raw/public distinction. Two independent
agents reviewed the named-class induction and input bounds; the
formalization review is recorded separately in
`formal_cycle10/PEER_REVIEW_MULTI_BURST.md`.

This component does not claim a new kernel-checked implementation of
the Python burst parser. The formal ordinal graph results and the
new arithmetic proofs have explicit boundaries. On the covered
subclass, original targets, actual guards, arbitrary finite numbers
of failed expanding transfers, and independently decreasing proof
dependencies are all handled. Outside it, the coverage obligation
remains visible. Increasing an ordinal label or a fixed burst cap
does not by itself resolve that obligation.
