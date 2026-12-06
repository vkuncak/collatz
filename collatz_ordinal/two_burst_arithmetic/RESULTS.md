# Cycle 9: independent two-burst arithmetic and uniform strict gains

## 1. Scope and reproducible results

This component independently verifies the arithmetic behind the new
`two_burst/` compressed program and parser. It proves uniform descent
families with a failed first maximal alternating tail, exact hierarchy
levels for two specified subfamilies, and an infinite obstruction that
survives every increase in the number of bursts of the same form.

All targets are the **original positive input**. No global Collatz
coverage, novelty, or universal success of the parser is asserted. The
exact-tier statements below concern the unchanged, frozen hierarchy
`repeated_transfer/closure.py`; they are not claimed for arbitrary
two-burst words.

Run from the repository root:

```sh
python -m unittest collatz_ordinal.two_burst_arithmetic.test_arithmetic -v
python -m collatz_ordinal.two_burst_arithmetic.experiments
```

Seven test groups pass. `results.json` contains 18 uniform-family lift
audits, three lifts of a second new cylinder, the complete finite
suffix-bank premise and pumped-seed edge case, and 13 exact reset-index
audits. Flat word construction agrees field for field with independently
constructed compressed certificates. The tests replay actual parity bits
and frozen selectors in addition to checking the affine identities.

These bounded audits exercise the implementations of the proofs below;
the universal parameter claims do not follow from the finite examples.

## 2. Language, exact guards, and the original target

Use the shortcut Collatz map

\[
C(n)=\begin{cases}n/2,&n\text{ even},\\(3n+1)/2,&n\text{ odd}.
\end{cases}
\]

Parity strings are chronological. Put

\[
P_a=1^a0,\qquad a\ge2,\qquad T_q=(10)^q,\qquad q\ge1.
\]

A burst is a nonempty list of the expanding phases `P_a`, followed by
`T_q`. A word contains one or two bursts. Let its exact affine data be

\[
C^K(n)=\frac{3^s n+b}{2^K}.
\]

The flat constructor requires `2^K > 3^s` and computes the exact strict
cutoff

\[
N_0=\max\left(2,\left\lfloor\frac b{2^K-3^s}\right\rfloor+1\right).
\]

It computes the unique compatible residue `r mod 2^K`, and certifies all
`n >= N_0` in that residue. The checker recomputes the word, every affine
field, the residue, the least eligible member, and the strict endpoint
inequality. A decreasing suffix relative to its own entry never replaces
the original target inequality.

Each `P_a` has the map

\[
F_a(x)=\lambda_a(x+1)-\tfrac12,
\qquad \lambda_a=\frac{3^a}{2^{a+1}}>1.
\]

The complete parity word guarantees that its `a` odd steps are maximal
and that exactly one even step follows: the next block always starts
odd. Every such phase strictly increases its input.

For a compatible tail, write

\[
u=1+4^q b_0,\qquad b_0\ge1.
\]

Then its endpoint is `x=1+3^q b_0`. Every pair is the already certified
`1 mod 4` source. The recursive source invariant is

\[
(r,b_0)\longmapsto(r-1,3b_0),
\qquad u_r=1+4^r b_0,
\]

with `r` a natural-number parameter. This establishes all residue and
lower-bound guards before any source reuse.

If another burst follows, its first phase has at least two odd steps;
therefore `x=3 mod 4`. Consequently `v_2(b_0)=1`, so

\[
v_2(u-1)=2q+1,
\qquad q=\left\lfloor\frac{v_2(u-1)}2\right\rfloor.
\]

Thus a nonfinal tail is necessarily the **actual maximal** alternating
tail and has an odd endpoint. The final tail may be shorter than the
maximal tail; extending it to the maximal compatible length only lowers
the endpoint further.

### Original-target negative controls

The whole word `P_3 T_1` has multiplier `81/64 > 1`, even though its tail
strictly lowers the tail entry. The flat constructor rejects it as an
original-target descent certificate.

The general affine word `11101001` sends `7` to `8` with multiplier
`243/256 < 1` and offset `347`. Its endpoint exceeds its original input,
and the old exact checker rejects the claimed certificate. This word is
outside the burst grammar; it is an independent regression control
against replacing the endpoint check by a slope check. In particular,
`P_3 T_2` is a different word and is not used for this counterexample.

## 3. Independent proof of the finite parsing bound

Let `ell` be the total number of phase bits `sum(a_i+1)`, `Q` the total
number of tail pairs, and `K=ell+2Q` the full word length. Let `Lambda`
be the product of all phase multipliers. Every affine offset is positive,
so final descent implies

\[
\Lambda(3/4)^Q<1.
\]

For every `a>=2`,

\[
\lambda_a^3
=3^{a-2}(9/8)^{a+1}
\ge(9/8)^{a+1}.
\]

Also

\[
(9/8)^5>(4/3)^2
\quad\Longleftrightarrow\quad3^{12}>2^{19}.
\]

If `2ell >= 15Q`, these inequalities would give
`(9/8)^ell > (4/3)^(3Q) > Lambda^3`, contradicting the previous bound.
Thus

\[
2\ell<15Q,\qquad K<\frac{19Q}{2}.
\]

For each tail entry and endpoint, the formulas of §2 give

\[
u<(4/3)^q x,\qquad
(4/3)^{3q}<3^q<x.
\]

It follows that `u^3 < x^4`.

For two bursts, write their endpoints as `x_1,x_2`. The nonempty second
phase list expands `x_1` to its tail entry `u_2`. Final descent says
`x_2<n`, so

\[
x_1^3<u_2^3<x_2^4<n^4,
\qquad
3^{3Q}<x_1^3x_2^3<n^7.
\]

Put `B=bit_length(n)`, so `n<2^B`. Raising the last inequality to the
fourth power and using `3^12>2^19` gives

\[
19Q<28B,\qquad \boxed{K<14B}.
\]

Nothing here assumes that the first burst descends relative to either
its own start or the original input. For one burst, `3^Q<x<n`, giving
`19Q<12B` and the sharper `K<6B`.

This proves completeness of a finite structural parse within the stated
input-derived budget. It is not a guessed orbit-step budget. Every
accepted family member has actual prescribed phase guards. A nonfinal
tail is already maximal. Extending only the final tail gives another
successful one- or two-burst word, to which the same bound applies.
Therefore the parser cannot exhaust its budget before recognizing a
member of this language. On inputs outside it, the counter still
decreases and the parser returns an explicit gap.

I independently reviewed the new compressed checker and parser. Their
guard reconstruction, original-target retention, maximal-tail handling,
and strict `14B`/`6B` successful-word checks match this argument. The
acyclic program references and finite repetition counters are inherited
from the previously checked compressed program kernel.

## 4. A uniform family requiring a second burst

For integers `t>=0` and `h>=max(3,t)`, define

\[
V_{t,h}=(110)^t\,1^h0\,10\,110\,(10)^{2h}.
\]

Its first burst has phase lengths `(2,...,2,h)` and one tail pair. Its
second burst has phase length `2` and `2h` tail pairs. The counts are

\[
K=3t+5h+6,\qquad s=2t+3h+3.
\]

Put

\[
\gamma=(3/4)^{2h},\qquad
\alpha_h=\frac{27}{64}(27/32)^h.
\]

The `t=0` suffix has the exact map

\[
U_h(x)=\alpha_h(x+1)+1-\frac{33}{64}\gamma.
\]

Indeed, `P_h T_1` maps `x` to

\[
x_1=A_h(x+1)-\tfrac18,
\qquad A_h=\frac{3^{h+1}}{2^{h+3}}>1.
\]

Following `P_2` gives `(9A_h/8)(x+1)+31/64`; the final tail produces
the displayed map. The leading repeated phases satisfy

\[
P_2^t(n)+5=(9/8)^t(n+5).
\]

Hence the whole endpoint is

\[
z=\alpha_h(9/8)^t(n+5)+1-4\alpha_h-\frac{33}{64}\gamma.
\]

Since `t<=h`,

\[
\alpha_h(9/8)^t
\le\frac{27}{64}(243/256)^h<\tfrac12.
\]

Every compatible positive input is at least `7`: when `t=0`, the initial
run has at least three odd bits; when `t>0`, the only smaller candidate
with the initial `110` parity is `3`, but `110` takes `3` to an even
value and the next required parity is odd. Thus

\[
z<\frac{n+7}{2}\le n.
\]

The whole original-target descent is uniform, without searching any
trajectory or parameter for eventual success.

### The first maximal tail always fails

All leading `P_2` phases increase the start. Because `A_h>1`, the first
tail endpoint `x_1` exceeds its own pre-`P_h` input and hence exceeds the
original `n`. Its next block is exactly `P_2`, so §2 gives
`v_2(u_1-1)=3` and maximal first-tail length exactly one.

The previous Cycle-7 raw parser consequently stops at an insufficient
first tail of length one. Every member of this family is a Cycle-7 raw
gap; this is a whole-class statement.

### Unbounded necessary work after the failed tail

After only `h` of the final `2h` pairs, the endpoint relative to the
pre-`P_h` input `x` is

\[
z_h=\frac{27}{64}(9/8)^h(x+1)
      +1-\frac{33}{64}(3/4)^h.
\]

For `h>=8`, the leading coefficient exceeds one. At `h=8`, this is the
integer comparison `3^19>2^30`; it strengthens as `h` increases. The
remaining offset is positive. Thus `z_h>x>=n`: even after the first `h`
final pairs, the original target remains open. All preceding tail
checkpoints are larger, and the internal odd steps increase. The full
`2h` tail closes it.

This gives genuinely unbounded necessary work within the proof's final
tail. It is not an arbitrarily padded certificate whose original target
was already crossed before that tail began.

## 5. Exact frozen tier for the uniform family

For every member of `V_(t,h)`, the exact minimum frozen hierarchy tier is

\[
\boxed{t+1}.
\]

The proof has a finite frozen-grammar premise and a parameter induction.

**Finite bank premise.** The unchanged suffix bank has 58 words, of
which 36 start odd. Every odd bank word ends `00`; no bank word contains
four consecutive `10` pairs. The independent audit rechecks all words.
Every relevant suffix of `V_(t,h)` before the final tail avoids `00` and
contains four `10` pairs. Neither word can therefore prefix the other.
No bank certificate covers such a start, irrespective of which word is
longer.

**Direct frozen sources.** At a preliminary `P_2`, the next phase starts
with at least two odd steps. This excludes the interrupted `P_2 T_1`
source and the pullback to `1 mod 4`. The child starts `1101` or `111`,
excluding the `1100` pullback. The ordinary odd-run family needs at least
two even steps, whereas the actual even run is one. At `P_h`, `h>=3`,
the one-pair composite has slope `A_h>1`, so the interrupted family or
pullback to `1 mod 4` would require extra zero bits absent here. The
`1100` pullback fails because the child begins `10`.

The only pumped-seed candidate has exactly `t` initial `110` copies:
`v_2(n+5)=3t+2`. Its seed starts with five ones, excluding `h!=5`.
For `h=5`, the family and fixed seed first differ at position 13:

```text
family prefix: 1111101011010
seed prefix:   1111101011011
```

These are two parity strings whose exact first mismatch is checked;
they are not a diagram of the dynamics.

**The S0 one-phase alternative.** At a preliminary `P_2`, the child has
no direct known source by the same exclusions. At `P_h`, its child has
the known `10` source, but `P_h T_1` increases the original input. All
other direct child sources are excluded by the bank premise or the
`1 mod 4` guard. Thus every leading-prefix suffix `P_2^s U_h` is an S0
gap.

**Base success.** For `U_h`, S1 takes the actual `P_h`, uses `10`, and
reaches the still-too-large first-tail endpoint. There the second `P_2`
and first final pair form the established S0 source `11010`. If the
original target remains open, every remaining final-tail checkpoint is
`1 mod 4` and S0 supplies `10`. The uniform endpoint inequality proves
that this process crosses the original target within the given word.

**Induction.** Suppose a start has `s>0` leading `P_2` copies. Its
initial phase expands to a child with `s-1` copies. Lower tiers fail at
that child, so the current start fails through tier `s`. Tier `s+1`
can use the child's successful tier `s`. Its returned word is a prefix
of the family word because the unchanged interpreter clips every
source at its retained target. Before the final tail all relevant
checkpoints remain above the child input, so a successful return occurs
inside the final tail. If it is still above the parent's original
target, further `10` sources finish the remaining tail. This proves
success and the returned-prefix property together.

In particular, all classes with `t>=3` lie outside S3. Their Cycle-7 raw
gap therefore becomes a Cycle-7 **public** gap, while Cycle 9 recognizes
them. This conclusion uses both exclusions; a raw grammar gap alone
does not imply a public gap.

## 6. A smaller new cylinder and a positive gain bound

There is a second useful family. Prepend `P_3 T_1` to any Cycle-7
terminal group with `t` preliminary phases, final `h>=3`, and `q>=4`,
provided the **whole** two-burst affine map contracts and satisfies the
exact original-target cutoff.

The first burst maps

\[
n\longmapsto x=\frac{81n+73}{64}>n.
\]

The second group's final endpoint is below `n<x`, so its own exact
terminal-group cutoff is satisfied. It has minimum frozen tier
`m=t+1`. The initial S0 sources fail by the bank and `P_3 T_1` expansion
arguments. At every positive resolver tier, the first drain necessarily
uses the inherited `10` source, reaches `x>n`, then asks the lower tier
to certify `x`. Consequently tiers at most `m` fail; tier `m+1`
succeeds, completing any leftover final-tail pairs against the original
`n`. Thus this family has exact minimum tier `t+2`.

For the second group `P_2 P_2 P_3 T_4`, the complete class is

\[
\boxed{n\equiv9{,}709{,}639\pmod{2^{24}}}.
\]

Its affine endpoint is

\[
z=\frac{14{,}348{,}907n+42{,}601{,}555}{16{,}777{,}216}.
\]

The exact cutoff is `18`, already below the least positive residue.
At that least member the first tail reaches `12,288,763`, still above
the original input; the complete word reaches `8,304,283`. Every member
has minimum frozen tier four and is a Cycle-7 raw gap. The complete
cylinder, not just this least representative, is new public acceptance.
Its natural density is exactly `2^-24`. No claim is made that its least
member is the least new Cycle-9 input overall.

For the uniform subfamily `t>=3,h>=t`, distinct parameter pairs give
prefix-incomparable words: the leading number of `P_2` phases and the
first subsequent run `h>=3` distinguish them. Their cylinder densities
therefore sum to

\[
\sum_{t=3}^{\infty}\sum_{h=t}^{\infty}2^{-(3t+5h+6)}
=\frac1{31\cdot255\cdot2^{17}}
=\frac1{1{,}036{,}124{,}160}.
\]

This infinite union has a natural density, not merely a formal sum.
Final descent gives `n>3^(2h)`, so inputs at most `X` can involve only
`O(log X)` values of `h`, and `t<=h` leaves `O(log^2 X)` active parameter
pairs. Counting an individual cylinder differs from its density times
`X` by a bounded amount. After division by `X`, the aggregate error
tends to zero, while the omitted geometric density tail tends to zero.

These classes start `110`; the fixed cylinder starts `1110`. They are
disjoint. The new public acceptance therefore contains a set of exact
density

\[
\boxed{
2^{-24}+\frac1{7905\cdot2^{17}}
=\frac{8033}{132{,}623{,}892{,}480}
\approx6.05697800734615\times10^{-8}.
}
\]

This is a **lower bound** for the total gain of Cycle 9 over Cycle 7.
It is a sparse arithmetic increment. It does not measure the entire
two-burst domain or establish anything about the density of its unknown
complement. The exact fraction is authoritative; the decimal is rounded.

## 7. Reset obstruction: more identical bursts cannot suffice

Consider the established reset family

\[
n_j=\frac{2^{6j+2}-13}{9},\qquad j\ge1.
\]

Its first two actual one-even phases have lengths `2` and `6j-1`. They
reach

\[
u_j=\frac{3^{6j-1}-1}{2},\qquad
v_2(u_j-1)=2+v_2(3j-1).
\]

The first maximal tail has

\[
q_j=\left\lfloor\frac{2+v_2(3j-1)}2\right\rfloor.
\]

Its endpoint remains above the original target for **every** `j`. A
direct lower bound, also recorded in Cycle 7, is

\[
q_j\le2j,\quad u_j-1>3^{6j-2},\quad
z_j>\frac19(6561/16)^j>\frac49\,64^j>n_j.
\]

Here `6561/1024>4` implies the middle strict comparison for all `j>=1`.

If `v_2(3j-1)` is even, maximality leaves an odd tail coefficient and
an **even** endpoint. No next `P_a`, `a>=2`, can start there. Therefore
all these inputs are raw gaps for the two-burst language and, more
strongly, for any finite number of bursts of precisely the same form.
Every even `j` has `v_2(3j-1)=0`, giving an explicit infinite subfamily.

For even `j`, more detail is available:

\[
z_j=\frac{3^{6j}-1}{8},\qquad v_2(z_j)=v_2(j).
\]

The valuation follows by factoring powers of `729`, whose difference
from one has valuation three. After the necessary following even run,

\[
\frac{z_j}{2^{v_2(j)}}>\frac{3^{6j}}{9j}>n_j.
\]

Indeed `3^(6j)-1>(8/9)3^(6j)`, `2^v_2(j)<=j`, and
`(729/64)^j>4j` (true at `j=1` and preserved by multiplication). Thus
adding that even connector would permit a new odd phase, but would not
itself solve the retained original-target obligation. This gives a
concrete next structural barrier beyond increasing the burst count.

The odd-valuation branch permits a second burst and is not decided by
this uniform parity lemma. Finite probes at
`j=1,2,3,4,5,6,7,8,10,11,30,43,171` are all raw Cycle-9 gaps, for the
distinct exact reasons in `results.json`. This finite result is not
promoted to an all-`j` theorem.

Raw and public statuses must remain separate. On the sampled small
indices, both old and new public selectors certify `j=1,2,3,5,7`; both
report gaps at `j=4,6,8,10,11`. In particular `j=2`, namely `1819`, has
the uniform raw-language obstruction but is already covered by S3.
No new universal frozen-tier lower bound for the reset family is
asserted here.

## 8. Implementation boundary and conclusions for the ordinal program

The construction establishes four concrete obligations on its covered
domain:

1. The final affine certificate retains the original input and checks
   its exact strict inequality.
2. Full-word residues imply actual maximal phase guards; every reused
   tail source has its correct residue and lower bound.
3. A failed first tail is allowed, with the second phase and tail
   justified by an explicit parameter-uniform endpoint inequality.
4. Finite program dependencies and tail recursion terminate by
   independently decreasing natural parameters. The bounded parser
   terminates by a proved original-input budget.

No unrestricted orbit is searched for a successful tier or a successful
number of bursts. The old public fallback is independently total and
can still return a gap. The Python/affine proof boundary remains
separate from the Cycle-8 formal ordinal graph results; no new kernel
formalization of the two-burst arithmetic is claimed.

The hierarchy can already have arbitrarily large finite dependency
depth while its actual dependency height is `omega`, as Cycle 8 proved.
The new arithmetic extends the class of target-preserving phase
patterns. It does not increase that ordinal height or imply that a
larger ordinal by itself resolves the remaining coverage obligation.

Finally, the prescribed certificate and the parser's maximal extension
may have different lengths. For `V_(3,3)`, the least member is
`878,598,139`: the stated 30-step word ends at `317,010,025`, while the
parser takes seven rather than six final pairs and returns a 32-step
certificate ending at `237,757,519`. Both are valid, and neither count
is silently substituted for the other in `results.json`.
