# Fixed and adaptive numbers of contracting bursts

## 1. New results and their limits

The cycle-9 grammar and exact affine checker now admit any specified
finite number R of bursts. The parser is complete for that grammar and
independently total on every input. A successful word of K parity bits
from n>1 satisfies

\[
K<18\bigl((4/3)^R-1\bigr)\operatorname{bitlength}(n).
\tag{1}
\]

All budget arithmetic is exact. The R=1 and R=2 cases recover the
earlier constants six and fourteen. The public fixed-cap selector
defaults to R=3 and retains the whole cycle-7 public fallback. Its
R=2 version has exactly the previous cycle-9 accepted set.

There is a concrete strict extension: every positive input

\[
n\equiv46,435,143\pmod {2^{27}}
\tag{2}
\]

requires three raw bursts, has exact frozen-hierarchy tier four, and
was outside the cycle-9 public selector. The least representative ends
at 44,678,467. This class alone supplies a new-coverage density of
2^-27. No minimum-input claim is made for the whole new language.

There is also a separate adaptive selector with

\[
R(n)=\max(3,\operatorname{bitlength}(n)).
\tag{3}
\]

It accepts a proved broad subclass with arbitrarily many necessary
bursts. On that subclass, if M is total expanding-phase count and R is
the necessary burst count, the exact frozen tier is M, and

\[
n>2^{R+1},\qquad
M+R\le2\operatorname{bitlength}(n)-3.
\tag{4}
\]

These are input-derived bounds for the named subclass. They do not
prove that the adaptive selector contains the union of every generic
fixed-R language. An infinite explicit reset family remains outside
every raw fixed-R language and outside the raw adaptive language.
The previous public fallback can still cover some such inputs.

## 2. Grammar and exact programs

Retain the shortcut Collatz map, stopped at one, and write

\[
P_a=1^a0\quad(a\ge2),\qquad T_q=(10)^q\quad(q\ge1).
\]

A burst is a nonempty list of P_a phases followed by T_q. A generic
program is any finite nonempty list of bursts. Every nonfinal tail
must be maximal and have an odd endpoint: a shorter tail would leave
an odd run of length one, which cannot begin the next P_a. The final
tail may be extended to its actual maximum without losing descent.

These facts are the same local guard lemmas proved in the cycle-9
report. Their affine identities are

\[
P_a(x)=\lambda_a x+\lambda_a-\tfrac12,
\quad\lambda_a=3^a/2^{a+1}>1;
\qquad
u=1+4^q b\longmapsto x=1+3^q b,
\quad b\ge1.
\tag{5}
\]

The complete summary is (3^s n+c)/2^K. It is accepted only when
D=2^K-3^s>0, with exact original-target cutoff

\[
n\ge L=\max(2,\lfloor c/D\rfloor+1),
\tag{6}
\]

and the exact dyadic parity guard. The independent prior checker
recomputes every summary and the least eligible representative. The
new DAG additionally shares equal whole-burst subprograms and powers
of repeated bursts. No generic Family carries frozen-tier metadata.

Generic full class words need not require all their bursts at every
member. `first_failure_conditions` gives the exact extra original-input
conditions for each proper tail to fail. `replay_family` records the
first successful tail separately. The parser stops there, even if a
longer checked class word is available.

All intermediate values are above one. Expanding phases increase
their sources, and the guarded alternating tails in (5) end above one.
Thus these are prefixes of stopped executions, not formal identities
requiring the cycle through one to continue.

## 3. The general successful-word bound

Consider a successful word with r bursts. Let ell be total parity
length of its expanding phases, Q the sum of its tail-pair counts,
and K=ell+2Q. Positive affine offsets and final descent force
Lambda(3/4)^Q<1, where Lambda is the product of expanding multipliers.
For every a>=2,

\[
\lambda_a^3=3^{a-2}(9/8)^{a+1}\ge(9/8)^{a+1}.
\]

As before, 3^12>2^19 gives

\[
2\ell<15Q,\qquad K<19Q/2.
\tag{7}
\]

Let u_i be the entry to tail i and x_i its endpoint. Equation (5)
gives u_i<(4/3)^(q_i)x_i and (4/3)^(3q_i)<3^(q_i)<x_i. Hence
u_i^3<x_i^4. Each next burst contains a nonempty expanding prefix,
so x_(i-1)<u_i and consequently

\[
x_{i-1}^3<x_i^4.
\tag{8}
\]

Starting from x_r<n, backward substitution gives
x_i<n^((4/3)^(r-i)). Multiplying 3^(q_i)<x_i yields

\[
3^Q<\prod_{i=1}^r x_i
<n^{\sum_{j=0}^{r-1}(4/3)^j}
=n^{3((4/3)^r-1)}.
\tag{9}
\]

Write B=bitlength(n), so n<2^B. Raising (9) to the twelfth power and
using 3^12>2^19 gives

\[
19Q<36((4/3)^r-1)B.
\]

Together with (7), this proves (1) for r actual bursts, and therefore
also for any allowed cap R>=r. The proof did not assume that the proper
tails fail the original target, so it applies to generic full words
as well as minimal operational traces.

## 4. Total parsing, completeness and minimum burst count

`recognize(n,max_bursts=R)` validates R>=1 and stores the original n.
It computes the exact rational bound as

\[
N_R=18(4^R-3^R)B,\qquad D_R=3^R,
\quad\text{integer budget}=\lfloor N_R/D_R\rfloor.
\tag{10}
\]

It then reads actual closed odd phases and their maximal alternating
tails, charging their full parity lengths. Every continuing phase
consumes at least three units. The natural measure budget-consumed
strictly decreases; every input returns after finitely many structural
reads, independently of unproved Collatz behavior.

The floor in (10) is safe. A successful integer length K satisfies
K<N_R/D_R, hence K<=floor(N_R/D_R), including nonintegral bounds.
The program checks the stronger successful invariant by exact cross
multiplication K D_r<N_r using its actual burst count r. It never
uses floating-point logarithms or an approximate cutoff.

For completeness, any successful grammar word has forced actual
phases and maximal nonfinal tails. Extend its final tail to the actual
maximum. The resulting word is still successful and obeys (1), so
its entire length and every charged prefix fit the budget. The parser
returns that certificate or an earlier original-target descent.

This argument also proves `minimum_bursts`: on a recognized input,
the number of completed bursts is the least number for any word in
this grammar to descend. Before the last burst, maximal tails fail;
shorter tails have larger endpoints and cannot close the target.
The next phase cannot bypass an actual alternating delimiter. This
minimum counts bursts, not frozen source-hierarchy tiers.

Let G_R be the raw accepted set. Then G_R is increasing with R. A
larger budget cannot lose an earlier successful trace. The public
fixed-cap selector U_R adds the same complete cycle-7 fallback to G_R.
Thus U_R is increasing too, and U_2 is the preceding cycle-9 public
accepted set. Default U_3 preserves it.

## 5. A named subclass with exact dependency depth

Choose R nonempty phase lists. Each entry is at least two and the last
entry of each list is at least three. Give every proper burst one
10 pair and the final burst q>=4 pairs. Retain only its full exact
cutoff cylinder. `expanding_delay_family` checks precisely these
structural hypotheses.

Let M be the total number of phases across all lists. For every
member of this class:

1. Its minimum raw burst count is R.
2. Its exact minimum frozen-hierarchy tier is M.
3. Every proper tail endpoint is above the original input.

### Why the proper bursts increase

For a last run h>=3,

\[
P_hT_1(x)=\frac{3^{h+1}}{2^{h+3}}(x+1)-\frac18.
\tag{11}
\]

Its multiplier is at least 81/64>1 and its offset is positive. Earlier
P_a phases also increase. Thus each whole proper burst increases its
entry, keeping all proper tail endpoints strictly above the original.
The following phase forces each of those one-pair tails to be maximal.
This proves the claimed minimum raw burst count.

### Frozen S_0 exclusions

The unchanged S_0 source catalog is the one audited in the previous
terminal-ladder and two-burst reports. The new words avoid 00 and
contain (10)^4. Every odd finite-bank word ends in 00 and lacks that
alternating substring, so prefix comparability excludes every bank
cylinder uniformly.

The same argument uniformly excludes all pumped-seed words. The fixed
SEED_TAIL ends in 00, begins with five ones and does not contain
10101010. Prefixing (110)^t cannot create the missing alternating
substring across that junction, and appending even steps cannot create
it either. Thus every pumped word ends in 00 and lacks (10)^4.

The remaining direct and pullback templates either require a second
even step, or require the one-even h=2 phase to be followed by an
odd run of length one. A run-two phase in the present subclass is
never the last phase of its burst, so its successor odd run is at
least two. The final one-phase h>=3,q>=4 case is exactly the prior
cycle-7 base case. At a tail entry, the inherited direct source is
the existing 10 certificate. On a proper burst that certificate
still ends above the original source by (11).

### Structural induction for exact tier M

All functions S_r remain the unchanged total frozen hierarchy. We
compare their accepted sets A_r, not their function domains.

If the first phase list has another phase after its first, stripping
the initial actual P_a leads to a smaller named class with M-1 phases
and a larger checkpoint. Its final endpoint is below the original,
so it is below that checkpoint as well. Lower source tiers fail by
induction. Tier M can use the tier M-1 source.

If the first list contains only its last h>=3 phase and is nonfinal,
the parent first reaches a 1-modulo-4 tail entry. Every inherited tier
returns the existing 10 source, reaching the next burst above the
original. That remaining named class has M-1 phases, so the same
source-tier argument applies.

In either case, a successful child first descent can occur only in
the final alternating tail: all proper bursts increase and all
expanding phases increase. If the child's endpoint is not yet below
the parent's retained original target, existing 10 sources continue
down that final tail until it is. All returned certificates are
prefixes of the displayed guarded word. The base case M=1 is the
previous single terminal phase theorem. This proves both failure
below tier M and success at tier M.

This theorem is attached only to the named subclass. Generic burst
families may have an earlier descent, a run-two last phase, longer
nonfinal tails, or lower-tier certificates. No tier claim is made
for them by the generic carrier or parser.

## 6. Input-derived bounds for the named subclass

Let nu=9/8 and mu=81/64=nu^2. A phase of length at least two has
multiplier at least nu; the last phase of each burst has multiplier
at least 27/16. Including the single pair of each proper burst, the
multiplier before the final T_q is at least

\[
L_0=\nu^{M-R}\mu^{R-1}(27/16)
=\nu^{M+R-2}(27/16).
\tag{12}
\]

All affine offsets are positive. Descent therefore implies
L_0<(4/3)^q. The final guard and descent give 3^q<n. Now use the exact
inequalities

\[
\nu^6>2,\qquad(27/16)^6>16,
\qquad(4/3)^{3q}<3^q.
\]

Raising (12)'s strict upper bound to the sixth power yields

\[
2^{M+R+2}<(4/3)^{6q}<3^{2q}<n^2<2^{2B}.
\tag{13}
\]

Since M,R,B are integers, M+R<=2B-3. Also M>=R, so (13) implies
n>2^(R+1) and B>=R+2. This proves (4).

The adaptive cap (3) therefore contains every member of this named
subclass, irrespective of the number or sizes of its expanding
phase lists. This is a single independently total parser whose
proved accepted families require arbitrarily many bursts and source
tiers. It does not rely on waiting for an unknown orbit event.

The generic adaptive budget, however, grows like B(4/3)^B. This is
exponential in input bit length, and no efficient global Collatz
algorithm or all-input stopping-time bound is asserted. In particular
we have not proved R<=B for every generic descending burst word.

## 7. Concrete gain and strictness at every fixed cap

Let Q=P_3T_1. The subfamily

\[
Q^d\left(\prod_{i=1}^t P_{a_i}\right)P_hT_q,
\quad h\ge3,\ q\ge4,
\tag{14}
\]

is built by `delayed_terminal_family`. Its minimum raw burst count is
d+1 and its exact frozen tier is d+t+1, subject to its full exact
cutoff. These claims follow from the general named theorem, with no
additional sufficient multiplier budget.

For d=2, a_i=(2), h=3 and q=4, the word Q^2 P_2 P_3 T_4 has 27 bits
and 17 odd steps. Its exact cutoff is 78, its residue is 46,435,143,
and its least positive representative is already above the cutoff.
That representative ends at 44,678,467. Every member of (2) has
minimum three bursts and tier four. Its first failed one-pair tail
also prevents cycle-7 raw recognition. Thus it lies outside both
the two-burst raw grammar and the common S_3 fallback.

For every old cap R>=1, a uniform strictness witness is

\[
Q^R P_2^t P_3T_q,
\quad t=\max(0,3-R),\quad q=R+t+2.
\tag{15}
\]

Here q>=5. The multiplier is contracting because
81/64<4/3, 9/8<4/3, and 27/16<(4/3)^2. Its cutoff cylinder is therefore
nonempty. Its minimum burst count is R+1 and its exact tier is
R+t+1>=4. It is outside U_R and its common fallback, and belongs
to U_(R+1). Thus every fixed public inclusion is strict:

\[
U_R\subsetneq U_{R+1}\quad(R\ge1).
\tag{16}
\]

By (4), the adaptive selector accepts every witness cylinder (15).
Hence its accepted set is not contained in any fixed U_R. It contains
U_3 because its chosen cap is always at least three. **This does not
assert that it contains every U_R for R>3**: that stronger generic
union-inclusion statement remains unproved.

The independent arithmetic module additionally proves the sufficient
uniform family P_2^t Q^(R-1) P_h T_(2h), with
h>=max(3,t+2(R-1)). Its initial P_2 phases occur before the Q repetitions,
whereas those in (15) occur after them. They are separate families;
both are covered by the general named theorem.

The root density module counts a larger specified union of named
classes. Its density statements concern that proved subunion rather
than the entire generic fixed or adaptive selectors.

## 8. Persistent complement and verification

For every even j>=2, the reset n_j=(2^(6j+2)-13)/9 reaches its first
maximal alternating tail above its original value, ending even at
(3^(6j)-1)/8. It cannot start another burst. This obstruction is
independent of the burst cap, so these inputs lie outside every G_R
and outside the raw adaptive language. Additional even steps are
not part of the current grammar. This statement is not a public-gap
claim: for example, the retained older selector certifies n_2=1819.

The finite tests compare R=2 with the frozen cycle-9 implementation,
check raw monotonicity, reconstruct affine words independently, replay
actual parity, test lifts of the new 27-bit class, verify arbitrary
named phase lists against frozen hierarchy tiers, and reject changed
original cutoffs and malformed structure. They also test the adaptive
selector on families requiring up to twenty bursts, without treating
that finite test as the unbounded theorem.

Run from the workspace:

```text
python -m unittest collatz_ordinal.multi_burst.test_multi_burst
python -m collatz_ordinal.multi_burst.experiments
```

The suite has eight test groups. `results.json` records exact
certificates, four lifts of the new class, six fixed-cap separation
examples, four general named examples, six uniform examples, five
persistent-reset samples and ten preserved public successes. The
formalization agent independently audited the rational bound and
floor-budget argument. No new Lean certification of this generic
Python interpreter is claimed here.
