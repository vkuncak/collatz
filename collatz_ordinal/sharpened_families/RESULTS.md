# Cycle 6: the sharp terminal threshold and a concrete new accepted input

The cycle-5 adaptive phase-list theorem remains valid with **h>=3**, replacing
the former sufficient threshold h>=59. The new threshold is sharp for its
exact minimum-tier statement: the whole h=2 terminal class is already
accepted by the frozen base.

The improvement comes from a complete finite audit of the unchanged source
bank and a two-way prefix argument. It does not add bank entries, change
earlier selectors, or assume that an orbit search terminates. The constructor,
checker, exact evidence, and proofs here are new files; cycles 1–5 remain
unchanged. No claim of literature novelty or global Collatz coverage is made.

## 1. The sharpened theorem

Use the shortcut Collatz map, with odd action `(3n+1)/2`, even action `n/2`,
and stopped execution at 1. Let

\[
\mathbf a=(a_1,\ldots,a_t),\quad a_i\ge2,\quad
A=\sum_i a_i,\quad \Lambda=\frac{3^A}{2^{A+t}}.
\]

Take

\[
W_{\mathbf a,h}=
\left(\prod_i1^{a_i}0\right)1^h0(10)^{2h},
\qquad h\ge3,
\qquad \Lambda(27/32)^h<1.
\tag{1}
\]

The last condition is the exact integer inequality

\[
3^{A+3h}<2^{A+t+5h}.
\tag{2}
\]

**Theorem.** Every positive integer in this word's exact parity cylinder
has a descent below its original start. In the frozen cycle-3 base S_0 and
the repeated-transfer hierarchy, its exact minimum successful tier is t+1.
The returned successful word is a prefix of W_(a,h).

The four contracts are explicit:

| Contract | Reason |
|---|---|
| Original target | The full affine endpoint is proved below the original n |
| Actual guards | Every listed odd run is maximal, each following even run has length one, and every source has its residue and lower bound |
| Valuation changes | Preliminary sizes may increase; a subsequent tail has a decreasing counter independent of all coefficient valuations |
| Recursive dependencies | Source lookup lowers the tier; continuing drains lower their checkpoint; recognition lowers an initial-input precision budget |

These statements apply to the admitted grammar. Arbitrary uncontrolled
switching is not proved well founded, and no input-derived sufficient tier
has been supplied for every positive integer.

## 2. The arithmetic proof works already at h=3

A preliminary phase P_a=`1^a0` has action

\[
F_a(x)=\lambda_a x+\lambda_a-\frac12,
\qquad \lambda_a=\frac{3^a}{2^{a+1}}\ge\frac98.
\]

Its common shifted amplitude bound is

\[
F_a(x)+5
=\lambda_a(x+5)+\frac92-4\lambda_a
\le\lambda_a(x+5).
\]

Thus, if x is the checkpoint before the final h phase,

\[
x+5\le\Lambda(n+5).
\tag{3}
\]

Every preliminary phase increases a positive checkpoint. Its maximality is
part of the complete parity guard: the displayed a odd bits are followed by
one even bit and another odd bit.

After the final h phase,

\[
u=\frac12(3/2)^h(x+1)-\frac12
=1+4^{2h}b,\qquad b\ge1.
\tag{4}
\]

The last equality is exactly the tail's parity guard. Its positive
coefficient follows from the actual expanding phase. For r>0 the known
source `10` gives

\[
1+4^r b\longmapsto1+4^{r-1}(3b).
\tag{5}
\]

The recursive parameter r decreases, while b may increase and may have any
2-adic valuation. Each source starts at least at 5. After the 2h calls,

\[
z=\frac12(27/32)^h(x+1)+1-\frac32(3/4)^{2h}
<\frac{n+7}{2}\le n.
\tag{6}
\]

Here (3) gives x+1<=Lambda(n+5)-4, and (1) makes the coefficient of n+5
less than one half. The last inequality needs n>=7. If the initial run is
at least three this follows immediately. If the initial run is two, its
one-even phase and odd child give the prefix `1101`, whose least positive
representative is 11. Therefore h>=3 suffices for the entire original-target
argument, including the empty preliminary list.

The word's length is A+t+5h+1 and its odd-step count is A+3h. The constructor
checks its exact affine offset, residue, least eligible input, lower bound,
and original-target inequality using the unchanged earlier checker.

## 3. Replacing the length cutoff by a complete bank exclusion

The old h>=59 restriction was used to outrun a finite bank of suffixes.
The new audit checks the entire frozen bank:

| Exact finite property | Result |
|---|---:|
| Total bank words | 58 |
| Odd-starting bank words | 36 |
| Every odd-starting word ends in `00` | Yes |
| Any bank word contains `10101010` | No |
| Longest initial `10`-alternating prefix | 6 bits |

`bank_exclusion_audit()` recomputes these facts from all 58 source objects;
`results.json` records all their words. The constructor and public checker
verify the premises against this unchanged bank.

Every family word with h>=2 avoids `00` and contains four successive `10`
pairs. Let B be an odd-starting bank word and W one of these family words.
If B were a prefix of W, its final `00` would occur in W, a contradiction.
If W were a prefix of B, then B would contain `10101010`, also a
contradiction. Thus neither word can prefix the other.

Two finite parity words compatible with the same input must be comparable
by prefix. Therefore no member of the family cylinder can match B, even
when B is longer than W. This second direction is what removes the length
threshold. The same argument applies to the child tail `(10)^(2h)` after
the final phase. Even-starting bank words are excluded at every relevant odd
checkpoint.

## 4. Remaining base patterns, including the terminal-five edge case

At every preliminary phase, the odd run is at least two, the even run is
one, and the next odd run is at least two. Consequently:

- The even and 1 mod 4 sources fail at the input.
- The original odd-run source needs more than one even step.
- The interrupted odd/even/odd source and the pullback to 1 mod 4 require
  the next odd run to have length one.
- The pullback to 3 mod 16 requires child prefix `1100`; the actual child
  begins either with at least three ones or with `1101`.

At the final h phase, the child does start `10`, so a different argument is
needed. A candidate with one even step and one subsequent `10` source has
slope

\[
\frac{3^{h+1}}{2^{h+3}}>1\qquad(h\ge3).
\tag{7}
\]

Its offset is positive as well. Thus it cannot certify descent for any
positive input. An accepted interrupted candidate or 1 mod 4 pullback must
use additional zeros at the respective position, which mismatch the
alternating tail. The 3 mod 16 pullback still fails because its child starts
`10`, not `1100`.

For the old pumped source, let q be the number of initial runs of length two.
If the following run is at least three, its checkpoint has valuation
`v2(x+5)=2`, so the old selector recovers exactly q via `v2(n+5)=3q+2`.
If q=0 there is no positive pumped candidate. Otherwise its fixed seed
requires the beginning `1111101011`.

If the next run is a preliminary run different from five, it mismatches
immediately. If that preliminary run equals five, its next run is at least
two, whereas the seed requires a run of length one. If the next run is the
terminal h phase, h!=5 again mismatches its initial run. The remaining case
is **terminal h=5**. Here the exact prefixes are

```text
fixed pumped seed: 1111101011
terminal h=5 word: 1111101010
```

They differ at the fourth bit of the following tail. Thus the pumped source
is excluded in this edge case too. Reusing only the preliminary-run argument
would not establish this terminal case.

Together with Section 3, this excludes the entire direct base grammar.
After a preliminary phase, the child is another such suffix family, so
S_0's one-phase alternative has no direct source. After the final phase,
its only direct source is `10`, and (7) shows its endpoint exceeds that
phase's original input. Hence the one-phase alternative also fails.

For example at n=29127, the actual long phase gives 49153. One known source
decreases 49153 to 36865, still above 29127. The composed original-target
certificate is correctly rejected. A second `10` source gives 27649 and
closes the target.

## 5. Exact tier and independent recognition

Removing preliminary phases reduces Lambda, so condition (1) is inherited
by every suffix of the phase list. The exact-tier induction is therefore
unchanged after the new complete S_0 exclusion:

- At r<=t, inheritance fails, and the first actual phase asks tier r-1 for
  the suffix list of length t-1. That request is a gap by induction.
- At t+1, the suffix request succeeds at tier t. If its clipped endpoint is
  below the parent's retained target, the parent closes. Otherwise it lies
  at a proper `10` tail endpoint; the known source remains applicable.
  Bound (6) guarantees crossing by the end of the finite tail.

The base case t=0 is now valid at every h>=3, using (7) for S_0 rejection.
The stronger invariant is that every successful returned word is a prefix
of W and first crosses its own target at a `10` endpoint. This justifies
the parent's continuing source guard without assuming a certificate will
eventually appear.

The independently total recognizer also keeps its cycle-5 bounds. From (4)
and (1),

\[
n+5>2\cdot9^h.
\tag{8}
\]

Every preliminary multiplier is at least 9/8, and `(9/8)^2>32/27`, so
t<2h. Also, putting ell=A+t,

\[
\lambda_a^3=3^{a-2}(9/8)^{a+1},\qquad
(9/8)^\ell\le\Lambda^3<(32/27)^{3h}<(9/8)^{6h}.
\]

Thus ell<6h. If B=`bit_length(n+5)`, (8) implies B>=3h+2, giving

\[
\ell<2B,
\qquad t+1<\operatorname{bitlength}(n).
\tag{9}
\]

All these inequalities already hold at h=3. The parser stops after its
initial-input precision budget, returning a family certificate or a gap.
It does not enumerate tiers until success. The independent implementation
and compressed guard checker are in `../sharpened_dependencies/`.

## 6. Sharpness and the excluded h=1,2 cases

For h=2 and no preliminary phases,

\[
W_2=110(10)^4
\]

has least positive representative 683. **Every input in this cylinder**
starts with `11010`, the established S_0 source whose affine action is

\[
\frac{27n+23}{32}<n\qquad(n\equiv11\pmod {32},\ n>0).
\]

Indeed the compatible positive inputs are at least 11. The whole h=2 class
is therefore in S_0, rather than having the predicted exact tier 1. This
proves sharpness of h>=3 for the stated exact-tier theorem.

Moreover, under the **same amplitude budget**, lowering h below three cannot
add a new success beyond the S_3-preserving wrapper. For h=2,

\[
\Lambda<(32/27)^2<\lambda_3,
\qquad \lambda_2^3>(32/27)^2.
\]

Thus every preliminary run must be two and t<=2. The terminal h=2 class
already has its `11010` prefix certificate in S_0. Applying the same
target-retaining suffix argument gives coverage by S_t, hence by S_2.
For h=1, the budget similarly restricts the list to runs of two with t<=1;
the terminal word is a 1 mod 4 class already in S_0. These cases are covered
by S_1. This observation is scoped to this amplitude grammar and says
nothing about unrelated proof families.

## 7. A proved least new input beyond the inherited S_3 domain

The sharpened family's least input outside S_3 is

\[
\boxed{23\,379\,963}.
\]

It has preliminary list `(2,2,2,2)`, final h=3, and exact minimum tier 5.
Its original-target certificate reaches 19,995,985 in 24 shortcut steps.
The initial actual phase endpoints and tail checkpoints are

\[
\begin{aligned}
23\,379\,963&\to26\,302\,459\to29\,590\,267
\to33\,289\,051\to37\,450\,183\to63\,197\,185,\\
63\,197\,185&\to47\,397\,889\to35\,548\,417
\to26\,661\,313\to19\,995\,985.
\end{aligned}
\]

The first line contains whole actual phases; each arrow in the second line
is one known `10` source. The source target changes do not replace the
retained original target 23,379,963.

This minimality is proved by an exhaustive **finite parameter** calculation,
not a scan of positive inputs or an extrapolated orbit check. For each fixed
h, every admitted list satisfies t<2h and A+t<6h. `admitted_phase_lists(h)`
enumerates all of them, pruning only when the exact budget fails; the
multiplier increases with every appended run and with its length.

An input outside S_3 in this grammar must have t>=3. The enumeration checks
all 63 such families for h=3,...,7 and their exact least representatives.
For h>=8, (8) gives

\[
n+5>2\cdot9^8=86\,093\,442>23\,379\,968,
\]

so none can improve the displayed witness. The finite enumeration and this
uniform excluded-tail bound together establish global minimality **within
the sharpened grammar outside S_3**. It is not the least gap of S_3 among all
positive inputs, nor the least possible new input for another grammar.

The entire sharpened grammar's least member is 29,127, with an empty
preliminary list, h=3, and tier 1. That separate minimum follows from the
same parameter procedure and is already covered by the inherited S_3 branch.

## 8. Exact density and its scope

At h=3, condition (1) permits exactly five lists: zero through four copies
of the run length two. Any run of three already has too large a multiplier;
five runs of two also exceed the budget. Their exact combined density is

\[
\sum_{t=0}^{4}2^{-3t-16}=\frac{4681}{2^{28}}.
\]

The h=3 portion beyond S_3 consists of t=3,4 and has density `9/2^28`.
The independent density computation in `sharpened_dependencies/density.py`
counts all ordered compositions for each h and retains exact rational
upper bounds for the uncomputed h-tail. At H=32 it gives approximately

\[
\begin{aligned}
\text{whole sharpened grammar: }&1.8039133003732842057\times10^{-5},\\
\text{new portion beyond }S_3\text{: }&3.4669615799120780035\times10^{-8}.
\end{aligned}
\]

These displayed decimals are rounded. Exact rational enclosures, their
proven remainder bounds, and the natural-density justification are in that
module's report and JSON. The domains are disjoint cylinders because their
first odd-run-one delimiter fixes the preceding phase list and final h.
As in cycle 5, omitted long words lie in `00`-free finite parity cylinders,
whose upper densities tend to zero. This justifies an actual natural density,
not only a formal sum of cylinder weights.

The increment beyond S_3 is the density of this newly proved part of the
wrapper domain. It is not a global estimate of unresolved Collatz inputs,
and the new grammar does not contain every success of every higher fixed
tier.

## 9. The reset-index obstruction survives

For every j>=1,

\[
n_j=(2^{6j+2}-13)/9
\]

has initial actual one-even phases of lengths 2 and h=6j-1. Its second
checkpoint is u=(3^h-1)/2, after which the next odd run has length one.
The first phase cannot be terminal because 2<3. The second fails the tail
guard because

\[
v_2(u-1)=2+v_2(3j-1)<24j-4=4h.
\]

Thus every reset-index input is outside the sharpened raw grammar as well.
The identity follows from factoring powers of 9; an odd exponent contributes
valuation 3 to `9^m-1`, and each doubling contributes one more. The bound
`v2(3j-1)<=3j-2` proves the strict inequality for every j>=1.

This remains grammar nonmembership, not divergence. The S_3-preserving
wrapper still accepts some of these inputs through its inherited branch.
No theorem covering the entire reset-index family has been obtained here.

## 10. Verification and files

Seven test groups verify the complete finite bank premise; both prefix
directions; actual phases and independent shortcut replay; exact tiers;
the terminal-five pumped-seed edge case; the whole-cylinder h=2 boundary;
original-target and altered-guard rejection; the exhaustive parameter
minimum; and reset obstructions through j=30 and at j=100.

`experiments.py` records 16 exact family instances, the complete bank words,
the original-target negative control, and the finite minimum proof data.
Reproduce from the bundle root:

```bash
python -m unittest collatz_ordinal.sharpened_families.test_families -v
python -m collatz_ordinal.sharpened_families.experiments
```

The canonical API is `phase_ladder_family(phase_lengths,h)`, returning a
`SharpenedFamily`. Its properties match the cycle-5 interface.
`check_sharpened_family` checks the strengthened theorem's guards and bank
premise; `replay_family` checks actual phases and sources;
`least_representative_above_tier` produces the finite exhaustive minimum
argument. The independent parser, compressed program checker, and rigorous
density calculation live in `sharpened_dependencies`.

The main advance is a sharp, structurally justified enlargement of the
adaptive domain with concrete new accepted inputs and exact quantified
coverage. Every target, source guard, and recursive dependency remains
explicit. Universal coverage remains unproved.
