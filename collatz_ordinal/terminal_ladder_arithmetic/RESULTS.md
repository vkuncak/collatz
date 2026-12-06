# Cycle 7: independent arithmetic review, a new least input, and the reset obstruction

This module independently checks the root's generalized terminal-ladder
construction using flat parity words, while the root builds compressed
proof programs. It also proves finite parameter bounds for exhaustive
minimum calculations and gives a fresh obstruction for the entire reset-index
family. All preceding files remain unchanged.

The generalized grammar has **least member 303**. Its least member outside
the inherited level-three selector, and also the least new public acceptance
over cycle 6, is **305,147**, with exact original hierarchy tier four.
These are finite parameter proofs, not scans of positive Collatz inputs.

## 1. Generalized word and exact cutoff

Take any finite list a_i>=2, a final odd run h>=3, and a tail length q>=4:

\[
W=\left(\prod_{i=1}^{t}1^{a_i}0\right)1^h0(10)^q.
\tag{1}
\]

The relation q=2h and the earlier amplitude bound are removed. Define

\[
s=\sum_i a_i+h,\qquad m=t+1,\qquad L=s+m,\qquad K=L+2q.
\]

Here L includes **all** one-even phases, including the final h phase. The
complete word has affine endpoint

\[
F_W(n)=\frac{3^{s+q}n+b}{2^K},\qquad b>0.
\]

Put delta=2^K-3^(s+q). A positive input cannot descend if delta<=0. If
delta>0, the exact cutoff is

\[
N=\max\left(2,\left\lfloor\frac b\delta\right\rfloor+1\right).
\tag{2}
\]

The accepted class is the word's exact parity residue modulo 2^K, restricted
to n>=N. Every such input satisfies delta*n-b>0, so the endpoint is strictly
below its **original** n. This is a full endpoint test; contracting slope
alone is not treated as sufficient for an arbitrary input.

`flat_family` derives b, the residue, the cutoff, and the least eligible
representative directly from the expanded word and the earlier affine
checker. The root's independent compressed constructor agrees on every
certificate field in the test cases. Changing the offset or the residue is
detected by independent recomputation.

## 2. Actual guards and recursive source dependencies

Every displayed run is followed by a zero and then another odd bit.
Therefore its odd-run length is exactly the listed value and its following
maximal even run has exactly one step. The phase action

\[
F_a(x)=\frac{3^a x+3^a-2^a}{2^{a+1}},\qquad a\ge2,
\]

strictly increases positive x. All preceding checkpoints and the internal
odd steps therefore remain above their respective starts.

At the terminal tail entry u, its parity guard is

\[
u=1+4^q c,\qquad c\in\mathbb Z_{>0}.
\tag{3}
\]

For a remaining tail length r>0, the known source gives

\[
1+4^r c\longmapsto1+4^{r-1}(3c).
\tag{4}
\]

The source starts at least at 5, respects its 1 mod 4 residue, and strictly
decreases its own checkpoint. Its dependency parameter r decreases by one,
independently of the increasing coefficient or its valuation. The full
endpoint is

\[
z=1+3^q c<n.
\tag{5}
\]

Individual source descents need not yet close the original target. In the
new minimum example below, the first four source endpoints are still above
the original input, and the fifth finally crosses it.

### Heredity uses the actual endpoint, not a discarded amplitude bound

Let x>n be the child after the first expanding phase. The remaining suffix
has the same endpoint z. Hence

\[
z<n<x.
\]

Its affine slope contracts, since deleting an expanding phase reduces the
full slope. Its actual child input is above its own exact cutoff, because
its endpoint is strictly below x. Its residue guard is inherited from the
actual word. Thus every source requested in the suffix induction has its
own cutoff and actual parity guard established. No recursive certificate
is assumed to exist without that argument.

## 3. Exact minimum hierarchy tier still equals t+1

The complete cycle-6 base exclusion remains valid for (1):

- The word avoids `00` and contains `10101010` because q>=4. The complete
  frozen-bank audit excludes both shorter and longer bank prefixes.
- At preliminary phases, the next odd run is at least two. This excludes
  the interrupted and pullback patterns requiring a run of one, and the
  `1100` pullback is incompatible with the actual one-even child.
- At the terminal phase, one following `10` source has expanding slope
  `3^(h+1)/2^(h+3)>1`; neither a direct accepted one-source pattern nor
  S_0's one-phase alternative can close that phase's original target.
- The old pumped seed remains excluded. In particular terminal h=5 gives
  `1111101010`, whereas that seed requires `1111101011`.

These exclusions depend on h>=3 and q>=4, not on q=2h or an amplitude bound.
Consequently S_0 rejects every member of (1).

Induction on t proves failure through tier t: inheritance fails, and the
first phase requests an insufficient tier for the suffix of length t-1.
For success at tier t+1, the suffix is accepted at tier t by the hereditary
actual-endpoint argument above. If its endpoint has not crossed the parent's
target, it is a proper `10` tail checkpoint. The known source continues to
apply, and (5) guarantees crossing by the end of the guarded word.

The successful result is a prefix of (1). Source calls have strictly smaller
tiers, and continuing drains lower the current checkpoint. The underlying
totality argument is independent of Collatz coverage. Exact minimum tiers
refer to the unchanged frozen hierarchy, not arbitrary other proof methods.

## 4. Independent finite parser bounds

Equation (5), with c>=1, immediately gives

\[
n>3^q.
\tag{6}
\]

Let lambda_a=3^a/2^(a+1). The product of all phase multipliers is Lambda,
and full contraction gives Lambda<(4/3)^q. The identity

\[
\lambda_a^3=3^{a-2}(9/8)^{a+1}\ge(9/8)^{a+1}
\]

therefore implies

\[
(9/8)^L\le\Lambda^3<(4/3)^{3q}.
\]

The exact integer comparison

\[
3^{12}=531441>524288=2^{19}
\]

is equivalent to `(9/8)^5>(4/3)^2`. Raising the preceding inequalities
to integer powers yields

\[
2L<15q.
\tag{7}
\]

Let B=bit_length(n), so n<2^B. Combining (6) with the same integer comparison
gives

\[
2^{19q}<3^{12q}<2^{12B},\qquad19q<12B.
\]

Since K=L+2q, we conclude

\[
\boxed{L<5B,\qquad K<6B.}
\tag{8}
\]

The phase parser can check its consumed length, including a candidate final
phase, against 5B. Every continuing edge consumes at least three bits of
that retained initial-input budget. Hence it terminates independently for
every input and cannot reject an admitted grammar input merely because of
the budget. The total represented word of an accepted input has fewer than
6B shortcut steps.

### Why reading the maximal tail is complete

At the first odd-run-one delimiter, the maximum compatible number of `10`
pairs is

\[
q_{\max}=\left\lfloor\frac{v_2(u-1)}2\right\rfloor.
\]

All compatible endpoints `1+(3/4)^r(u-1)` decrease as r increases. If any
admissible r>=4 closes the original target, q_max also closes it. If the
maximal tail does not close, none of its shorter prefixes can do so. A later
phase cannot supply an alternative parse of this grammar: the first
odd-run-one delimiter has already ended the allowed preliminary list.
Thus maximal-tail recognition is complete for the union of the exact-cutoff
classes (1), while returning explicit gaps elsewhere.

## 5. Exhaustive minima by parameters, without an input scan

At a fixed q, (7) supplies the finite bound

\[
L\le\left\lfloor\frac{15q-1}{2}\right\rfloor.
\]

`parameter_lists(q,r)` enumerates every contracting phase list and terminal
h with at least r preliminary phases. It uses only this finite bound and
exact slope comparisons. Increasing h or appending a preliminary phase
increases the multiplier. Failure is therefore hereditary under extending
a list, and the pruning cannot lose a contracting candidate.

An initial finite witness exists without an orbit assumption. Choose r
preliminary runs of two and h=3; some q<=2s contracts because

\[
\Lambda(3/4)^{2s}=2^{-m}(27/32)^s<1.
\]

Its exact cutoff class has a computable least representative. Once a witness
M is known, (6) excludes every q with 3^q>=M from improving it. This makes
the entire minimum computation independently finite.

### Least member of the whole raw grammar

All 33 contracting parameter classes with q=4 or 5 are checked. The least is

\[
\boxed{303},\qquad \mathbf a=(),\quad h=4,\quad q=4.
\]

Its tail entry is 769 and its full endpoint is 244. It has exact hierarchy
tier one. For q>=6, (6) gives n>729, excluding every smaller competitor.

### Least member outside S_3 and least new public acceptance over cycle 6

The exact-tier theorem says that members outside S_3 have at least three
preliminary phases. Exhaustive parameter counts are:

| q | Contracting parameter classes with t>=3 |
|---:|---:|
| 4 | 3 |
| 5 | 14 |
| 6 | 40 |
| 7 | 105 |
| 8 | 295 |
| 9 | 755 |
| 10 | 1,855 |
| 11 | 4,515 |
| **Total** | **7,582** |

The least exact eligible representative is

\[
\boxed{305\,147},\qquad
\mathbf a=(2,2,2),\quad h=4,\quad q=5.
\tag{9}
\]

Its exact cutoff is 18, its full word has 24 steps, and its exact hierarchy
tier is four. The actual phase endpoints are

\[
305147\to343291\to386203\to434479\to1099777.
\]

The five `10` source endpoints are

\[
824833,\quad618625,\quad463969,\quad347977,\quad260983.
\]

The first four exceed the original 305147. The fifth closes it. The actual
maximal tail has exactly five pairs, so the cycle-6 requirement q=2h=8
fails. The input is therefore outside both S_3 and the cycle-6 raw grammar,
and the new public selector accepts it.

For q>=12, (6) gives n>531441>305147. Together with the 7,582 exact class
checks, this proves minimality over the entire new grammar outside S_3.
Since this minimum itself is absent from the previous public selector,
it is also the least **new public acceptance over cycle 6**. It is not the
least general gap of S_3 or a minimum for arbitrary Collatz proof methods.

An independent reviewer counted the same parameter sets by ordered
compositions rather than the implemented list traversal, obtaining all
eight counts above. No positive-input interval or Collatz orbit search
is used to establish the minimum.

## 6. Fresh uniform obstruction for the reset-index family

Removing q=2h does not settle the reset family

\[
n_j=\frac{2^{6j+2}-13}{9},\qquad j\ge1.
\]

Its first actual phase has odd-run length two and gives `2^(6j-1)-1`.
The next phase has h=6j-1 odd steps and one even step, giving

\[
u=\frac{3^{6j-1}-1}{2}.
\]

Its first alternating tail has maximal length

\[
q_{\max}=\left\lfloor\frac{2+v_2(3j-1)}2\right\rfloor.
\tag{10}
\]

The valuation identity follows by factoring `9^m-1`: an odd exponent has
valuation 3, and every doubling adds exactly one. The simple bound
`v2(3j-1)<=3j-2` gives q_max<=2j. Also

\[
u-1>3^{6j-2}.
\]

Even the maximal compatible tail therefore has endpoint

\[
\begin{aligned}
z&=1+(3/4)^{q_{\max}}(u-1)\\
&>(3/4)^{2j}3^{6j-2}
=\frac19\left(\frac{6561}{16}\right)^j
>\frac49\,64^j
>n_j.
\end{aligned}
\tag{11}
\]

The penultimate inequality uses `6561/1024>4`. Every shorter compatible
tail ends higher still. Longer tails fail the actual valuation guard. Thus
**no terminal tail at this delimiter closes the original target**, not
merely the old tail of length 2h.

The obstruction is nonvacuous even when q_max>=4. For

\[
j_m=(2^{2m+1}+1)/3,
\]

the actual maximal tail length is m+1. It is therefore unbounded, yet (11)
still proves failure uniformly. Recorded examples j=43,171,683 have
maximal lengths 4,5,6. Lowering the required minimum q alone cannot remove
this obstruction.

These are raw grammar gaps. The inherited selector can still certify some
reset inputs through other proofs; no divergent-orbit claim is made.

## 7. Independent density review and scope

Different q values for one fixed phase list and terminal h give nested
cylinders. They must not be added as disjoint density contributions. The
root's density module correctly groups them by the first contracting tail
q_0. For each group, the accepted set differs from that canonical cylinder
only below a finite exact cutoff.

There is a separate uniform argument for the infinitely many cutoffs:
short canonical words have only finitely many exceptions in total, while
every remaining exception belongs to a long `00`-free parity prefix. The
upper densities of those finite prefix covers tend to zero. This proves
that the union of cutoff exceptions has natural density zero; it does not
prove that the exception set is finite, empty, or otherwise resolved.

I independently reviewed the canonical nesting proof, composition count,
generating-function tail, directed decimal rounding, and subtraction of the
nested increments outside S_3. No defect was found. The detailed formulas
and exact rational enclosures are in `../terminal_ladders/DENSITY.md` and
its JSON, rather than duplicated here.

## 8. Verification and reproduction

Seven test groups check flat/compressed equality; exact strict cutoffs;
actual guards and independent shortcut replay; maximal-tail recognition;
the parser's 5B/6B bounds; exact hierarchy tiers; independent composition
counts for the parameter enumeration; both global grammar minima; old
selector exclusion of the new minimum; and the reset obstruction, including
unbounded-tail regression examples.

`experiments.py` records seven family examples, both minimum calculations,
all per-q counts, and exact reset witnesses. Reproduce from the bundle root:

```bash
python -m unittest collatz_ordinal.terminal_ladder_arithmetic.test_arithmetic -v
python -m collatz_ordinal.terminal_ladder_arithmetic.experiments
```

The principal independent APIs are `flat_family`, `replay_family`,
`parameter_lists`, `least_member_outside_tier`, and `reset_obstruction`.
The root retains ownership of the compressed implementation and public
selector in `terminal_ladders`.

The generalized grammar supplies a larger independently recognized domain,
exact new minima, and a sharper statement of the remaining reset obstacle.
Universal coverage and a globally sufficient independently total tier
function remain unproved.
