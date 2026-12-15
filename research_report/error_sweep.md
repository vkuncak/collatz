# The exact worst inverse error through time 8,192

[Chapter 28](../lean/book/Chapter28.html) ·
[Guide](../guide/error_sweep.md) ·
[Checks and log](../research_directions/inverse-error-2026-12-15/README.md)

Use the [inverse estimate](fall_charges.md) for the shortcut
map. Of all visits to $y$ by time $n$, including the empty visit,
let $a$ be the least start and $p$ the largest multiplier. Put
$$
  E_n(y)=\lfloor y/p\rfloor-a,\qquad F_n=\max_{y\ge0}E_n(y).
$$
Write $g_n$ for the first $n$ greedy steps. Take a fall whenever
the multiplier will stay at least one, otherwise rise. Set
$w_0$ empty and $w_{n+1}=g_n1$. For any word $u$ write $h(u)$
for its number of rises, $M(u)=3^{h(u)}/2^{|u|}$, and
$A(u)=C(u)/3^{h(u)}$ so the endpoint is $M(u)(x+A(u))$.

## Exact values on an interval

**Theorem (Lean with native checks).** For every $0\le n\le8192$,
both $g_n$ and $w_n$ win against all rivals at their targets.
We have $F_n=\lfloor A(w_n)\rfloor$, attained at arbitrarily
large targets for each $n$. In particular $F_{8192}=1243$.

For the first assertion combine `wins8192` and `checked_order`.
For the second, [OrderNative](../lean/Collatz/OrderNative.lean)
gives `maximum_range` with three native checks. The fourth computes
the last displayed value (`maximum8192`). See the [axioms](../lean/order_verification.txt).
No external coverage assumption is needed. The proof of
[$F_{51}=8$](fall_charges.md#an-exact-maximum-at-51-steps)
uses only kernel reduction for its computations.
The same applies to [the example at 19](../lean/Collatz/BracketTime.lean)
(`two_or_three`), where the last rise increases the tag from
two to three. The proof below
explains how to avoid a separate inverse search at each deadline.

## Choose the shortest rival

**Lemma (Lean).** Suppose a word $w$ loses at $y$ to a visit
by its deadline. There is a winning rival $v$ with no more
rises than $w$, and every shorter visit to $y$ has multiplier
strictly less than $M(w)$. In particular, if $v$ is nonempty,
$$
 1\le M(v)/M(w)<3/2 .
$$

Use the [word test](multiplier_order.md) with ties broken by
the smaller start. A rival with too many rises can discard a
prefix to tie the rise count in strictly less time. Replace
any such rival by a winning one in no more steps and with
no more rises. Now minimize the length. A shorter visit tying
the multiplier is impossible by uniqueness of the powers of
two and three. Deleting the first step costs a factor of at
most $3/2$. See [ShortRival](../lean/Collatz/ShortRival.lean)
(`short_rival` and `ShortRival.window`).

## Align at the first loss

**Lemma (Lean).** At the first failure of either rule the
word ends in a rise. A shortest rival as above is strictly
shorter, ends in two falls, and has exactly one extra rise
relative to the equally long suffix. After taking one or more
aligned steps it never again has more remaining rises.

Every positive length greedy prefix has multiplier strictly
between one and three. A greedy fall follows a rise, so its
target is 1 modulo 3 and has just one predecessor. A first
loss there would persist on cancelling this common last step.
Thus it suffices to consider $w=g_{n-1}1$. Its multiplier is
strictly above one. A shortest winning rival $v$ must therefore
be nonempty. Its last bit differs by cancellation. Its input
to the last fall is $2y$, which is 1 modulo 3. This forces
a preceding fall, since a single fall could never win.
At equal length the rise cap forces a tie, and a smaller
source would require greater cost $A$, contradicting
[the order theorem](fall_charges.md). See
[LowStrip](../lean/Collatz/LowStrip.lean) and `final_falls` in
[ShortRival](../lean/Collatz/ShortRival.lean).

Write $w=Pu$ with $|u|=|v|=s$ and $d=|P|>0$. Then
$$
 1\le \frac{3^{h(v)-h(u)}}{M(P)}<3/2,\qquad 1<M(P)<3.
$$
This forces $h(v)=h(u)+1$ and $M(P)>2$. In particular $P$
ends in a rise. At any later proper cut, delete the same
number of letters from $u,v$. If the remaining rival had
even one extra rise it would alone beat $w$, since the
new prefix still has multiplier below three. This is
`ShortRival.interior`. The first aligned pair must be 01.

## A small list per cut

**Lemma (Lean).** If $X,Z$ are the inputs at the cut on the
original and rival paths, then
$$
 c=X-3Z=3A(v)-A(u),\quad |c|\le s,\quad c\equiv2\pmod3 .
$$
The identity is subtraction of the endpoint equations.
The preceding rise gives the residue. Every prefix of
$v$ has multiplier at least one, so $3A(v)\le h(v)$.
On $u$ we enter with multiplier below three, so $A(u)\le h(u)$.
See [CutLabels](../lean/Collatz/CutLabels.lean).

After the first pair and until the end we can use a
nonnegative surplus $k$ of remaining rises on our side.
For the current pair of inputs, again denoted by $X,Z$, put
$b=Z-3^k X$. For bits $i,j$ on the two paths, the updates are
$$
 j=i\mathbin{\mathrm{xor}}(b\bmod2),\qquad k'=k+j-i,\qquad
 2b'=3^j b+j-3^{k'}i.
$$
The first and last equations follow by subtraction modulo
two and after one step respectively. We must reach $k=b=1$
just before the last step. Since $b\le0$ implies $b'\le0$,
it is safe to drop nonpositive differences. Immediately
after 01 we have $k=0$ and $b=(1-c)/2=3j_0+1$ with
$0\le6j_0\le s-1$.

## The check for all deadlines

**Theorem (Lean).** If `checkOrder N` succeeds, $g_n$ and
$w_n$ win at all deadlines $n\le N+1$.
Try each fall of $g_N$ as the first aligned bit. With
$m$ remaining ordinary letters one need only try
$0\le6j_0\le m+1$. After each prefix of these letters,
including the empty one, test $k=b=1$ **before** advancing.
A first loss by $N+1$ would be detected. The algorithm may
try unrealizable differences, so a flag would need inspection.
See [GapStep](../lean/Collatz/GapStep.lean) and
[AllCuts](../lean/Collatz/AllCuts.lean).

## Small starts and the exponent bracket

**Theorem (Lean).** For $K\ge N+1$, checking the exponent
bracket, the starts $x<K$ and `checkOrder N` suffices for
the asserted formula through $N+1$. Apply the
[return criterion](fall_charges.md#an-exact-maximum-at-51-steps)
at each $1\le i\le N+1$. Only the largest $j$ with $3^j<2^i$
needs a test. Every smaller exponent gives $3^h<2^i/3$
and the required inequality follows from $K\ge i$.
[BracketTime](../lean/Collatz/BracketTime.lean) proves
`checked_max`. Use $N=8191$ and $K=2025395$.

## Independent computation and comparison

**Reproduction outside Lean.** Run [verify.mjs](../research_directions/inverse-error-2026-12-15/verify.mjs)
with Node.js. The [recorded output](../research_directions/inverse-error-2026-12-15/verify.txt)
uses a wider range of labels. Instead of imposing the interior
surplus test, maintain the signed gap $D$ of rival minus
original remaining rises and
$$
 c=3^{\max(-D,0)}X-3^{\max(D,0)}Z.
$$
Start at $D=1$ with every allowed label of either sign.
The next gap is $D'=D+i-j$ where $i,j$ disagree exactly when
$c$ is odd. If $D,D'\ge0$ use $2c'=3^ic+i-3^{D'}j$.
Otherwise $D,D'\le0$ and $2c'=3^jc+3^{-D'}i-j$.
Test for the two possible final pairs at each position, and
discard any rival prefix violating the ballot constraint.
No candidate remains at the last step in 36,426,029 transitions
from 8,255,247 labels. Separate comparisons use direct pairs,
actual starting numbers through 64 steps and all targets in the
[first period](target_shifts.md) through 11 steps.

The second check also uses a different start cutoff.
At a **first** contraction with $j$ rises in $i$ steps the
earlier multipliers give $A\le j/3$. An endpoint still above
the start would require
$$
 x<\frac{j3^j}{3(2^i-3^j)}.
$$
At fixed $i$ this increases with $j$ below contraction.
The largest integer part through this range is 2,306,635 at
$i=7863$. The script checks every positive start up to this
cutoff. Only $x=1$ gives equality at the first contraction.
Zero stays at zero.

[Manuscript 187, §6](https://rstation.ai/problems/collatz/papers/187/v1)
uses aligned visits to estimate saved steps. Our
[earlier estimate](late_rivals.md) controls the probability
of a late loss by fixing the two counts and an offset.
Here a shortest rival, together with the prefix multiplier
range, reduces the question at a prescribed word to two
integers. The [first-drop literature](fall_charges.md#the-connection-to-first-drops)
supplies much longer ranges for an upper bound under explicit
inputs. Attainment also needs the rival comparison.

**Open question** Does $w_n$ always win? Neither the proof
for a finite range nor the estimates under a random choice of
bits settle this for the infinite sequence of greedy prefixes.
