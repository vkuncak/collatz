# How far apart can missing bits be?

[Chapter 63](../lean/book/Chapter63.html) ·
[Guide](../guide/twelve.md) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#42-common-words) ·
[Lean dependencies](../lean/twelve_verification.txt)

Use $T$ for the ordinary shortcut on integers and
$W_{b+1}=T\bmod 2^b$ for unsigned arithmetic with
wrap **before** halving. Number the positions from 0.
A bit is missing on a segment if it is zero in the
starting value, all intermediate values and the endpoint.

## A finite test at the smallest width

Fix a nonempty finite set $S$ of positions, $a=\min S$,
$B=\max S$. A word of $p$ input parities with $h$ ones
is **expanding** if $3^h>2^p$. A width admits a word if
the machine returns to its starting value after exactly
these letters. A lap may repeat a shorter one.

**Theorem.** The following are equivalent.

1. For every $K$ there is a positive integer $x$ and a
   time $t$ with $T^t(x)>Kx$ and every bit in $S$ missing.
2. There is one such example with $K=3^{2^B}$.
3. Some expanding word of length at most $2^a$ is
   admitted at every width $b+1$ for $b\in S$.
4. A cycle of $W_{a+1}$ has an expanding word admitted
   at every requested width.

In Lean see [TwelveRise](../lean/Collatz/TwelveRise.lean),
[TwelveCopy](../lean/Collatz/TwelveCopy.lean) and
[TwelveMask](../lean/Collatz/TwelveMask.lean). The main
equivalence, `Twelve.criterion`, uses no native computation,
no analytic estimate and no external convergence interval.
The threshold for item 2 is only sufficient.

**Extract a lap.** Stop at the first exact value
$y>3^{2^B}x$. There are more than $2^B$ steps since
$T(z)\le2z$. The residues modulo $2^{B+1}$ follow
the machine, as bit $B$ stays zero. Among the first
$2^B+1$ residues there is a repeat. All further
residues follow that lap, of length say $p\le2^B$.
Look at the **last** $p$ steps. The exact value $z$
at their start is smaller than $y$. By induction
$$
                  2^p(y+1)\le3^h z+3^p.
$$
Since $3^p<y$, having $2^p\ge3^h+1$ is impossible.
The two powers cannot agree. Thus the lap expands.
Every other missing bit of the exact run is missing
on the lap. By [the width comparison](widths.md),
all the corresponding widths admit the same word.

**Shorten and transfer.** Whenever two machines return
with the same word, their infinite input parity sequences
agree. At any time $i$ compare the next $p$ letters
with the initial $p$. Equality means a return of the
state by the odd-denominator congruence for a lap.
Thus every return time transfers in either direction,
even when one has used a repeated word. Cut the smallest
machine at a repeat of length at most $2^a$. Repeating
the old and new words to a common length shows that the
odd fractions agree. Every other width admits this new
rotated, shorter word. See
[TwelveTransfer](../lean/Collatz/TwelveTransfer.lean).

**Lift.** At the largest width, admission at every
lower requested width implies that all chosen positions
are missing on the lap. For any $k>0$ the low $B+1$
bits of a positive ordinary trajectory can copy $k$
full laps. This prescribes one residue modulo
$2^{B+1+kp}$ by the [finite lifting result](bit_readings.md).
Omitting the positive additions gives gain at least
$(3^h/2^p)^k$. Taking $k=K2^p$ gives at least $1+K$
for each $K\ge1$.

In fact the positions missing from the copy up to $B$
are **exactly** the positions whose corresponding widths
admit the word. Each copy can use a new start. This
does not produce one divergent ordinary trajectory.

## Testing an actual list

It suffices to enumerate cycles at the smallest width.
One simple constant-state method is to try each $r<2^a$,
stopping if the path falls below it, returns, or exceeds
$2^a$ steps. For a return, keep the odd count and the
[affine correction](widths.md) modulo $2^{B+1}$. For
each larger requested width, solve the single congruence
and replay to check the parities and return. The smaller
orbit can be replayed alongside, so no table of states
or list of letters is needed. Comparing $3^h$ and $2^p$
by literal powers may take $O(p)$ bits. The bound on
the number of machine registers does not cover that
arbitrary-precision comparison.

For example, bit 8 together with bit 63 leaves just
256 states to try. The only expanding lap at width 9
has period 14 and fails at width 64. Specifying just
bit 63 leaves $2^{63}$ candidate states. The theorem
does not by itself make that search feasible.

**[NoLean] Small enumeration.** The
[independent check](../research_directions/inverse-error-2026-12-15/check_twelve.py)
finds five cycles with overflow through width 18.
For each word, the final column gives all $b\le255$
with admission at width $b+1$.

| Smallest width tested for the lap | Period | Positions |
|---:|---:|---|
| 9 | 14 | 8 |
| 11 | 37 | 10 |
| 12 | 37 | 11 |
| 13 | 9 | 12, 106 |
| 13 | 7 | $12,25,37,\ldots,237,250$ |

Thus even beginning at a fixed small bit there can be
a choice of cycle that matters at a higher bit. The pair
12 and 106 does not follow the seven-step pattern.

## When two positions differ by twelve

**Theorem.** Suppose a lap of $W_{b+13}$ wraps and bit
$b$ is missing. Up to phase it must be the seven-step
lap with parity word $1111110$, possibly repeated.
Such a lap exists if and only if $b$ is a positive
multiple of 25.

A wrapping lap cannot reach a state below $2^b$.
The next state would be below $2^{b+1}$, hence still
below $2^b$ by the missing digit. All states would then
be too small for overflow. The three cases $b<3$
are excluded by [projection](five.md) onto terminating
machines. For $b\ge3$ retain the row
$u=\lfloor y/2^{b-3}\rfloor$. Its range is
$16\le u<32768$ with bit 3 clear. For an even input
use $\lfloor u/2\rfloor$. For an odd input use
$\lfloor3u/2\rfloor$ or $\lfloor3u/2\rfloor+1$,
reduced modulo 32768. This overestimates possible paths.

[TwelveRows](../lean/Collatz/TwelveRows.lean) labels
18 rows with seven successive phases and 14 more
with a common label requiring only odd steps. The
[compiled check](../lean/Collatz/TwelveTest.lean)
establishes the following finite facts.

* Every 29-step path touches a labelled row.
* From any such row, an edge with 23 more steps available
  forces its assigned parity and next label.

For an actual lap the second test is always applicable.
An infinite all-odd tail is impossible since the valuation
of $y+1$ would keep falling. Thus the parities repeat
six odd inputs followed by one even. Uniqueness at fixed
phase now implies return after seven steps. See
[TwelveTrace](../lean/Collatz/TwelveTrace.lean) and
[TwelveEquality](../lean/Collatz/TwelveEquality.lean).
The [known widths of this word](widths.md) give exactly
the stated positions and the converse. This classification
uses the new native check only.

## Width density for one expanding word

**Theorem.** If any two admitted widths differ by twelve
then the complete set of widths is
$$
                w\ge2,\quad w\bmod25\in\{1,13\}.
$$
Indeed the larger lap must wrap by expansion, and the
smaller width forces a missing digit. Use the equality
case and transfer. All other expanding words have
successive widths at least thirteen apart, since gaps
under twelve were [already excluded](two_missing.md).

Consequently at most two widths in every 25 consecutive
integers admit a fixed expanding word. This gives a
sharp upper density of $2/25$, attained by the seven-step
example. Without a gap of twelve the upper density is
at most $1/13$. The finite spacing and equality
statements are proved in [TwelveSupport](../lean/Collatz/TwelveSupport.lean).
The density language is the immediate counting consequence.
These bounds do not apply to the union over words.

## Classifying finite sets with that gap

**Theorem.** When $S$ contains two positions at distance
twelve, arbitrarily large exact gains missing all of $S$
are possible exactly when
$$
                S\subseteq\{b>0:b\bmod25\in\{0,12\}\}.
$$
Use the common word test and the width classification.
The same seven-step word witnesses sufficiency for all
finite subsets. One can specify any finite upper limit
and obtain precisely the displayed omissions through that
limit by copying a lap at a still larger admitted width.
See [TwelveHeight](../lean/Collatz/TwelveHeight.lean).

**Unsigned consequence.** Include bit 63, which is
automatically clear on a 64-bit lap. If two missing
positions are twelve apart, project onto the higher.
Overflow and all returns survive. Its word would force
admission of the seven-step lap at width 64, which
is impossible. Thus all gaps are at least thirteen and
any omitted usable bit is between 16 and 50. No
assumption on a maximum period is used.

## A sharp count for every number of positions

**Theorem.** For $n\ge2$, the least $B$ for which at
least $n$ positions in $0,\ldots,B$ can be missing on
exact segments of arbitrarily large relative gain is
$$
                       \lfloor25n/2\rfloor.
$$
Allowing the positions to vary with the desired gain
does not improve the answer.

Indeed, request a gain above $3^{2^B}$. Extract a
common expanding word at the chosen positions.
The second smallest position is at least 25. Otherwise
the first would lie below 13 by spacing, and we could
copy the word to contradict the [small trace test](five.md)
at gain above $2^{128}$. The third is at least 37.
Each two further entries add at least 25. Equality
is achieved by choosing $\lfloor25i/2\rfloor$ for
$1\le i\le n$. The [proof](../lean/Collatz/TwelveRank.lean)
uses three compiled checks. For the particular low 64
positions retain the stronger threshold from Chapter 62.

## Comparison with prior work

For the source of the rational phase formula and
the lifting method see [the literature comparison](widths.md)
and the [book](../lean/book/related-work.html#lit-machine).
The important inputs are [Lagarias, Theorem 2.1](https://doi.org/10.4064/aa-56-1-33-53),
[Nashida, Lemma 2.4 and Theorem 4.1](https://doi.org/10.5281/zenodo.23081448)
and the modular graphs of
[Monks et al., §6](https://arxiv.org/abs/1204.3904).
We have not found the simultaneous smallest-width test,
the equality classification or the rank formula
in these references.
