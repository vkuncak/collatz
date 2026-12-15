# How long can 64 bits look high?

[Unsigned loop](../lean/book/Chapter01A.html) ·
[Exact orbits](../lean/book/Chapter53.html) ·
[Guide](../guide/high_band.md) ·
[Lean dependencies](../lean/band_verification.txt) ·
[Experiments](../research_directions/inverse-error-2026-12-15/README.md#35-the-upper-interval)

Put $H=2^{61}$, $L=2^{63}$ and $I=[H,L)$. Time zero
is included. Consider a maximal initial run of values in $I$.
Its length in **values** is the time of the first exit in
**steps**. Which values do we test?

| Test at time $i$ | Longest run | All starts attaining it |
|---|---:|---|
| $T^i x\in I$ | 82 | $7770996043100124786$ |
| $W_{64}^i x\in I$ | 95 | $5140273982168969631$ |
| $(T^i x\bmod 2^{64})\in I$ | 95 | One class modulo $2^{158}$ |

Here $T$ is the exact shortcut and $W_{64}(x)=T(x)\bmod L$
represents a numerator that wraps **before** division.
The second row is a finite computation. The third row
is a statement for all positive integers, however large.
The third and first conditions can differ already at time zero.

## Two unsigned records

Among the $3\cdot 2^{61}$ initial words in $I$ there are
different records for a strict drop and for leaving $I$.

| First time | Maximum | Unique start | Value then |
|---|---:|---:|---:|
| $W_{64}^t(x)<x$ | 87 | 2307338723196512327 | 1246121830103419427 |
| $W_{64}^t(x)<H$ | 95 | 5140273982168969631 | 2182390315691303666 |

The second start drops already at step 2. Its five wraps
are on steps 2, 17, 42, 45 and 83. A cyclic orbit avoiding
0 and 1 could still return to the high interval.

An arbitrary word maps below $L$ on the first step.
The resulting deadline of **96** to visit $[0,H)$ is
sharp, as doubling the 95-step witness shows.
Every 96 consecutive outputs have such a visit.
[BandRecords](../lean/Collatz/BandRecords.lean) checks
both witnesses in the kernel. [BandSharp](../lean/Collatz/BandSharp.lean)
adds the one compiled [table equality](../lean/Collatz/BandNative.lean)
for the universal deadlines and uniqueness.

## One ternary digit backwards

Two consecutive even steps from $I$ give a value below
$L/4=H$. An overflow from $I$ also cannot be followed
by an even step without leaving $I$, since its result
is below $L/2$. Thus successive **odd** states $x,y$
within the high run satisfy just three equations.

| Equation | $y\bmod3$ | Predecessor given $u=\lfloor y/3\rfloor$ | Extra restriction |
|---|---:|---|---|
| $2y=3x+1$ | 2 | $2u+1$ | |
| $4y=3x+1$ | 1 | $4u+1$ | $y<L/2$ |
| $2y+2L=3x+1$ | 0 | $(2L-1)/3+2u$ | $y<L/2$ |

The key fact is $2L=2^{64}\equiv1\bmod 3$. An odd state
has **at most one** preceding odd state inside the run.
One must still check $H\le x<L$. The simplicity of
the inverse depends on the band and on the even word
width. For an odd width the wrap and the second row
instead give the same residue. See
[BandArrow](../lean/Collatz/BandArrow.lean).

## A binary progression meets a ternary table

To prove the strict deadlines and uniqueness at once,
test for a drop through step 86 and an exit through step 94,
exempting only the respective proposed record holder.
Both exemptions are verified separately. If a test failed,
an odd start would remain high through time 86. An even
start drops at once, so it would remain high through
time 94. In either case the **first odd state** has
at least 86 more high steps. The 26th odd state $z$
has at least 36. This is the meeting point.

1. **Before $z$.** Enumerate 25 odd-to-odd transitions,
   pruning by intervals with outward rounding on the grid
   $U=2^{23}$. Indeed $Ua\le x<Ub$ implies
   $3Ua\le3x+1<3Ub$. Apply the three formulas above
   and intersect with their allowed ranges. The table
   can include spurious paths.
2. **One key per word.** Put $D=2^{33}$, $P=3^{25}$.
   After $i$ transitions from the first odd state, the
   current value divided by $D$ modulo $3^i$ is determined.
   Start at zero modulo 1. Multiplying by three buys
   another digit, and dividing by two or four is invertible.
   Use a representative modulo the fixed $P$ throughout.
   The last step gives $zD^{-1}\bmod P$. Store these keys
   in buckets of width $3^{12}$.
3. **After $z$.** Independently split all odd states
   of $I$ into groups by the next 33 machine steps.
   If sources $x+d j$ currently have images $y+p j$,
   split $j=2k$ or $2k+1$. Each part now has fixed
   parity. Before reducing, its next images have the
   form $f+qk$, for $q=p$ or $3p$. Retain the two
   intervals $[H,L)$ and $[L+H,2L)$, subtracting $L$
   on the latter. The input spacing doubles each step.
4. **Combine.** The remaining progressions are $x+Dk$,
   $0\le k<n$. They visit consecutive keys
   $(xD^{-1}+k)\bmod P$. As $Dk<L$, the index
   $k<2^{30}<P$ is uniquely recovered from a matching
   key. Check three more steps. If still high, recover
   25 odd predecessors or reject an impossible inverse.
   Test the oldest odd input, and also twice that input
   when it belongs to $I$.

A missed start must therefore cause a failed test.
The proof is in [BandCover](../lean/Collatz/BandCover.lean),
[BandJoin](../lean/Collatz/BandJoin.lean),
[BandBranch](../lean/Collatz/BandBranch.lean) and
[BandTrace](../lean/Collatz/BandTrace.lean).
The [compiled algorithm](../lean/BandScan.lean) needs
no table indexed by a 64-bit input. The small search
is specific to **remaining high**, not an algorithm
with the same cost for general termination.

## The least possible failure

If there is a nonterminating word, take the least $x$.
It can be transient. Every state on its trajectory is
at least $x$ by minimality. The unsigned visit gives $x<H$.
The earlier [exact height bound](machine_words.md#which-64-bit-paths-are-still-possible)
gives $2^{32}<x$. Even numbers and $1\bmod4$ drop within
two steps. Finally $4x<L$, so the
[inverse table](inverse_sieve.md) fits with four odd steps.
Its zero entries give the last three restrictions below.

$$
 x\equiv3\bmod4,\qquad x\not\equiv2\bmod3,\qquad
 x\not\equiv4\bmod9,\qquad x\not\equiv10\bmod81 .
$$

This leaves 44 classes modulo 324.
[BandLeast](../lean/Collatz/BandLeast.lean) proves
that termination restricted to these candidates in the
open interval is equivalent to full 64-bit termination.
The other direction is immediate by inclusion.
Counting the eligible representatives gives
313,139,173,507,481,398 candidates, about 1.70 percent
of all words. The count is an ordinary arithmetic consequence.
The restrictions on the least failure need not hold at
every point of a putative cycle.

**Open question.** Does the unsigned 64-bit loop stop
on every input? Neither the high visit nor the earlier
period search settles this.

## An exact theorem for three bits

Set $d(x)=\lfloor x/2^{61}\rfloor\bmod8$. This reads
positions 63, 62 and 61 in that order. A good reading
is 001, 010 or 011, exactly the condition
$x\bmod 2^{64}\in I$. In particular bit 63 is zero.
As long as the readings stay good, the low 64 bits
therefore follow $W_{64}$, by
[the shadow theorem](bit_readings.md#machine-paths).

Consequently every block of 96 consecutive values
of **any exact orbit** contains a reading 0 or at
least 4. A run of 95 good values starts at $x$ exactly
when

$$
 x\equiv
 231353415273427061509801283936516643666511344031
 \pmod {2^{158}} .
$$

Indeed the machine start is forced by the uniqueness
result, and lifting 94 transitions fixes $64+94$ bits.
The [Lean proof](../lean/Collatz/BandClass.lean) checks
the representative in the kernel. There is no condition
on the bits of $x$ above these 158. Thus the set of
maximizers has natural density $2^{-158}$. This counts
starting integers, with no randomness assumption on a
single orbit.

## An exact theorem for the actual values

The same interval with no projection gives a different
search. Each progression has only the first piece to keep.
At a singleton follow its remaining exact trajectory.
[BandStay](../lean/Collatz/BandStay.lean) proves that
a successful test covers every possible survivor.
[BandExact](../lean/Collatz/BandExact.lean) uses an
[independent compiled equality](../lean/Collatz/BandExactNative.lean)
and a kernel check of the exceptional start. The only
trajectory staying through time 81 starts at
7770996043100124786. Its time-82 value is
10382986486989656135, above the upper boundary.
No information about what happens later is needed.

## Literature and scope

[Laarhoven and de Weger, Theorem 2.1](https://arxiv.org/abs/1209.3495)
identify the full graph modulo $2^{64}$ with a binary
de Bruijn graph. [Monks et al., §6, Proposition 6.2](https://arxiv.org/abs/1204.3904)
delete vertices and analyze the remaining cycles to
obtain sufficient sets. Here we retain only $I$. As
it lies in the lower half, there is at most one remaining
successor at each vertex. Our certificate determines the
longest path and its unique first vertex in this induced
subgraph. The 95 vertices give 94 edges.
[Nashida, Lemma 2.4(1)](https://doi.org/10.5281/zenodo.23081448)
gives the general path-to-class principle. The specific
longest path, extremal class, two-sided search and exact
comparison are the results of this investigation.

In addition to the [unsigned literature search](machine_words.md#literature-and-the-choice-of-representatives),
we checked OpenAlex and DataCite for Collatz work on forbidden
patterns, digits, bit positions, residence times, strong
sufficiency and de Bruijn graphs. We did not locate an earlier
statement of these particular records. Index coverage is
incomplete and we make no priority claim.
