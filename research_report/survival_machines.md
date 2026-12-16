# How much storage does one survival bit require?

[Chapter 76](../lean/book/Chapter76.html) · [Guide](../guide/binary_transducers.md) ·
[Experiments](../research_directions/binary-transducers-2026-12-16/README.md) ·
[Circuits](../research_directions/binary-transducers-2026-12-16/hardware/README.md)

Fix $k>0$. The exact shortcut $T$ runs through 1. For $X\ge 2^k$
we want to answer
$$
           T^i(X)\ge X\quad\text{for every }1\le i\le k.
$$
A later recovery cannot undo a drop. By the
[endpoint comparison](height_automata.md), applied at each $i$,
this is equivalent to $3^{h_i}\ge 2^i$ throughout, where $h_i$
counts the odd inputs to the first $i$ steps. Call this last
property **survival**. It makes sense on any bit string or
sequence of parities. At smaller starts survival still rules out
a drop, but its failure alone need not imply an actual drop.

| Input and output for one deadline | Storage for one pass |
|---|---|
| Given the parities, decide survival | $\Theta(\log(k+1))$ bits |
| Given ordinary low bits, decide survival | $\Theta(k)$ bits |
| All low bits supplied to a combinational circuit | No internal registers, at least $k-1$ relevant inputs |

The first two statements allow an external clock and arbitrary
logic. The last concerns an input interface and puts no limit
on gate count or delay. We give gate counts separately below.

## The last possible failure

**Theorem 1.** Let $H$ and $s$ be specified by
$$
    3^H<2^k\le3^{H+1},\qquad 2^{s-1}\le3^H<2^s.
$$
Then $s=k$ or $s=k-1$. Survival through $s$ is equivalent to
survival through $k$. Each one of the first $s$ input bits can
change the answer with all other bits fixed.

Indeed $2^{s-1}<2^k\le3^{H+1}<2^{s+2}$. A surviving prefix
of length $s$ already has $H+1$ or more rises, enough for the
entire deadline. A first failure at $s$ is possible with $H$
initial rises followed by falls. To see why *every* earlier
wire can matter too, use the state theorem below.

This turns the [possible first dates](../lean/book/Chapter49.html)
into a circuit simplification. For $k=6$, only five bits are
needed. The question of a drop **at** step six can still require
all six, by [the endpoint result](squaring_circuits.md).

## Exact states on ordinary low bits

**Theorem 2.** After $d\le k$ bits with value $x<2^d$, write
$h=h_d(x)$ and $c=T^d(x)$. The exact equivalence for suffixes
of length $k-d$ is equality of the following labels.

1. Reject if the prefix has already failed.
2. Accept every suffix if the prefix survives and $3^h\ge2^k$.
3. In all other cases keep $(h,c\bmod 2^{s-d})$.

The relevant instance of the actual problem can be restricted to
$X=2^k+x+2^d u$, $0\le u<2^{k-d}$. The same labels work if
arbitrary further high digits are allowed.

**Proof.** For a surviving prefix, the current value based on a
high part $v$ is $3^h v+c$. All further rise patterns of the
remaining length are possible. The number of successful suffixes
determines $h$ unless all suffixes work, by
[Chapter 75](continuation_counts.md). With $h$ fixed in case 3,
$d<s$ and only the low $s-d$ bits of $c$ can affect the rest.

If the tests agree for two carries then the carry difference is
a period of the test on current values. Indeed $3^h$ is invertible
modulo $2^{s-d}$, so the common high part visits all residues.
A period nonzero modulo this power of two could be doubled
repeatedly to give an odd multiple of $2^{s-d-1}$. Take a
continuation with $H-h$ rises first, then falls through step $s-1$.
It fits because $3^{h+s-d}\ge2^s>3^H$ and survives because
$2^{s-1}\le3^H$. Adding the proposed period flips exactly
the last relevant parity, changing the decision at $s$.
This proves necessity.

At a waiting prefix the two children always differ. The child
taking a rise survives. The other has too few rises to force
acceptance. If both are still waiting they have different $h$.
So some **common** higher suffix distinguishes the children.
For any $d<s$, take $\min(d,H)$ rises first, then falls. This
yields a waiting prefix, proving the input dependence in Theorem 1.

For supplied parities the carry disappears. At layer $d$ the
possible waiting counts run from $\lceil d\log_3 2\rceil$ through
$\min(d,H)$, if this interval is nonempty. They all occur by
putting rises first. At $d=H$ their number is linear in $k$.
Thus a logarithmic number of bits is necessary and sufficient.
The [quadratic number of count labels](continuation_counts.md)
concerns a different experiment with fixed remaining time
and arbitrary earlier lengths.

[StreamDecision](../lean/Collatz/StreamDecision.lean) proves the
equivalence. [StreamWires](../lean/Collatz/StreamWires.lean)
proves the stronger branch statement. The
[Mathlib corollaries](../lean-mathlib/CollatzAnalysis/StreamApply.lean)
give unconditional results about actual drops using the verified
gap between powers. The argument uses the classical parity coding
and prefix restriction of [Terras](https://doi.org/10.4064/aa-30-3-241-252).
We use these to distinguish individual futures, going beyond a
count of paths. We make no general priority claim.

## Smallest difference of two increments

**Theorem 3.** Fix $L\ge1$. Among $q/p$ with $1\le p\le L$,
$q\ge0$ and $3^q<2^p$, take the largest, choosing least $p$ on ties.
Start at zero, add $p-q$ for each rise and subtract $q$ for each
fall. Accept if the score stays strictly positive after every step
through $L$. This works and minimizes $p$ in this family of tests,
even when we ask for just the final Boolean answer at length $L$.

For $0<t\le L$, the score $ph-qt$ is positive iff $3^h>2^t$.
If $3^h<2^t$ use maximality of $q/p$. For the other direction
raise $3^q<2^p$ to $t$ and $2^t<3^h$ to $p$. No equality of
these powers can occur. Conversely a working pair $(p',q')$
must have $p'>q'$ by testing all rises. Test $h$ rises followed
by $t-h$ falls and then $L-t$ rises. Survival on this word
reduces to the one comparison at $t$, both arithmetically and
for the counter. Hence any working pair must handle every such
comparison. If $p'<p$, the pair's own ratio $q'/p'$ must fail
the comparison at $p'$, so $q'/p'\le q/p$. To reject the maximizing
pair forces the reverse inequality, contradicting the tie rule.

Use $L=s$ for the trimmed circuit. At $k=64$ the chosen pair is
$(46,29)$ and the increments are $+17,-29$. This extends the
[integer score](../lean/Collatz/IntegerScore.lean) to a generator
for any horizon and proves optimality for this **specific**
convention. A different initial score, comparison or representation
is outside the proof. See [StreamPrice](../lean/Collatz/StreamPrice.lean),
[StreamPrices](../lean/Collatz/StreamPrices.lean) and
[StreamCounter](../lean/Collatz/StreamCounter.lean).

## From the score to actual drops

Apply the two-register [prefix algorithm](height_automata.md)
with $w$ such that $3^{s-w}\le 2^w$. For every $i\le s$
the same $w$ satisfies $3^{i-w}\le 2^w$, so the running
counts it produces at each step are exact. Theorem 3 and the
[actual descent comparison](../lean-mathlib/CollatzAnalysis/StreamApply.lean)
now identify the arithmetic monitor with absence of a drop
through the whole deadline when $X\ge2^k$. At 64 steps we
may choose $w=40$.

## A kernel-checked storage lower bound

**Theorem 4.** For $2\le d\le k$ let $P_{d,h}$ count the length-$d$
surviving prefixes with $h$ rises. Any lossless coding for the decision
at that layer needs at least
$$
 \sum_{\substack{0\le h\le d\\3^h<2^k}}
 \left\lceil
 \frac{P_{d,h}}
 {\lceil 3^h/2^{s-d}\rceil\,(1+\lfloor h/12\rfloor)}
 \right\rceil
$$
codes. Terms with $d\ge s$ and $3^h<2^k$ have zero numerator
and can be omitted. At $(k,d)=(64,31)$ the sum is 5,687,369.
**At least 23 bits** are needed.

Fix $h$ in the sum. For a given low carry there are at most
$\lceil 3^h/2^{s-d}\rceil$ possible full carries since $0\le c<3^h$.
For a fixed full carry the [overshoot estimate](recursive_peaks.md)
and the multiplier lower bound give
$$
     x\le 2^d c/3^h \le x+h/3.
$$
All surviving prefixes start with two rises, so $x\equiv3\bmod4$.
The interval has at most $1+\lfloor h/12\rfloor$ such integers.
It suffices to append a tag consisting of the high carry and
$\lfloor x/4\rfloor$ modulo this last bound. The code and tag
recover $x$. Different $h$ use disjoint code sets by Theorem 2.

The [small triangle](../lean/Collatz/RecordCount.lean) gives
$P_{d,h}$ in column $d-h$. [StreamTags](../lean/Collatz/StreamTags.lean)
recovers the prefix, [StreamSlots](../lean/Collatz/StreamSlots.lean)
counts tags and [StreamStorage](../lean/Collatz/StreamStorage.lean)
sums over columns. The 31-step count uses kernel reduction on
the triangle. No calculation over $2^{31}$ prefixes is required.
The bound even allows the code to depend on the current depth
and the decoding procedure to be arbitrarily expensive.

## Growth of the minimum [NoLean]

Let $A_d$ be the number of distinct states at layer $d$ with a
nonempty set of successful suffixes. By Theorem 2 this is
$$
 [3^d\ge 2^k]+\sum_{h:\,2^d\le3^h<2^k}
 \#\{T^d(x)\bmod 2^{s-d}: x<2^d,\ x\text{ survives},\ h_d(x)=h\}.
$$
Use zero for the sum when $d\ge s$. The complete minimal DFA
accepting only words of length $k$ has $1+\sum_{d=0}^k A_d$
states. All empty futures form one sink. Nonempty futures at
distinct depths accept words of different lengths, so they
cannot merge. With a free clock use $A_d+1$ states at $d>0$,
where the extra one accounts for rejection.

Let $\alpha=\log_3 2$, $\eta=H_2(\alpha)=0.9499555\ldots$,
where $H_2$ is binary entropy. For either the complete size
or the size of the largest layer $S_k$,
$$
 \frac{\eta k}{2}-O(\log(k+1))\ \le\ \log_2 S_k\
 \le\ \frac{\eta k}{1+\eta}+O(\log(k+1)).
$$
The two rates are approximately **0.474978** and **0.487168**.
In particular even the upper rate is strictly smaller than
the [endpoint-only rate](height_automata.md) of about 0.49119.
The test that checks every prefix can discard all prefixes
that have already failed.

For the upper bound, each summand is at most
$\min\{\binom{d}{h},2^{k-d}\}$. Parity words of length $d$
occur once in a full binary block and $h/d\ge\alpha>1/2$
for $d>0$, so $\binom{d}{h}\le2^{\eta d}$. Maximize
$\min(\eta d,k-d)$ and allow the polynomial number of terms.

For the lower bound take $d=\lfloor k/2\rfloor-2$ for large
$k$, $h=\lceil\alpha d\rceil$. We have
$2^d<3^h<3\cdot2^d<2^{s-d}$, so there is no projection loss.
At least $\binom{d}{h}/d$ parity words survive. Rotate each
word just after the least partial sum of its log multipliers,
including the empty sum. The total is strictly positive, and
distinct partial sums cannot tie. Every output has at most
$d$ possible preimages under this operation. Use Theorem 4
and the Stirling estimate for the binomial coefficient.

**Open question.** Is either rate sharp? At depths just above
$k/2$, many distinct carries can have the same low bits. The
distribution of those residues among surviving paths matters.

## Normalized carries

**Theorem 5.** With $r+1$ bits left before the last relevant
bit has been processed, let $a=3^{-h}c\bmod 2^{r+1}$. Let
$v_j$ be the inverse of $3^j$ modulo $2^{r+1}$. The two
successors before testing for forced outcomes are
$$
 \begin{array}{lll}
 b=a\bmod2 & h'=h & a'=\lceil a/2\rceil \bmod 2^r,\\
 b=1-(a\bmod2) & h'=h+1 & a'=(\lfloor a/2\rfloor+(1+v_{h+1})/2)\bmod 2^r .
 \end{array}
$$
Indeed
$z=3^h b+c\equiv3^h(a+b)\pmod{2^{r+1}}$ determines the
parity. For a fall the normalized numerator is $a+b$.
For a rise we divide $3z+1$ by the new odd multiplier in the
residue ring, obtaining $a+b+v_{h+1}$. Both numerators are even.
Halving leaves the required precision.

[StreamNormalize](../lean/Collatz/StreamNormalize.lean) proves
the coordinate change, and [StreamHalves](../lean/Collatz/StreamHalves.lean)
proves the two transitions. All states in a row with common
$h$ use the same shift. This makes a sorted list of coordinates
easy to propagate by rounding and rotating. For dense sets use
a bit vector. Combine positions $2j$ and $2j+1$ by OR for
floor rounding, $2j-1$ and $2j$ cyclically for ceiling rounding,
then apply the shift to the first result. Each group in the next
layer receives at most two such lists.

## Measured state counts [NoLean]

| $k$ | $s$ | Complete DFA | Largest $A_d$ | First maximizing $d$ | Bits with clock |
|---:|---:|---:|---:|---:|---:|
| 8 | 8 | 24 | 7 | 6 | 3 |
| 16 | 16 | 322 | 92 | 11 | 7 |
| 24 | 24 | 4,270 | 900 | 15 | 10 |
| 32 | 32 | 62,197 | 13,524 | 20 | 14 |
| 40 | 40 | 860,158 | 168,271 | 24 | 18 |
| 48 | 48 | 11,962,245 | 2,471,776 | 28 | 22 |
| 56 | 56 | 169,657,827 | 35,907,089 | 33 | 26 |
| 60 | 59 | 455,042,527 | 95,232,385 | 34 | 27 |
| 64 | 64 | 2,411,472,709 | 487,802,019 | 37 | 29 |

The [normalized enumeration](../research_directions/binary-transducers-2026-12-16/survival_size.cpp)
and a separate [direct carry calculation](../research_directions/binary-transducers-2026-12-16/survival_direct.cpp)
agree at every layer on these rows. The
[Python check](../research_directions/binary-transducers-2026-12-16/survival.py)
also compares the partition against full truth tables from exact
iteration through $k=16$. At $k=64$ the complete size requires
32 bits to name a state. The 29-bit result allows the clock
to supply the layer index. Both presume unrestricted combinational
logic, which can make an encoding impractical.

## Four circuits for one question [NoLean]

The [generator](../research_directions/binary-transducers-2026-12-16/hardware/watch.py)
uses AND gates with two inputs, sharing and free inversion.
We count reset, control and internal state. Inputs and any registers
used by the caller are external. Depth counts gates on the longest
path to the next register or the combinational answer. It is a
structural measure, not a wall-clock benchmark.

| $k$ | Input | Data clocks | Registers | ANDs | Depth |
|---:|---|---:|---:|---:|---:|
| 64 | Parities | 64 | 20 | 159 | 21 |
| 64 | Ordinary bits | 64 | 100 | 1,822 | 47 |
| 64 | Ordinary bits, buffered | 64 | 47 | 45,619 | 412 |
| 64 | All ordinary bits at once | combinational | 0 | 54,181 | 652 |
| 128 | Parities | 127 | 22 | 196 | 23 |
| 128 | Ordinary bits | 127 | 178 | 3,553 | 55 |
| 128 | Ordinary bits, buffered | 127 | 79 | 162,645 | 890 |
| 128 | All relevant bits at once | combinational | 0 | 219,194 | 1,377 |

1. On **parities**, use the signed counter, a countdown and
   one bit latching failure. The increment magnitudes are at
   most $s$. A signed width of one plus the bit length of
   $s\max(q,p-q)$ suffices for every partial sum. Size is
   $O(\log(k+1))$ including control. The source must produce
   the actual parities.
2. On ordinary digits **one at a time**, add the
   [two registers](height_automata.md) of width $w$ with
   $3^{s-w}\le2^w$. Each input produces the next parity. The
   arithmetic specification in [StreamApply](../lean/Collatz/StreamApply.lean)
   follows by using the same width on each prefix. There
   are $2w+O(\log(k+1))$ registers, $O(k)$ AND gates and
   $O(\log(k+1))$ depth per clock.
3. **Buffer** the first $b=\lceil s/2\rceil$ raw digits.
   On the clock receiving the last of them use a combinational
   calculation to check the first $b$ prefixes, count rises and
   replace the buffer with the low $b$ bits of the carry.
   At most $b$ steps remain, so recomputing $3^h\bmod 2^b$
   from $h$ by binary powering suffices. Use a full extra bit
   when adding before halving. Subsequent comparisons use the
   updated $h$ and elapsed time. The total storage is
   $b+2\lceil\log_2(s+1)\rceil+1$ bits including the clock.
   We have exchanged considerable combinational logic and
   delay for storage.
4. With **all $s$ digits at once**, collect every parity at
   the leaves of the [balanced calculation](squaring_circuits.md).
   Compute the prefix sums of the increments by a shared tree,
   then conjoin the positive-score bits. This adds $O(s\log(s+1))$
   gates. The theoretical size bound remains $O(s\log^2(s+1))$
   with fast multiplication. The actual generator uses Karatsuba.

The Verilog, AIGER and test programs are experiments separate from
the [core receipt](../lean/stream_apply_verification.txt) and
[Mathlib receipt](../lean-mathlib/stream_apply_verification.txt).
These results concern the exact shortcut, without wrapping. A
small circuit at each finite deadline provides no bound on how
long an individual start may survive.
