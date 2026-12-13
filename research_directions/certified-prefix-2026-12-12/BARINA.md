# Comparing Barina's sieves with a Lean interval proof

[The new Lean theorem](../../lean/Collatz/PrefixMerge.lean) proves
convergence of every positive start through **4,194,304** for the
shortcut and ordinary maps. The key economy is to settle an entire
family by a meeting with the preceding integer. This verification
uses no external bound or bitmap.

[Timings and the 49-bit difference](COST.md) compare the identical
sieve in Lean and C++ with the work units in the published study.

A separate experiment reconstructs the 16- and 24-bit standard
sieves and slightly strengthens the 24-bit sieve selected in
[Barina's GPU setup script](https://github.com/xbarin02/collatz/blob/e98d0294a7ff77e783907e307a80e83b92f4a164/scripts/bootstrap.sh).
The [64-bit count below](#how-many-starts-still-need-work) gives
a reason to pursue shared proofs for the remaining computations.

## What carries over

1. [Barina 2021, §4 and footnote 4](https://doi.org/10.1007/s11227-020-03368-x)
   credits Eric Roosendaal for sieving by meetings with smaller
   starts. [Roosendaal's description](https://www.ericr.nl/wondrous/techpage.html)
   also gives the 1,720 survivors at 16 bits, the preimage tests
   modulo 9 and processing lifts of a single residue together.
2. [Barina 2025, §§3–5](https://doi.org/10.1007/s11227-025-07337-0)
   reports verification below $2^{71}$. The
   [CPU worker](https://github.com/xbarin02/collatz/blob/e98d0294a7ff77e783907e307a80e83b92f4a164/src/worker/worker.c#L253-L375)
   batches odd steps by counting trailing zeros of $n+1$, then
   even steps by counting trailing zeros of the result. For
   $n+1=2^a u$ with $u$ odd the result after the odd part is
   $3^a u-1$. Our [odd-run theorem](../../lean/Collatz/Adjacent.lean)
   already proves this. The singleton tails in our checker still
   take individual shortcut steps.
3. Their mod-9 sieve omits $2,4,5,8\bmod9$, exactly
   [`Prefix.omitted`](../../lean/Collatz/Prefix.lean). The paper reports
   44.44% removed there, no gain at 27 and 45.95% at 729. These are
   preimages of **arbitrary starts**. Visits to $20\bmod27$ by
   cycles or by a surviving orbit have a different quantifier.
4. A reusable binary mask and the affine formula share work across
   high bits. The paper's CPU and GPU optima were $2^{34}$ and
   $2^{24}$ bits on the hardware tested. It reports only 50 aligned
   64-bit mask patterns and a CPU speedup of $3.27\times$ from
   processing like residues together at 34 bits. Our tree already
   shares each low-bit prefix. A small dictionary of final masks
   alone gives no proof of which index is correct at each position.
   The original computation has $2^{40}$-start work units, checksums
   and an arbitrary-precision overflow path. Lean uses natural numbers
   and the kernel checks each accepted computation directly.

## A cheap rule that accounts for most equal-time mergers

Write $x+1=2^a u$, $a>0$, $u$ odd. If $3^a u\equiv1\bmod4$,
the initial parity word starts with $1^a00$. Then
$$
T^{a+2}(x)=T^{a+1}((x-1)/2)=T^{a+2}(x-1).
$$
The first equality is [the shorter-run identity](../../lean/Collatz/Adjacent.lean)
using [Hercher's Lemma 9](../related-work-notes-2026-12-12/03-hercher.md).
The second is a halving. [Angeltveit, §2.4](https://arxiv.org/abs/2602.10466)
uses the same test even later along a path, subject to a size guard.

For $x>1$, strong induction settles the whole merged progression.
Even starts and $1\bmod4$ descend in one or two steps. For the rest,
$a\ge2$, $u=b+4m$, $b=1$ or $3$. Only one choice of $b$ needs a
check at each $a$. Start the old tree at time $a+2$ on the affine
image of $2^a b-1+2^{a+2}m$. At target depth $k$ the parameter
satisfies $m<2^{\max(0,k-a-2)}$. The last two values of $a$ may
check an extra representative or look beyond $k$. This explains
small differences between a fixed-depth count and the exact checker.

[`Prefix.sieve_sound` and `Prefix.reaches22`](../../lean/Collatz/PrefixMerge.lean)
implement this proof. The [kernel replay](../../lean/prefix_merge_verification.txt)
used Lean 4.37.0-rc1. `checked22` has no axioms and the conclusions
use only the three standard axioms listed there. [Independent replay](barina_counts.txt)
counts 172,529 calls to `tree` and 42,395 further trajectories at
22 bits. The longest uses 202 more steps of the 400 allowed. At 20
bits the number of calls falls from 63,463 to 51,627. Extending
the checked range also required more computation.

For a direct comparison let a live residue pass the
[descent test at every prefix](SURVIVORS.md) through step $k$.
An equal-time match has the same pair $(o,T^k r)$ as an earlier
residue, where $o$ counts odd inputs. This proves identity on every
lift by [`walk_lift`](../../lean/Collatz/Lift.lean). Each column
below starts from the live set, before the initial mod-9 test.

| $k$ | Live | Keep after $1^a00$ | Keep after comparing $r-1$ | Keep after comparing all earlier residues |
|---:|---:|---:|---:|---:|
| 16 | 2,114 | 1,720 | 1,720 | 1,720 |
| 20 | 27,328 | 22,310 | 22,258 | 22,244 |
| 24 | 286,581 | 235,302 | 234,485 | 234,156 |
| 32 | 41,347,483 | 34,130,440 | 33,985,809 | 33,880,411 |
| 34 | 151,917,636 | 125,476,670 | 124,925,290 | 124,486,440 |

At 34 bits the first-run rule finds **96.39%** of the removals
in the last column. Comparing only earlier *live* residues removes
just five. An earlier source that already dropped is an excellent
witness. The [full enumeration](MERGERS.txt) also records the
mod-9 counts for the first block and the costs of the surviving
tails. It uses the [bounded look-back argument](check_mergers.cpp)
and compares full keys even on hash collisions.

## A stronger comparison with the GPU mask

The [16-bit reconstruction](check_barina.py) agrees byte for byte
with [`esieve-16.map`](https://github.com/xbarin02/collatz-sieve/blob/e5f0c264ba1f5f9c0a7d32a10c3aa61b225c70d1/esieve-16.map).
At 24 bits the last column reproduces [`esieve-24`](https://github.com/xbarin02/collatz-sieve/blob/e5f0c264ba1f5f9c0a7d32a10c3aa61b225c70d1/esieve-24.lz4)
byte for byte. But the GPU setup also points to a **different** file,
[`h2esieve-24`](https://github.com/xbarin02/collatz-sieve/blob/e5f0c264ba1f5f9c0a7d32a10c3aa61b225c70d1/h2esieve-24.lz4),
which keeps only 173,181 residues. We compare the actual files
without inferring their generator or deployment history.

Suppose $T^k(x)=T^t(p)$, $0<p<x$, and the paths have $o$ and
$o-d$ odd steps respectively, $d\ge0$. If $2^t3^d\le 2^k$, then
for every $m\ge0$ the smaller source $p+2^t3^d m$ meets
$x+2^k m$ at clocks $t,k$. Both endpoints increase by $3^o m$.
This is [`Prefix.lift_meeting`](../../lean/Collatz/PrefixLift.lean)
with a separate [verification receipt](../../lean/prefix_lift_verification.txt).

For instance, the GPU mask retains 22,687. Directly,
$$
T^{22}(22687)=77618=T^{14}(21535),\qquad
2^{14}3^5=3981312<4194304=2^{22}.
$$
The two odd counts are 15 and 10. Thus every
$22687+4194304m$ meets the orbit of $21535+3981312m$.
Lean checks this entire family.

The [inverse search](check_inverse24.cpp) starts at $T^{24}(x)$.
Invert by $y\mapsto 2y$, or by $y\mapsto(2y-1)/3$ when
$y\equiv2\bmod3$ and the unused odd count $d$ is positive.
After $t$ inversions the best possible eventual stride is at
least $2^{t+d}$, since every future odd inversion costs a factor
of two and consumes one factor of three. Stop if $t+d>24$.
This exhausts the stated criterion for this endpoint. Earlier
meetings satisfying it persist by extending both arms equally.

The [bitwise comparison](inverse_counts.txt) shows by finite
enumeration that the new mask is contained in the GPU mask and
that the GPU mask is contained in the standard mask. All **60,975**
extra cuts of the GPU mask have witnesses under this rule. Another
**313** classes close, leaving **172,868**. Of those 313, 180 pass
the initial mod-9 sieve in the first block. The mask gain is 0.18%.
We measured neither a GPU speedup nor a Lean speedup for inverse search.
The full enumeration uses C++ and Python. Lean proves the rule and
the displayed family. The $2^{22}$ proof uses only the first-run shortcut.

## How many starts still need work?

Following [Angeltveit, §§2–4](https://arxiv.org/abs/2602.10466),
allow $1^a00$ at **any** odd value $v$ with $(v-1)/2<x$, where
$x$ is still the original starting number. Test for a descent at
every step. At the later point $y=T^j(x)$ also allow these sources
if strictly smaller than $x$.

| Guard | Source | Steps to $y$ |
|---|---:|---:|
| $y\equiv2\bmod3$, at least one odd input | $(2y-1)/3$ | 1 |
| $y\equiv4\bmod9$, at least two odd inputs | $(8y-5)/9$ | 3 |
| $y\equiv8\bmod9$, at least two odd inputs | $(4y-5)/9$ | 2 |

The last two variants are discussed in §2.3. The odd-count guards
ensure the needed residues are known from the low bits. With $o$
odd steps maintain $y$ modulo $3^{\min(o,2)}$ using $2^{-1}=5\bmod9$.
For a fixed parity, replace $y$ by $5y$ or $5(3y+1)$ modulo 9.
The unknown initial residue is erased after two odd steps.

[The recurrence](check_later.py) splits on the next parity. It
remembers the odd count, that residue and whether an eligible odd
run is in progress or followed by exactly one even step. Before the
first descent, for $x\ge16384$,
$$
3^o/2^j\le y/x\le (49153/16384)^o/2^j.
$$
For each $0\le o\le j\le64$ both bounds give the same strict
comparisons to $1,2,3/2,9/8,9/4$ by direct integer checks. For
example in the last row, $4y-5<9x$ is equivalent to $4y<9x$
because $4y\equiv5\bmod9$. For smaller $x$ the script checks
the relevant comparisons under their guards directly. There is
one word per binary residue. The script also replays all starts
through $2^{16}$ against the recurrence.

[Counts for starts $2$ through $2^{64}$](later_counts.txt) before the initial mod-9 test
and without a precomputed 24-bit mask are as follows.

| Tests accumulated | Survivors |
|---|---:|
| First drop only | 27,542,195,013,871,668 |
| Add the initial run rule only | 22,921,837,336,714,661 |
| Allow the run rule anywhere with its guard | 17,990,396,531,195,996 |
| Also use the mod-3 row | 16,079,624,585,697,968 |
| Also use both mod-9 rows | 15,859,157,919,920,112 |

**Even combining all these tests with the stronger 24-bit mask and
the initial mod-9 exclusions leaves at least 1,689,937,342,306,752
starts at depth 64.** Here is a direct lower bound that avoids
assuming independence between the two moduli.

Keep only words beginning with two odds and satisfying
$4\cdot3^{o_j}\ge9\cdot2^j$ at every $j\ge2$. Also require that
the initial run of odds has length at most 22 and the two
steps following it are not both even. This is checked directly
from the low 24 bits. It rules out every eligible run that starts
at time zero or one, even a suffix of the initial run. From time two the value is
at least $9x/4$,
so no later eligible run starts there, no inverse row above has
a smaller source, and no descent occurs. At step one the mod-3
source would be $x$ itself.

Start with the qualifying residues retained by the stronger
24-bit mask. Extend through 61 bits, accumulating multiplicities
by odd count and checking the inequality on each branch. Require
$4\cdot3^{o_{61}}\ge9\cdot2^{64}$ to permit all eight remaining
lifts. The [calculation](compare24.py) gives 422,484,335,576,688
such prefixes. For each, the eight starts differ by $2^{61}$,
a unit modulo nine. At least four survive the four initial exclusions.
This proves the lower bound for the **specified combination**.
It does not limit longer lookahead, other mergers or computation
shared among many surviving starts. Angeltveit's bit-vector lookahead
beyond the last input bit is a natural next kernel experiment.

## A separate caveat on recursive sufficiency

The [RS worker](https://github.com/xbarin02/collatz/blob/e98d0294a7ff77e783907e307a80e83b92f4a164/src/rs-worker/rs-worker.c#L456-L501)
added [in September 2025](https://github.com/xbarin02/collatz/commit/a8818ede55f4ddb474c8a0f4c302c49b66c17aaf)
enumerates $4\cdot3^t+3+4\sum_{i<t}\epsilon_i3^i$ with
$\epsilon_i\in\{0,1\}$. This is the family in
[Ansari 2025, §3](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf#page=8).
The code alone does not establish attribution or deployment.

The last equality in the proof of Lemma 3.1 on p. 478 is false.
In $F'_n$ the two newest ternary digits of $(x-3)/4$ are
unrestricted. Removing $A'$ deletes only the pair $(2,2)$,
leaving eight possibilities. $F_{n+1}$ allows only four.
For $n=1$, $27=4(20)_3+3$ belongs to $F'_1\setminus A'$ but
lies outside $F_2$. Thus the induction does not justify the
extension in Proposition 3.2 and Remark 3.1. The counterexample
concerns a set identity. [The §2 induction principle](../sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md)
remains useful. Barina's earlier $2^{71}$ computation is independent.

## Reproduce

From `lean/` run

~~~sh
lake build Collatz.PrefixMerge Collatz.PrefixLift
lake env lean CheckPrefixMerge.lean
lake env leanchecker -v Collatz.PrefixMerge
lake env lean CheckPrefixLift.lean
lake env leanchecker -v Collatz.PrefixLift
~~~

From this directory run

~~~sh
python3 -B check_barina.py
python3 -B check_later.py
g++ -O3 -std=c++17 -Wall -Wextra check_mergers.cpp -o /tmp/check_mergers
/tmp/check_mergers
g++ -O3 -std=c++17 -Wall -Wextra check_inverse24.cpp -o /tmp/check_inverse24
/tmp/check_inverse24 /tmp/e24 /tmp/inverse24
python3 -B compare24.py /tmp/e24 /tmp/inverse24
~~~

For the external comparison, decompress the linked `h2esieve-24.lz4`
and supply its raw path as the third file argument to `compare24.py`.
The [recorded run](inverse_counts.txt) includes this comparison.
All hashes are for raw bitmaps. The Lean checks require none of them.
