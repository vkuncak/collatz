# A nontrivial cycle would visit 20 modulo 27 at least 96 times

The [sixteen-row calculation](ACCOUNT.md#reproducing-the-check-for-98-nolean)
now gives **98** with the same interval and a larger external
computation. This note retains the shorter proof and its test data.

**Theorem.** Let $T(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$.
In one traversal of any nontrivial positive integer cycle let $P$ be its
least period, $O$ the number of odd inputs and $J$ the number of inputs
in $S=20+27\mathbb N$. Count the starting point once. Assuming the published
verification below $2^{71}$,

$$
                               J\ge96 .
$$

Equivalently, 96 is a lower bound on the least period of a cycle of the
landing map $L$ contained in $S$, or of the index map $F$ away from
zero. The [return correspondence](../../lean/Collatz/Loops.lean) and
[index projection](../../lean/Collatz/Index.lean) give these translations.
The [earlier calculation](../landing-dynamics-2026-12-12/CYCLES.md)
gave 90. Here the improvement comes from checking whether one large
climb can actually be followed by another.

This is a computer-assisted mathematical proof. The [arithmetic
checker](check_period.py) and [window checker](check_windows.cpp) have
different roles. The arithmetic checker computes rational bounds on
the whole cycle. The window checker proves a statement about finite
parity words that applies to cycles of arbitrary size. The [new Lean proof](ACCOUNT.md) derives 96 at a given minimum
from the 810 remaining tree checks, and 90 without tree checks.
The original proof with its earlier constants is retained here
for replay. The coverage and full tree computation remain external.

## Inputs and prior work

1. [Bařina's published verification](https://doi.org/10.1007/s11227-025-07337-0)
   below $M=2^{71}$, together with halving $M$ to 1. In particular every
   value in the cycle exceeds $M$.
2. Only for $P\ge 2\cdot10^{100}$, $P/2<O\le P$, we need
   $|P\ln2-O\ln3|\ge 2^{-P/2^{79}}$. The estimate is now proved
   locally, with two ways to justify the step. The estimate $P^{-13.3}$ attributed to Rhin by
   [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf)
   suffices, even weakened to $P^{-14}$. Indeed
   $14\log_2 P<P/2^{79}$ at the lower endpoint and thereafter by
   differentiation. See the [source qualification](../../research_report/sections/arithmetic_approximation.tex)
   and [explicit Lean hypothesis](../../lean-mathlib/CollatzAnalysis/Rhin.lean).
   Alternatively, [Lee Marshall's `effMeasure100`](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond/Main.lean#L20-L63)
   gives a lower bound $\exp(-O/2^{80})$ because $O\ge10^{100}$.
   This suffices by $\ln 2>1/2$. The [local port](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
   of this part of the [archived project](https://doi.org/10.5281/zenodo.24425005)
   and the [application](../../lean-mathlib/CollatzAnalysis/LandingLog.lean)
   have passed Lean and kernel replay. Thus the logarithm estimate
   requires no external hypothesis. The large interval remains an input.

[Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)
and the [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
cut cycles at local minima. [Justin Alick](https://github.com/justinalick/collatz-m-cycles-101-lean/tree/d18959450f9acb5c0fa8c54310bc799a636d7db4)
uses two consecutive runs of odd inputs. [Marshall's account](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/METHOD.md)
explains how longer windows improve such an argument. Here the cuts
are tied to $20\bmod27$. There can be several local minima between
landings, or several landings between local minima. We allow the
check to restart between landings, after a variable number of visits.
The [preceding discussion](../related-work-notes-2026-12-12/03-hercher.md)
explains why numerical bounds do not transfer between the two counts.

## 1. What is retained from the earlier proof?

Every value is a unit modulo 27. Multiplication of the step ratios gives
$$
  0<\Lambda=P\ln2-O\ln3
   =\sum_{n\ \mathrm{odd}}\ln(1+1/(3n)), \qquad P/O<317/200 .
$$
Set $k=317/200$, $a=k-1=117/200$, $\delta=2/k-1$.
The actual $\log_2 3$ is strictly below $k$. Call an odd step at
residue 26 a *loop step*. It stays at residue 26. Let $R$ be their
total count. A step leaving 26 goes to 13 and the next step must
land in $S$. Thus there is at most one run of loop steps between
successive visits.

In each section from $S$ up to but excluding the next $S$, take the
minimum $m_i$ through the input of the **first** loop step inclusive.
If there is no loop step take the minimum of the entire section.
We use two inequalities from [§§1–2 of the earlier proof](../landing-dynamics-2026-12-12/CYCLES.md),
$$
       \delta P<2O-P\le 2J+R,\qquad
       \Lambda<\frac72\sum_{i=1}^J\frac1{m_i}.                 \tag{1}
$$
For the second inequality, the earlier 36-edge certificate bounds
the sum of $m_i/n$ over odd inputs before the run by 6.1. The run
contributes at most 3 by geometric growth. Its even exit contributes
nothing, and the next input contributes at most $4/3$. Without a
run, add at most 1 to the truncated bound. Division by 3 and
$\ln(1+u)<u$ give the stated constant. The arithmetic checker replays
that certificate. The choice of cut before any loop step ensures
the next cut never takes a run away from the section that contains it.

**Improvement.** The [sharp estimate](SHARP.md) proves the second
bound in (1) with $2/(m_i-1)$ in place of $(7/2)/m_i$. The
witness lies at or before the first loop step, so the same cuts
work. Sections 2–5 retain the original constants for reproduction.

## 2. A potential that can be read between landings

For a unit $x$, put
$$
       G(x)=\log_2((x+1)/27)+a\,h(x\bmod27).
$$
Use the following heights. They equal $1+f$ in the earlier proof
except that we give 14 the larger height 3 here. The earlier reciprocal
certificate uses its own unchanged weights.

| Residue | $h$ |
|---|---:|
| 1, 7, 10, 14, 16, 19, 25 | 3 |
| 2, 5, 11, 20, 23 | 2 |
| 4, 8, 13, 17, 22 | 1 |
| 26 | 0 |

For parity $b$ and residues $v,w$ before and after a step define
$$
   e(v,b)=(585\ \text{if } b=1,\ -999\ \text{if } b=0)
                     +585(h(w)-h(v)).
$$
A rise multiplies $x+1$ by $3/2$. A fall multiplies it by
$(x+2)/(2(x+1))\le2^{-999/1000}$ since $(M+2)^{1000}<2(M+1)^{1000}$.
Consequently $1000(G(Tx)-G(x))\le e(v,b)$. Substitution at
$w=14(3^b v+b)\bmod27$ in the 36 cases gives
$$
        e(v,b)\le1170[w=20]+585[v=w=26].                     \tag{2}
$$
The same table with $2b-1$ in place of the logarithmic increment
also gives the first comparison of (1) by telescoping.

Start at **any** position with $G\le H$ and continue to the next
positive visit to $S$. Before the first loop step the potential
cannot increase. A run of $r>0$ loop steps begins at
$z=27\cdot2^r u-1$ for some odd $u>0$, since $r$ is the full
remaining length of the odd run. Thus $r+\log_2u=G(z)\le H$.
By (2) the next landing has potential at most $kH+2a$.
Across $d$ visits, the total number of loop steps is at most
$$
       (H+2)(k^d-1)/a .                                       \tag{3}
$$
Indeed $G+2$ grows by at most $k$ per visit. We sum its bounds
at the $d$ starting positions. We may end a piece a little later
at the next selected minimum, because that last partial section
contains no loop steps before its cut.

## 3. The finite improvement

Let $B_i$ denote an integer bound on $1000G$. Use

| $i$ | $B_i$ | $i$ | $B_i$ | $i$ | $B_i$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 72250 | 5 | 113802 | 10 | 508175 |
| 1 | 76250 | 6 | 139427 | 11 | 764508 |
| 2 | 81000 | 7 | 180042 | 12 | 1170796 |
| 3 | 87435 | 8 | 244417 | | |
| 4 | 97635 | 9 | 346451 | | |

Above 12 continue by $B_{i+1}=\lceil kB_i\rceil+1170$ through 20.
The following is the part verified by the finite computation.

**Window lemma.** For $0\le i<12$, from any position on the cycle
with $1000G\le B_i$, there is a subsequent position with $1000G\le
B_{i+j}$ and exactly $j$ new visits to $S$, for some $1\le j\le8$.

Here is the complete reduction to a binary tree. If there is no loop
before the next visit, or if $585r+1170\le B_{i+1}-B_i$, take that
visit by (2). Otherwise there are just the indicated integers
$r\le\lfloor B_i/1000\rfloor$ to consider. Ignore the initial path
until the first loop, since it used no visits and did not raise $G$.
The potential after the $r$ rises is bounded in thousandths by
$B_i+585r$. The current value is $27\cdot3^r u-1$.
It is even and we need only
$$
      0<u<2^w,\quad u\ \mathrm{odd},\qquad
      w=\max(1,\lceil B_i/1000-r\rceil).
$$
If the exponent before rounding is a positive integer, equality at
the upper endpoint is impossible for odd $u$. The maximum with one
also covers $u=1$ at exponent zero.

Start with the forced fall, entering 13. At depth $t$ after the
loop, the first $t$ bits of $u$ have been specified, starting with
the odd bit. The remaining possible values are $u_0+2^t m$ below
$2^w$. Their step values have the form $n+A m$ where
$A=27\cdot3^{r+q}$ and $q$ counts rises since the loop. Thus they
all have the same residue modulo 27. Choosing the next bit $b'$
of $u$ replaces $n$ by $n+b'A$. Apply the shortcut step, multiply
$A$ by three for a rise, and add the appropriate $e(v,b)$ to
the running bound. This preserves the form with the new free
parameter $\lfloor m/2\rfloor$. At depth $w$ and later only
$b'=0$ is allowed. Stop as soon as at least one visit has occurred
and the bound is at most $B_{i+j}$.

The calculation uses unsigned arithmetic modulo $2^{128}$ for $n,A$.
At depth $t$ at least $128-t$ low bits of $n$ are correct. Addition
and multiplication preserve that precision, and halving loses one
bit. Tracking residues modulo 27 separately is essential. The code
fails if it would read a parity at depth 128 or pass eight visits.
Neither happens. The [receipt](windows.txt) records the largest
depth, 120, and the largest visit count, six. No probabilistic
assumption or upper bound on a cycle value is involved.

### What Lean checks for the finite windows

[WindowBits](../../lean/Collatz/WindowBits.lean) defines the residue,
height, integer charge, tree nodes and Boolean check. A node covers
$x$ with $128-t$ bits left when $x\bmod27=v$ and
$x\equiv n+A m\pmod{2^{128-t}}$ for a free parameter $m$ below
the remaining power of two. The theorem `Windows.cover_next` picks
a legal child with the correct charge and visit count. An induction
on remaining precision gives `check_sound` for every covered integer.
The C++ version can skip updating $A$ when no free bits remain.
In that case $m=0$.

[WindowBound](../../lean/Collatz/WindowBound.lean) uses
$(x+1)^{1000}2^{585h(x\bmod27)}\le 27^{1000}2^B$ for a bound $B$.
Signed exponents are handled by clearing powers of two. All
one-step comparisons hold already at $x\ge2048$.
`Windows.root_width` justifies the exact bit range.

[WindowSchedule](../../lean/Collatz/WindowSchedule.lean) includes
the initial credits, the trivial cases and the reduction to
**858** required pairs $(i,r)$ with width at most 72. Kernel
reduction checks the four largest $r$ in each row. In
`Windows.small_restart` the explicit hypothesis `Windows.Remaining`
is success at the remaining **810** roots. On a closed path with
all values at least 2048, from $x<19\cdot2^{71+s_\ell}$ the
theorem obtains a later position at row $12\le I\le19$ satisfying
the new bound $B_I$, with exactly $I-\ell$ visits, and checks
$B_I+2000<4700 k^I$. [Axiom checks](../../lean/windows_verification.txt)
and kernel replay cover all three modules. This proves soundness
of the Lean checker and the restart implication. It does not
identify the C++ binaries with the Lean function or execute the
810 larger trees in Lean. The 48 checked roots account for only
a tiny share of the work.

### An inverse calculation of the same rows

There is a way to check the identical tree without computing any
positive orbit values. For a proposed parity word after the loop,
write $q_j$ for the number of rises before step $j$, counting
from zero. At depth $t$ one must have
$$
       u\equiv-\sum_{\substack{0\le j<t\\ b_j=0}}
               2^j3^{-(r+3+q_j)}\pmod{2^t}.                  \tag{4}
$$
Indeed $2(Tn+1)=3^b(n+1)+(1-b)$. Unroll and divide by the odd
multiplier. A new even choice toggles the next bit of the residue,
and an odd choice leaves it unchanged. Both choices work until
$t=w$. From then on that bit must be zero. Formula (4) therefore
reconstructs precisely the same choices from the other direction.
[The second implementation](check_inverse.cpp) keeps the unused
high bits of the right side modulo $2^{128}$ and computes the
potential by counting rises and falls in the chosen word.

## 4. Cutting the cycle at several small values

Call section $i$ small at level $\ell$ when
$m_i<19M\cdot2^{s_\ell}$ for $(s_0,s_1,s_2,s_3)=(0,4,8,15)$.
The inequality $19^{200}2^{101}<27^{200}$ gives
$1000G(m_i)\le B_\ell$, using $m_i+1\le19M\cdot2^{s_\ell}$.

Starting at such a cut, let a piece run to the next selected cut
after $d\ge1$ visits. We claim the number of loop steps in it is
less than
$$
       10^7+\frac{4.7}{a}k^{d+\ell}.                          \tag{5}
$$

For $d\le20$, (3) alone gives less than $10^7$.
Otherwise start at index $\ell$ and use the window lemma repeatedly
until the first index $I\ge12$. Each restart consumes at least
one and at most eight visits, so $I\le19$ and exactly $I-\ell$
visits have been consumed. The path to this point uses fewer than
$10^7$ loop steps by (3), allowing one additional section for a
restart between landings. The remaining $d-I+\ell$ visits begin
at potential at most $B_I/1000$. Apply (3) again and use
$$
             B_I/1000+2 < 4.7 k^I\quad(12\le I\le20).
$$
This proves (5). The reduction from the crude initial coefficient of
more than 70 in (3) to 4.7 in (5) is the main gain.

Assume now $J\le95$. If there are at least $c$ small sections
at level $\ell$, cut at any $c$ of them. The $d$'s sum to $J$.
Moving a unit from a smaller $d>1$ to the largest $d$ increases
the sum of $k^d$, hence that sum is at most
$k^{J-c+1}+(c-1)k$. In particular for $c=b+1+\ell$,
$$
 P < U(b)=\frac{190+10^{12}+(4.7/a)(k^{95-b}+95 k^4)}{\delta}.  \tag{6}
$$
We used (1), $c\,10^7<10^{12}$ and $0\le\ell\le3$.

Conversely, if $P\ge U(b)$, at most $b+\ell$ sections are small
at each level $\ell$. Sort the $m_i$ in increasing order. Charge
the first $b$ at $M$, the next three at the first three thresholds
respectively and all remaining terms at the last threshold.
Omit terms beyond the length of the list. By (1),
$$
 M\Lambda < V(b)=\frac72\left(b+\frac1{19}
              \left(1+\frac1{16}+\frac1{256}+\frac{95}{2^{15}}\right)\right). \tag{7}
$$

## 5. Eliminating all periods

We spell out the large-period reduction since the cutoff for the
previous result was tailored to 89. Write $m_*=\min_i m_i$ and
$B_*=\log_2(m_*+1)$. The crude estimate (3) with one cut and
(1) imply
$$
 P< \frac{190+(B_*+2)k^{95}/a}{\delta} <2^{68}(B_*+2).
$$
Here $G(m_*)<B_*$. If $P\ge2\cdot10^{100}$, the logarithm
estimate and (1) give $B_*<10+P/2^{79}$. Substitution contradicts
$P<2^{68}(B_*+2)$.

[`LandingLog.period_lt`](../../lean-mathlib/CollatzAnalysis/LandingLog.lean)
checks this last implication in Lean with $333$ in the numerator
of the reciprocal bound, since $(7/2)95<333$. Its hypotheses are
the two inequalities, positivity of $m_*$ and $P/2<O\le P$.
It includes the proof of the logarithm estimate. The [ordered-cut proof](ACCOUNT.md) now establishes both
hypotheses directly for $J\le97$.

For smaller $P$ the checker supplies rational bounds on $\Lambda$
directly. For positive integers $p,q,r,s$ with
$p/q>\log_2 3>r/s$ and $ps-rq=1$, write
$(P,O)=u(p,q)+v(r,s)$. The coefficients are integers with
$u=Ps-Or\ge1$. For $P<p+r$ we have $v\le0$, so
$\Lambda\ge p\ln2-q\ln3$. The checker uses the first 400 terms
of the atanh series for each logarithm. Its tail bound is
$2z^{801}/(801(1-z^2))$ with $z=(x-1)/(x+1)$ for $\ln x$.

[The Lean proof](../../lean-mathlib/CollatzAnalysis/Farey.lean)
checks all seven of these comparisons independently. It uses the
[series of Alick and Marshall](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md#alick-and-marshalls-rational-bounds)
with a 215-digit enclosure of $\log_2 3$. All seven exact rational
checks use kernel reduction. In particular the two largest ranges
also [rule out consecutive perfect jumps](../word-growth-2026-12-13/PAIR.md).


* A pair with $p+r>2\cdot10^{100}$ gives $M\Lambda>2^{-270}$.
  By (1) this gives $B_*<350$, whence $P<2^{77}$.
* A pair with $p+r>2^{77}$ gives $M\Lambda>9/10000$.
  This gives $B_*<91$, hence $P<12587715785705330118969$
  by the first, sharper inequality for $P$.

We can now use the five pairs of the earlier calculation. The
constants in the last column are rounded **up**. All comparisons
in the checker use exact fractions.

| If $P$ is below | Then $M\Lambda$ exceeds | $b$ | $U(b)$ is less than | $V(b)$ is less than |
|---:|---:|---:|---:|---:|
| 12587715785705330118969 | 0.21 | 0 | 308818628350292531147 | 0.197 |
| 325919355854421968365 | 8 | 2 | 122926343829035570209 | 7.197 |
| 123139092617126647266 | 23 | 5 | 30871462577685656263 | 17.697 |
| 43497921996957973433 | 63 | 9 | 4891481602397675435 | 31.697 |
| 7354673373747273033 | 358 | | | |

At each of the first four rows, (7) contradicts the lower bound
unless $P<U(b)$, which puts us in the next row. In the last row,
(1) gives $M\Lambda<(7/2)95=332.5$. This contradiction proves
$J\ge96$.

## Reproduction and limits

From this directory run

```sh
python3 -I -S check_period.py
g++ -O3 -std=c++17 -fopenmp check_windows.cpp -o /tmp/collatz-windows
OMP_NUM_THREADS=3 python3 -I -S check_period.py --run /tmp/collatz-windows
g++ -O3 -std=c++17 -fopenmp check_inverse.cpp -o /tmp/collatz-inverse
OMP_NUM_THREADS=3 python3 -I -S check_period.py --run /tmp/collatz-inverse
```

The first command checks the exact inequalities, including the
earlier table. Each of the two longer commands independently
traverses the finite trees and compares the output to the receipt.
Only one tree calculation is needed for the proof. Both require a
compiler supporting unsigned 128-bit arithmetic. OpenMP is optional.

The comparison for smaller starts and this cycle proof share the
principle that low bits control a finite path. A competing source
can be off the cycle, so the 14- and 19-step delays do not imply
this period bound. The proof above uses all positions of a putative
cycle instead. No absolute upper bound or proof of convergence
follows. The [asymptotic estimate](../shifted-runs-2026-12-12/TRANSITIONS.md)
uses different arithmetic and gives no numerical replacement for
the finite check here.

**Open question** Can an arithmetic bound on a whole sequence of
these restarts replace direct branching on the early words? The
first two rows dominate the cost. Enlarging the schedule without
controlling this cost yields another finite threshold.
