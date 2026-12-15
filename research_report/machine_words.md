# When the numerator wraps before halving

[Chapter 1A](../lean/book/Chapter01A.html) ·
[Guide](../guide/machine_words.md) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#27-unsigned-arithmetic) ·
[Lean dependencies](../lean/wrap_verification.txt)

This detour changes the dynamical system. Throughout this note
$T$ still denotes the **exact** shortcut. Take $w\ge2$, put
$L=2^{w-1}$, and call the unsigned map $W_w$.

## The machine map

For $0\le x<2^w$, halving the even numerator reduced modulo
$2^w$ gives exactly $W_w(x)=T(x)\bmod L$. Every output is in
$[0,L)$, even if the input has its top bit set. This proves
the reduction in [Wrapped](../lean/Collatz/Wrapped.lean).
Generating a wider product and taking the final quotient
modulo $2^w$ changes the map. The loop exits at either 0 or 1.
On a finite state space it fails to exit exactly when a
cycle above 1 is reachable.

At nine bits, starting from 47, the shortcut gives

$$
47,71,107,161,242,121,182,91,137,206,103,155,233,94,47 .
$$

At 233 the numerator 700 becomes 188. The list is closed and
contains neither exit. The example is also in the discussion
by [Bannis](https://math.stackexchange.com/q/3203317) with the
two operations counted separately.

## Iterating the shortcut modulo a power of two

For $0\le r<2^k$, let $R_k(r)$ be the least nonnegative
remainder of the exact shortcut $T(r)$ modulo $2^k$.
Use this new representative as the next input. For $k>0$,
$T$ on the residue class alone would be ambiguous. The
inputs 0 and $2^k$ agree modulo $2^k$, yet their successors
differ by $2^{k-1}$.

**Theorem.** The formula $R_k(r)=T(r)\bmod 2^k$ on
arbitrary inputs is exactly $W_{k+1}$. Termination for
every representative below $2^k$ is equivalent to
termination for every machine word below $2^{k+1}$.
The only extra step needed for the latter implication
is the first one, whose output lies below $2^k$.
The counts of inputs in the two domains differ.

Thus the original 64-bit program corresponds to $R_{63}$.
Halving in widened arithmetic and then keeping 64 bits
would give $R_{64}$. From $6148914691236517205$ the former
reaches zero in one step and the latter reaches $2^{63}$,
then one after 63 more steps.

**Precision.** For $i+j\le k+1$,
$$
                   R_k^i(x)\equiv T^i(x)\pmod {2^j}.
$$
Induct on $i$. Each application needs only one extra
input bit because the numerator is even. Full $k$-bit
agreement can already fail at step two. For $k=3$,
$x=5$, the reduced result is zero and the exact result
is four. See [WrapMod](../lean/Collatz/WrapMod.lean).

## How many representatives reach zero?

**Theorem.** For positive $x<2^k$ a direct step
to zero is equivalent to $3x+1=2^{k+1}$. Indeed
$0<T(x)<2\cdot 2^k$, so the only possible multiple
is $2^k$. An even input cannot attain it. Reduction
modulo 3 then shows that there is a solution exactly
for odd $k$. It is $(2^{k+1}-1)/3$. For $k=1$ this
gives 1, which the guarded loop would already have
accepted. For even $k$ the entire positive part of
the state space is invariant.

Thus $R_{64}$ has just one representative reaching zero,
namely zero itself. For $R_{63}$ intersect the 52 inputs
in the 64-bit reverse tree below with $[0,2^{63})$.
Exactly 26 remain, including zero. Lean checks both
the intersection and its size in
[WrapMod](../lean/Collatz/WrapMod.lean)
(`Wrap.representatives63`). This gives no termination
claim for the other representatives.

## Why the return argument needs exact arithmetic

For ordinary $T$, the [hitting theorem](../lean/Collatz/Hit.lean)
guarantees a visit to 1 or to $20\bmod 27$. For $R_{12}$
the nine-step loop
$$
\begin{aligned}
703&\to1055\to1583\to2375\to3563\\
   &\to1249\to1874\to937\to1406\to703
\end{aligned}
$$
avoids both exits and the entire marked class. The
difference starts when $T(3563)=5345$ becomes 1249.
On exact integers $T^8(703)=6014=27\cdot222+20$.
[Wrap.skips_section](../lean/Collatz/WrapMod.lean)
checks one period and uses the return to cover every
time. Thus replacing $T$ by $R_k$ in the search for
the next marked value would invalidate its termination
argument.

## Exact agreement across a starting band

Let $M(n,i)$ be the maximum at time $i$ among starts
$2^{n-1}\le x<2^n$, $n>0$. As usual continue the maps
through an exit. For the unsigned interpretation take
$n\le k+1$ so that the starts fit in the input domain.

**Theorem.** All rows of $R_k$ equal their ordinary rows
through step $t$ if and only if $M(n,i)<2^k$ for all
$1\le i\le t$. Necessity follows by attainment of each
maximum. For sufficiency, induct through those columns.
Under agreement the two maxima at time $t$ also agree.

For $1\le t\le n$, the [sharp maximum formula](../lean/Collatz/WordGrowth.lean)
$M(n,i)+1=3^i2^{n-i}$ reduces the test to
$3^t2^{n-t}\le2^k$. For a 64-bit numerator the entire
40-bit band is safe through step 39. At step 40,
$2^{40}-1$ reaches $3^{40}-1$ in exact arithmetic
and $3^{40}-1-2^{63}$ in the program. See
[WrapMaximum](../lean/Collatz/WrapMaximum.lean).

## A family of seven-step loops

For any $j\ge1$ set $w=25j+1$ and $a=(2^{25j}-1)/601$.
The quotient is integral since $2^{25}=601\cdot55\,831+1$.
The trajectory is

$$
64a-1,\ 96a-1,\ 144a-1,\ 216a-1,\ 324a-1,\
486a-1,\ 128a-2,\ 64a-1 .
$$

The first five odd steps stay in range. The sixth would give
$729a-1$. Subtracting $L=601a+1$ gives $128a-2$, twice
the start. The displayed seven entries are distinct and all
exceed 1. [WrapFamily](../lean/Collatz/WrapFamily.lean)
proves the positive-width family, return and nontermination
by kernel-checked arithmetic. The [complete width test](widths.md#the-word-with-six-odd-inputs)
adds the widths $w\equiv13\bmod25$ and excludes
all others for this pattern, including 64.

## Reversing the exit at zero

There are exactly two parents of $0\le y<L$ in the full
input domain. One is $2y$, the other is the unique solution of
$3x+1\equiv 2y\pmod{2^w}$. For even $w$ it equals
$(2y+k2^w-1)/3$ with $k=(y+1)\bmod 3$. A value $y\ge L$
has no parent. Replacing every entry of $[0]$ by its parents
and repeating lists all starts with an exit at 0. The sets
are increasing because $W_w(0)=0$. At these widths a path
through 1 never reaches 0. Stabilization proves completeness.

| Width | Starts reaching 0, including 0 | Maximum time to 0 |
|---|---:|---:|
| 32 | 4 | 2 |
| 64 | 52 | 16 |

[WrapZero](../lean/Collatz/WrapZero.lean) checks the two
finite fixed points in the kernel, including the list sizes,
the 64-bit absence of duplicates and a witness at distance 16.
For 32 bits the list is $0,1431655765,2863311530,3817748707$.
For 64 bits evaluate `Collatz.Wrap.basin 64 16` in Lean.
In particular $6148914691236517205$ goes directly to zero.
Counting this basin requires no classification of other cycles.

## Complete termination for 32 bits

For $x>1$ in the upper half the first step drops. An even
start drops, as does any $x\equiv1\bmod4$ in at most two
steps, since its wrapped numerator is still a multiple of
four. It remains to test **strict** descent for the $2^{29}$
lower-half starts $3+4i$. The [compiled program](../lean/WrapScan.lean)
uses constant auxiliary space, with the step written in
`UInt32` and no trajectory cache. [WrapDrop](../lean/Collatz/WrapDrop.lean)
proves that a successful scan suffices. A direct kernel
calculation proves that $1394431$ needs 214 steps to drop.
[WrapNative](../lean/Collatz/WrapNative.lean) certifies the
matching upper bound and termination at every input. Only
the compiled scan uses a new `native_decide` axiom.

## Which 64-bit paths are still possible?

The exact [all-time record](drop_scan.md) through $2^{32}$
is below $2^{63}$. This guarantees agreement at **every**
time from those starts and an exit at 1 for each positive
one. Consequently every member of a nonterminating 64-bit
cycle satisfies $2^{32}<x<2^{63}$. This part uses the
existing native axiom in `DropScan.checked32`. It is independent
of the separate machine check. See
[WrapWide](../lean/Collatz/WrapWide.lean).

A wrapped odd step in the lower half leaves at most
$(x-1)/2$. For a path avoiding the exits forever and starting
in that half, let $r$ count only the unwrapped odd steps,
$t$ count all steps and $y=W_{64}^t(x)$. Put $A=3\cdot2^{32}$.
Then

$$
 (A-t)2^t y\le A 3^r x \qquad(0\le t\le A).
$$

Use $(a-1)(3z+1)\le a\cdot3z$ whenever $1\le a\le A$
and $z>2^{32}$, consuming one unit of $a$ per step.
[WrapBudget](../lean/Collatz/WrapBudget.lean) combines this
with [the power separation](../lean/Collatz/SharpFarey.lean)
through 125,742. For $1\le t\le125742$, $y\ge x$ forces
$3^r>2^t$. Otherwise $100000\cdot3^r\le99999\cdot2^t$,
which contradicts the displayed inequality. A return with
no wrap would require $2^t x\ge3^r x$. So at least one wrap
occurs on a cycle of that length and its total odd count
$h$ must satisfy $3^h>3\cdot2^t$. This is a filter, not a
period exclusion.

## One candidate and a split into two words

Let a binary word record odd inputs and let $C$ begin at zero.
An odd letter at zero-based position $i$ takes $C$ to
$3C+2^i$. An even letter leaves $C$ unchanged. At time $n$
we have $2^n y+2^w z=3^h x+C$. Every wrap contributes $2^i$
to $z$, with its existing value tripled on each odd step.
A return determines a unique possible $x\bmod 2^w$ since
$D=2^n-3^h$ is odd and $D x\equiv C\bmod 2^w$.
[WrapWord](../lean/Collatz/WrapWord.lean) proves this with
the same binary root used in the peak search.

Rotate to a maximum of $n h_i-i h$, where $h_i$ is the number
of odd inputs in the first $i$ steps. Every prefix has odd
density at most $h/n$, every suffix at least $h/n$. Split
the rotated word into $u,v$ of lengths $a,b$ with $j,g$
odd inputs. On an interval of starts $[\ell,s)$ with the
same prefix wrap choices write
$2^a y+2^w q=3^j x+C(u)$. Then
$$
 D x=C(uv)-2^w 3^g q-2^{w+a} z'
$$
where $z'$ is the loss in the second word. Taking
$d=-q/3^j\bmod 2^a$ makes
$$
 D(x+2^w d)\equiv C(uv)=3^g C(u)+2^a C(v)
                \pmod {2^{w+a}} .
$$
See [WrapCut](../lean/Collatz/WrapCut.lean) for rotation,
concatenation and this extended congruence.

### Implementing the lookup

Compute $D^{-1}3^g C(u)=r+2^a A$ modulo $2^{w+a}$
with $0\le r<2^a$. Store the keys $K(v)=D^{-1} C(v)\bmod 2^w$.
For $x=r+2^a m$ the allowed keys form a single cyclic interval
$$
 K(v)\equiv m+2^{w-a}d-A \pmod{2^w},\qquad
 \left\lceil(\ell-r)/2^a\right\rceil\le m<
 \left\lceil(s-r)/2^a\right\rceil .
$$
It has length at most $2^{w-1-a}$. Bucketing by at most $a$
top bits suffices to visit at most two buckets per query,
including a wrap through zero. The number of keys within them
still matters. The prefix recursion splits only where a
numerator crosses the modulus, using exact integer endpoints.
Every matched input is replayed with the actual machine rule
and checked for exits and smaller periods. Such a replay
also protects against false matches from a long parity word.

## Periods through 64 at width 64 [NoLean]

[The search](../research_directions/inverse-error-2026-12-15/cyclic.cpp)
found **no cycle above 1 of least period at most 64**.
For period one the inequality on $h$ already fails. For
periods 2 through 64 the [complete log](../research_directions/inverse-error-2026-12-15/checked64.txt)
records 2,283,864,505 suffix keys across the different groups,
3,637,719,586 prefix intervals and 15,695,395 direct replays.
Only one suffix group at a time is needed per worker. The
largest group has 60,901,017 64-bit keys, at $n=63$, $h=41$,
$a=28$, $j=17$. The program also allocates a second copy
during bucketing and an offset directory. A one-bit table
over the entire lower half would require $2^{60}$ bytes.

The [independent test](../research_directions/inverse-error-2026-12-15/check_cyclic.py)
enumerates whole words at small periods, solves the higher
precision congruence and directly tests the top bit along
the prefix. All 382 comparisons of replay counts agreed.
It also checks the actual small state graphs for widths
2 through 19 against searches through period 19 and at
any longer periods observed in those graphs. It recovered
both predicted seven-step cycles at 26 and 51 bits.
These checks were run with the C++ undefined-behavior
sanitizer. The full 64-bit enumeration used an optimized
build. Lean proves the filters and identities, not the C++
enumeration or its output.

**Open question.** Is there any 64-bit cycle avoiding 0 and 1
with least period greater than 64? A computational bound on
periods does not classify every starting value.

## Literature and the choice of representatives

The [book survey](../lean/book/related-work.html#lit-machine)
records the citations. We checked published papers,
preprints and public computation notes using arXiv,
OpenAlex, Crossref, DataCite, the OEIS, Mathematics Stack
Exchange and source repositories. Search terms included
*Collatz modulo an integer*, *bit-limited*, *overflow*,
*64-bit*, *wraparound*, *truncation* and *modular Collatz
graphs*. We followed the code links from the 2019 question
and citations of the 2016 paper. We did not find a proof
or a completed exhaustive check at $w=64$ for the stated
convention. This is a search result with limited coverage.

* [Kannan and Ganesa Moorthy (2016)](https://ijmaa.in/index.php/ijmaa/article/view/971)
  choose representatives $1,\ldots,m$. At $m=2^{w-1}$ their
  short parity-pattern cases concern the same arrows until a
  zero remainder, which they replace by $m$. Our exit test
  makes the distinction material. Their Theorems 2.15 and
  3.9 collect partial cases.
* [Bannis (2019)](https://math.stackexchange.com/q/3203317)
  gives 9- and 11-bit examples on the separate-operation
  clock. Additional cycles occur at 12 and 13 bits, for
  instance $871,1307,1961,2942,1471,2207,3311,871$ at 13.
  [OEIS A323424](https://oeis.org/A323424) counts cycles
  for the separate-operation rule with general modulus.
* [Pirson's answer](https://math.stackexchange.com/a/3204307)
  and [documentation](https://www.opimedia.be/DS/online-documentations/severalgos/3np1-mod-problem-cpp/html/)
  record zero and the odd exceptions through 32 bits at
  byte multiples. [The source](https://bitbucket.org/OPiMedia/severalgos/src/709487efa915622d52b8f3d88556887de968cbfb/3np1_mod_problem/Cpp/lib_3np1_mod/lib_3np1_mod.cpp)
  has a 64-bit routine but the saved outputs we located stop
  at 32. In both specialized routines the visited set starts
  empty. A first return to the least odd state of a cycle
  can be a fresh insertion. The condition `n > start_n` then
  fails and that state has not been entered in the exceptions
  set. Thus an empty list of additional exceptions from this
  test would not certify absence of cycles. Our strict-drop
  check avoids this issue.
* [Laarhoven and de Weger, Theorem 2.1](https://arxiv.org/abs/1209.3495),
  [Monks et al., §6](https://arxiv.org/abs/1204.3904) and
  [Karras and de Weger, Definition 2](https://arxiv.org/abs/2601.15463)
  allow every transition of **some** representative. The two
  successors modulo $2^w$ differ by $2^{w-1}$ since changing
  the representative by $2^w$ increments its image by an odd
  multiple of $2^{w-1}$. Deleting upper-half vertices leaves
  precisely the functional graph of the invariant lower half.
  The published graph results therefore give a link to $T$,
  but strong connectivity of the full graph does not decide
  termination in this subgraph.

## From the machine to a digit of an exact orbit

[The separate digit estimate](digit_frequency.md) studies
the exact shortcut using a second 32-bit computation.
It also gives a necessary condition on a nonterminating
64-bit loop. Every block of 1306 states after its first
step has to include one with bit 31 set.

## One bit and an expanding return

**Theorem.** Exact gains $T^t(x)/x$ are unbounded over
positive starts and finite runs missing bit $k$ throughout
if and only if an $R_k$ lap of some length $1\le p\le2^k$
has $3^h>2^p$, where $h$ counts its odd inputs.
This is the single-position version of the
[common word criterion](twelve.md). Stopping at the first
high value and copying finitely many laps avoid any
analytic hypothesis in this formulation.

For $k=8$ the fourteen-step return from 47 has ten odd
inputs. A single exact copy goes from $6291503$ to
$22674991$ with both ends congruent to 47 modulo 512.
The gain can be arbitrarily large as the starting value
varies. For $k=31$ unbounded gain is impossible, since
an expanding lap must overflow, and any lap with overflow
prevents all-input termination. Applying this implication
uses the earlier compiled 32-bit test. See
[WrapConnection](../lean/Collatz/WrapConnection.lean)
and the [new proof dependencies](../lean/wrap_mod_verification.txt).
A small exact cycle, if one existed, would be a separate
obstruction to unsigned termination, as explained in
[the full criterion](missing_height.md).

## A restriction at arbitrary period

[The sign theorem](wrap_multiplier.md) proves that any
wrapped 64-bit cycle has expanding parity word. On the
least-period lap its multiplier exceeds $11/10$. This
uses a reciprocal sum over the states instead of an
error bound that grows with the period.

## A deadline independent of the period

[The upper interval search](high_band.md) proves sharp
unsigned deadlines of 87 for a first drop and 95 for
a visit below $2^{61}$ from $[2^{61},2^{63})$.
It does not assume a cycle or a period bound. The
95-step witness gives a unique extremal class of
exact starts for three bit positions.

## Three meanings of overflow in the literature

The calculation being certified matters even when two
implementations use a 64-bit register.

* [Ito and Nakano (2009), abstract](https://doi.org/10.1109/ISPA.2009.35)
  describe returning overflows from the FPGA to a host for
  arbitrary-precision verification. The target is the ordinary
  Collatz problem.
* [Georgoulopoulos (2026), §§IV–VI](https://doi.org/10.1109/ACCESS.2026.3749972)
  computes the numerator in a widened datapath and signals
  overflow. Section VI explicitly separates the exhaustive
  single-step test below $2^{20}$ from the extra boundary
  tests and assertions in simulation. Section V suggests a
  useful way to measure a [memory trade-off](modular_screen.md#the-cost-of-the-survivors).
* [Zhou and Zhou (2026), §3.1 and Appendix B.4](https://doi.org/10.5281/zenodo.21844847)
  focus on saturation. The sensitivity check labeled modular
  wrap-around uses $(3x+1)/2\bmod(2^b-1)$ on an overflowing
  odd input. At $b=12$, $x=1365$, this gives 2048 since the
  unbounded numerator is 4096. Here $W_{12}(1365)=0$.
  In particular their component counts are for another map.

See also the [eleven necessary positions](two_missing.md#just-before-an-overflow)
for laps with an overflow at width 64.

The [same-period projection](five.md#preserving-a-lap-under-projection)
shows that a wrapping lap must show at least 60 of
the 63 usable positions at width 64. It lets smaller
width searches impose constraints without a period
bound on the larger machine.
