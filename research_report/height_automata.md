# When is a Boolean observation enough?

[Chapter 70](../lean/book/Chapter70.html) · [Guide](../guide/binary_transducers.md) ·
[Reproduction](../research_directions/binary-transducers-2026-12-16/README.md) ·
[Hardware](../research_directions/binary-transducers-2026-12-16/hardware/README.md)

Given the low $k$ bits of a positive integer $X\ge 2^k$, can a
circuit tell whether $T^k(X)<X$? It has no access to the other bits.
Here $T$ is the exact shortcut, including the division in a rise.
The answer is **yes**, even if there was an earlier drop. We also
determine the smallest finite automaton for a family of related height
tests. This is an application of the suggestion to abstract the
[circuit](sequential_circuits.md) around a question of interest.

## Descent from every lift

**Theorem 1.** Let $h$ count the odd inputs in $k$ steps. For $X\ge2^k$,
$$
 T^k(X)<X\quad\Longleftrightarrow\quad 3^h<2^k.
$$
Only $X\bmod 2^k$ is needed. For $k>0$ equality of the heights is
impossible. When $3^h>2^k$ the multiplier alone forces an increase.

Write $D=2^k-3^h$ and suppose $D>0$. By the verified
[power separation](../lean-mathlib/CollatzAnalysis/PowerSeparation.lean),
$3^h<2^hD$ for $h\ge2$. For all $h$ we have $3^h<2^h(D+1)$,
the remaining cases being immediate. Therefore
$$
 3^h 2^{k-h}<2^k(D+1)\le DX+2^k.
$$
Apply [the envelope](../lean/Collatz/WordGrowth.lean)
$2^k(T^k(X)+1)\le 3^h(X+2^{k-h})$ and cancel. Conversely
$3^h X\le2^kT^k(X)$, and distinct powers with $k>0$ cannot
tie by parity. The lifting identity preserves $h$ for all high parts.

[Rozier and Terracol](https://arxiv.org/abs/2502.00948v5),
Definition 1.1 and (9), ask when a small multiplier can fail to
give a drop. Their example $T^8(7)=8$ with $3^5<2^8$ is outside
our range. Our earlier [coefficient comparison](fall_clock.md)
can use a lower bound on all the intermediate values, for example
before the first drop. Here we use just the **starting value**
and a horizon. This leaves the unrestricted coefficient stopping
time problem open.

**Formal status.** [StreamDescent](../lean/Collatz/StreamDescent.lean)
takes `PowerGap.Separation` explicitly. [StreamDrop](../lean-mathlib/CollatzAnalysis/StreamDrop.lean)
provides the unconditional Mathlib instances, including
`CollatzAnalysis.StreamDrop.descent` and `same_descent`. The power
gap here is the earlier proof using the effective estimate of Lee
Marshall, with the small ranges supplied by integer comparisons.

## Smallest exact decision

For $1\le B\le k$ read exactly $k$ bits of $x$, low bit first, with
high zero padding allowed. Accept iff $T^k(2^k+x)\ge3^B$. The
unread leading one is implicit. If $h$ is the total rise count then
the height is $3^h+c$, $0\le c<3^h$, so acceptance means $h\ge B$.
At $B=\lceil k\log_3 2\rceil$ this is precisely **no drop** in
Theorem 1, on every positive lift. At $B=k-f$ the test asks for a
fraction $1/(2\cdot 3^f)$ of $M(k+1,k)+1$.

**Theorem 2.** After $d$ bits with value $v$, take $r=k-d$,
$h=$ rises in $d$ steps from $v$ and $c=T^d(v)$. The coarsest
exact state at that depth is
$$
 \begin{cases}
 \text{yes} & h\ge B,\\
 \text{no} & h+r<B,\\
 (h,c\bmod 2^r)&h<B\le h+r.
 \end{cases}
$$
In particular, a quotient keeping just the number of rises has
lost information. At $k=4,B=3,d=2$ the prefixes of values 1 and
2 both have one rise but carry 1 and 2. Appending the two bits
of $u=2$ gives opposite answers.

To prove the claim, a continuation of value $u$ contributes the
rise count in $r$ steps from $3^hu+c$. It only needs the low
$r$ bits. All residues there are available, since $3^h$ is odd.
For a nonconstant test the shortest partial continuation forcing
yes has length $B-h$. We can choose a rise at every step, or
follow any shorter choice with only falls. This recovers $h$.
If the answers always agree for two carries with this $h$, their
difference in absolute value is a period of the threshold on
$r$-bit residues. Every nonzero period modulo $2^r$ would also
give period $2^{r-1}$ by doubling. Choose $B-h-1$ rises among
the first $r-1$ steps. Adding $2^{r-1}$ flips precisely the
last parity, contradicting that period.

**Formal status.** `Bands.observes`, `force_iff`, `minimal` and
`exact` prove the test and both directions of equivalence, taking
all natural continuations. `Bands.suffix` reduces them to the
prescribed width. These statements are independent of power separation.

### Counting the states [NoLean]

Let $D'_{d,h,r}$ count distinct carries modulo $2^r$ at fixed
$d,h$ from $0\le v<2^d$. The complete DFA, rejecting other
lengths, has exactly
$$
 1+\sum_{d=0}^k\left(\mathbf1_{d\ge B}+
 \sum_{h=\max(0,B-k+d)}^{\min(d,B-1)} D'_{d,h,k-d}\right)
$$
states. Every possible count at a given depth occurs by the
parity bijection. Nonempty residual languages at different depths
need different suffix lengths. One rejecting sink handles every
empty residual including overlong words. On a promised length,
taking the complement just exchanges the two decisions. With
length checking, count the constant-no states at each depth
instead of the constant-yes ones for strict descent.

| $k$ | $B$ for no drop | Complete DFA | Largest layer without sink |
|---:|---:|---:|---:|
| 4 | 3 | 10 | 3 |
| 8 | 6 | 46 | 10 |
| 12 | 8 | 224 | 54 |
| 16 | 11 | 920 | 216 |
| 24 | 16 | 15,693 | 3,754 |
| 32 | 21 | 249,915 | 54,612 |

## How fast the exact answer grows [NoLean]

Put $\kappa=\log_2 3$. Let $p_*$ be the crossing in $(0,1)$
where binary entropy in bits $H_2(p_*)=\kappa p_*$. Write
$f_*=\kappa p_*$ and $z_*=1/(1+f_*)$.

**Theorem 3.** If $B/k\to\beta$ with
$0\le\beta\le1-z_*(1-p_*)=0.8011024\ldots$, the base-two
logarithm of the DFA size divided by $k$ tends to
$$
 \min(\kappa\beta,1-z_*).
$$
The same limit holds for the largest layer. In particular at
the no-drop threshold, the limiting cost is
$0.49119369\ldots$ bits per step. This is a statement about
the size of a state space. Logic for updating a binary code for
it is a separate cost.

Indeed let $D_{d,h}$ be the same count **without** reduction
modulo $2^r$. By the [fixed-count argument](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
used for [paired machines](paired_transducers.md), if $d\to\infty$
and $h/d\to p$, then
$\log_2 D_{d,h}=d\min(H_2(p),\kappa p)+o(d)$.
This uses the entropy method of
[Leen](https://doi.org/10.5281/zenodo.23268832).
The key further estimate here is elementary:
$$
 \frac{D_{d,h}}{\lceil 3^h/2^r\rceil}
 \le D'_{d,h,r}\le\min(D_{d,h},2^r),
$$
since $0\le c<3^h$. There are only polynomially many summands.
With $d/k\to z$, any live summand has rate at most
$\min(z f_*,1-z,\kappa\beta)$, using the maximum at the
crossing. For the lower bound take $h/d\to p_*$ and
$z$ just below $\min(z_*,\beta/p_*)$. If $\beta>0$ this
allows $h<B$ and $d-h\le k-B$, strictly in the limiting ratios,
and $3^h\le 2^r$. Thus reduction loses nothing at these depths.
Pass to the limit in $z$. For $\beta=0$ the upper bound suffices.

The extremes have a different description.

* **Fixed rise threshold $B\ge1$.** The full count is
  $(3^{B-1}+1)k+O_B(1)$. For fixed $h\ge1$ the carry must be
  prime to three, by the last rise and subsequent halvings.
  Every such carry below $3^h$ occurs for large $d$. Take $h$ rises
  followed by $j$ falls, padding at the front with falls to length
  $d$. The carry is $-2^{-j}\bmod 3^h$. As $j$ runs through one
  period we obtain all units by [Chapter 69](carry_abstractions.md).
  Thus all but boundedly many layers have one yes, one waiting
  state for $h=0$ and $2\cdot3^{h-1}$ waiting states per positive
  $h<B$. Even at the ends the layer sizes are bounded.
* **Fixed allowance $f=k-B\ge0$ of falls.** The full count is
  $\Theta_f(k^{f+1})$ and the maximum layer has order $k^f$.
  A waiting prefix has at most $f$ falls. For the reverse bound
  take $d$ between $k/4$ and $k/3$, $h=d-f$. No reduction is
  needed. Each carry occurs with at most $2^f-1$ witnesses for
  $f\ge1$ by the [collision bound](../lean/book/results.html#r-witness-limit).
  There are $\binom{d}{f}$ words. For $f=0$ there is one all-rise
  waiting prefix at each depth below $k$.

**Open question.** What is the exact exponent for the remaining
fixed ratios $0.8011024\ldots<\beta<1$? The joint distribution
of ternary endpoints modulo a shorter power of two matters there.
The number of possible residues in the two bases separately does
not determine their overlap.

## Shared circuit for the decision

**Theorem 4.** Let $w$ be the least integer with $3^{k-w}\le2^w$.
Start at $(q,c)=(1,0)$. For each bit $b$ compute $s=qb+c$ and
$a=s\bmod2$. Count this rise and update to
$$
 ((3^a q)\bmod 2^w,\; T(s)\bmod 2^w).
$$
After $k$ bits the count is exact. When there are more than $w$
steps **after** an update, there have been fewer than $k-w$
rises including the current one, and both values fit. Once $r\le w$
steps remain only residues modulo $2^r$ matter. This uses a full
$w+1$-bit temporary sum before halving. It is unrelated to the
overflowing process of [Chapter 1A](../lean/book/Chapter01A.html).

[StreamWidth](../lean/Collatz/StreamWidth.lean) proves `Bands.exact_count`.
For the decision, a saturating countdown from $B$ suffices. The
[generator](../research_directions/binary-transducers-2026-12-16/hardware/height.py)
uses $2w+O(\log k)$ registers, $O(k)$ shared ANDs and depth
$O(\log(k+1))$, using the prefix adders of
[Chapter 68](sequential_circuits.md). On odd $s$, write
$T(s)=3\lfloor s/2\rfloor+2$. All high bits of the two products
may now be discarded. Sample the answer after exactly $k$ cycles
following reset. The gate counts below include the counters, control
and reset. The minimum state count gives an asymptotic lower bound
on **registers** of a deterministic machine reading one low bit
at a time, even with external knowledge of the layer.

| $k$ | $B$ | $w$ | Registers | ANDs | Next-state depth |
|---:|---:|---:|---:|---:|---:|
| 16 | 11 | 10 | 29 | 407 | 29 |
| 32 | 21 | 20 | 51 | 853 | 38 |
| 64 | 41 | 40 | 93 | 1,750 | 47 |
| 128 | 81 | 79 | 173 | 3,501 | 55 |
| 256 | 162 | 157 | 331 | 7,014 | 64 |
| 1,024 | 647 | 628 | 1,277 | 28,203 | 82 |

The generator, counts and complexity analysis are [NoLean].
The arithmetic can be checked without building the full transducer
or enumerating its states. See the [core receipt](../lean/stream_bands_verification.txt)
and the [Mathlib receipt](../lean-mathlib/stream_drop_verification.txt).
