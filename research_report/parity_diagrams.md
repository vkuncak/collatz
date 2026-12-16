# A diagram on parities, including inverse comparisons

[Chapter 85](../lean/book/Chapter85.html) · [Guide](../guide/binary_transducers.md) ·
[Runs](../research_directions/binary-transducers-2026-12-16/decision/parity.txt) ·
[Axioms](../lean/stream_parity_obdd_verification.txt)

## A change of coordinates

For the exact shortcut $T$ on $0\le x<2^k$ take the input
variables to be $b_i=T^i(x)\bmod 2$ in chronological order,
$i=0,\ldots,k-1$. By [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and the [address construction](count_dates.md) we have used
every $k$-bit string exactly once. Padded zeros in the ordinary
input do not translate to arbitrary extra parity bits.

This is a **re-encoding** of a fixed universe. It moves some
of the computation to the interface. Computing parities from a
given integer still takes logic. In the other direction, to find
the actual integer represented by a path, compute
$$
 x=-3^{-h}C(w)\pmod{2^k},\qquad T^k(x)=(3^h x+C(w))/2^k ,
$$
choosing the least nonnegative residue. Two paths may lead
to the same Boolean node without agreeing in either number.

## Counting the nodes for survival alone

Use the coefficient test $2^i\le 3^{h_i}$ at every prefix,
where $h_i$ is the number of odd inputs to date. This is
**exactly** no drop through step $k$ from a start at least
two, for $2\le k\le447$ by [Chapter 4](drop_scan.md). At
other deadlines the test still has a precise meaning for
coefficients.

At depth $d<k$ the nonterminal nodes of the reduced diagram
without complemented edges in chronological order correspond
one to one to the integers
$$
             0\le h\le d,\qquad 2^d\le3^h<2^k.
$$
Indeed a failed comparison is final and $3^h\ge 2^k$ on a
surviving prefix guarantees success. Within the displayed set,
every count occurs by putting the rises first and distinct counts
have different numbers of successful suffixes. A rise child
has strictly more successful continuations than the fall child,
even if the latter fails immediately, so there is no further
skipping. This uses the parity count theorem in [Chapter 76](survival_machines.md).
Lean proves reachability, distinguishability and dependence
on the next bit (`Obdd.layer_exact`, `Obdd.distinct`, `Obdd.ask`).
The size is the sum of the displayed layer sizes, equal to
**501 at width 64** by `Obdd.parity64`. By summing the
lengths of the intervals, for $\alpha=\log_3 2$ this is
$\alpha(1-\alpha)k^2/2+O(k)$.

## Including smaller visitors

Use the [inverse sieve](inverse_sieve.md), with no initial
residue test. At every step $d$ let $h=h_d$ and $a=\min(j,h)$.
The condition is
$$
               R_a(T^d x)\le75235h-47468d .
$$
Here $R_a$ is the largest score of a path into the given
height with at most $a$ odd steps, including the empty path.
For $k<75235$ the test agrees with the following **exact**
rule. Reject if some visitor arrives strictly sooner, has
at most $a$ rises and has a strictly greater multiplier
(`Obdd.integer_iff`). At $j=0$ the empty visitor suffices
and we recover coefficient survival. For $j\ge k$ we recover
the full comparison without breaking ties, even though we
limit the rivals at a prefix to the number of rises already
seen (`Obdd.all_rivals`).

The state suffices because $R_a$ only uses the height modulo
$M=3^a$. Keep $(h,r)$ with $r=T^d x\bmod M$, initially
$(0,0)$. Take $z=r$ if its parity is the supplied bit $b$,
and $z=r+M$ otherwise. Since $M$ is odd, $z$ is the
height modulo $2M$. Replace the state by
$$
              (h+b,\ T(z)\bmod 3^{\min(j,h+b)}) .
$$
An even step divides the uncertainty $2M$ by two, an odd step
also multiplies it by three. The new digit costs no information
beyond the parity. See `Obdd.move_correct`, `Obdd.at_address`
and `Obdd.layer_bound`. This uses at most $(d+1)3^j$ slots
at layer $d$, and at most $3^j k(k+1)/2$ internal nodes in
all before sharing. Compute the rewards once in
$O((j+1)3^j)$ arithmetic operations using the last odd step
recurrence in Chapter 56. Generate the nodes bottom up, bypassing
equal children and interning every pair of children at each
level. A balanced dictionary adds a factor $O(j+\log(k+1))$
per lookup. A hash table works well in the experiment.

**Verification obligation.** Up to a limit $n<2^k$ with
$k\le447$, it suffices to prove convergence for all accepted
words with addresses from $2^{16}$ to $n$
(`Obdd.check_words`). A least counterexample above the
kernel-checked interval must pass every comparison.
With a separate check on the initial trits one may further
require $R_p(x)=0$ for $p\le75235$ (`Obdd.screened_interval`).
No additional initial test is assumed in the node counts.

## The 64-bit experiment [NoLean]

We count internal nodes reachable from the root after reduction.
The last column is the total number of distinct nonterminal
nodes constructed, including ones unreachable at the end.

| $j$ | Accepted starts | Nodes | Widest layer | Constructed |
|---:|---:|---:|---:|---:|
| 0 | 27,542,195,013,871,668 | 501 | 15 | 501 |
| 1 | 22,178,741,374,475,007 | 754 | 23 | 777 |
| 4 | 19,794,435,133,341,259 | 2,817 | 114 | 5,290 |
| 8 | 16,151,391,531,545,618 | 33,897 | 2,026 | 114,995 |
| 10 | 15,458,413,873,995,545 | 122,537 | 8,884 | 624,286 |
| 12 | 15,107,022,683,661,712 | 385,190 | 32,951 | 3,373,525 |

The [diagram](../research_directions/binary-transducers-2026-12-16/decision/parity_obdd.cpp)
stores a count at each node, multiplying by two per skipped
variable on an incoming edge. A second [calculation](../research_directions/binary-transducers-2026-12-16/decision/parity_dp.cpp)
uses no diagram and no score surrogate. Compute the **minimum**
duration for exactly $a$ odd steps by undoing the last odd step
and trying every trailing run of halvings within
$\lfloor j\log_2 3\rfloor$. Longer durations cannot beat the
empty path. For each budget choose the best multiplier among
these possibilities by exact integer comparison. Propagate
counts of prefixes forwards by multiplication by $2^{-1}$
modulo the new power of three. All 13 counts agree at widths
18 and 64. At 18 bits an additional test checks the answer
for every individual start by direct iteration and integer
predecessor recursion. See the [commands](../research_directions/binary-transducers-2026-12-16/README.md).

The counting calculation is fast. The 12-rise sieve removes
about 45.15% of the no-drop set, still leaving over $10^{16}$
starts. Even perfect Boolean sharing does not pay for running
those paths on. Nothing here extends the [verified interval](drop_scan.md).

## The comparison cannot remove the exponent

At arbitrary lengths use exact multipliers, as above, and
even allow $j$ to vary with the width. The accepted parity
words include every [winner](surviving_words.md), since such
a word already wins at every prefix even with a tie rule.
Every accepted word satisfies coefficient survival. Both
inclusions are in core Lean (`Obdd.live_word` and
`Obdd.contained`).

**Growth consequence [NoLean in this chapter].** The number
accepted is $2^{(\eta+o(1))k}$, $\eta=H_2(\log_3 2)$.
The upper bound follows by counting all words with at least
$\alpha k$ rises. For the lower bound choose any bias
$p>\alpha$ below one. The winners have mass bounded below
independently of $k$ by [Chapter 19](surviving_words.md).
Discard words with more than $(p+\epsilon)k$ rises. Their
mass tends to zero by the law of large numbers. Each remaining
word has mass at most
$[p^{p+\epsilon}(1-p)^{1-p-\epsilon}]^k$.
First let $\epsilon$ decrease to zero and then let $p$
decrease to $\alpha$. This gives the claimed rate without
using an external local estimate. For a finer polynomial
factor see the [comparison with rStation 178](surviving_words.md#comparison-with-the-unweighted-count-nolean).

This limits the algorithm that **enumerates** the survivors
of a full-period test. It is no lower bound on symbolic
algorithms, nor on what a longer deadline can remove.
The fixed integer constants have a finite validity range
and are not used in this last asymptotic argument.
