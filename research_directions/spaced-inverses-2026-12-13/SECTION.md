# How soon can a rival start in the section?

Write $S=27\mathbb N+20$. Consider a path of $t$ shortcut steps
from $x>26$ in $S$. Require at least two rises before the first
fall and between any two falls. Fix the endpoint and the balance
(number of rises minus number of falls). Let the rival start at
$y$ and take $u$ steps.

**Theorem.** For $u\le t+4$ **or** $9y\le16x$, the complete list
of meetings, in order of increasing $y$, is

| $y$ | $u$ | When |
| --- | --- | --- |
| $x$ | $t$ | always |
| $(4x-2)/3$ | $t+2$ | always |
| $(4x+1)/3$ | $t+2$ | the reference contains $01$ |
| $(16x-14)/9$ | $t+4$ | always |
| $(16x-5)/9$ | $t+4$ | always |

Only the last can supply a different member of $S$. This happens
exactly for $x=27(9m+7)+20$. The extra four steps are $1100$,
going from $27(16m+13)+20$ to $x$ by a first return. Thus
$F(16m+13)=9m+7$ for every $m\ge0$. The rival adds one visit
to $S$. If we also fix the number of visits at times 1 through
the respective end times, only $x$ remains in the displayed range.

For example $1235\to1853\to2780\to1390\to695$ gives $F(45)=25$.
The return itself is an instance of the [affine branch formula](../../lean/Collatz/Lift.lean).
The assertion that it exhausts this competition requires more.

## Proof

A shorter arrival with equal balance is impossible. Remove the
initial difference of lengths from the reference. Its removed
prefix had positive balance by spacing, and the remaining suffix
already maximizes the rise count at its length. A tie at the same
length forces the same start by [dominance](README.md).

Take $u=t+2e$ and cut off the first $2e$ steps from the rival.
Write $z=T^{2e}(y)$. By [the count comparison](DEPTH.md) the
prefix has $e+r$ rises for some $0\le r\le e$, and the remaining
word has $r$ fewer rises than the reference. Use the [exact list](STATES.md)
for $e\le2$. For $e=1$ either $01$ leads to $x$ or $11$ leads
to $3x+2$. For $e=2$ and two prefix rises only $0101$ and
$1100$ lead to $x$. With three rises the residues preclude both
$3x+1$ and $3x+2$. With four rises $z\equiv-1\bmod9$, impossible
by the missing offset $8$. The two surviving four-step words
work exactly as stated, since $x\equiv2\bmod9$.

For the **size** assertion, $z\ge3^r x>26$. The closed set in
[BalanceGap](../../lean/Collatz/BalanceGap.lean) implies every
prefix state is at least 15. On shifted states $v+1$ each fall
therefore costs at most a factor $17/16$ above halving. With
$e-r$ falls we obtain
$$
 4^e 16^{e-r}(z+1)\le3^{e+r}17^{e-r}(y+1),
 \qquad 64^e x\le51^e(y+1).
$$
For $e\ge3$ this forces $9y>16x$. The delay estimate works for
all safe paths from $x>26$ with no section hypothesis. For
spaced words each prefix is uniquely fastest and has the unique
least source at its endpoint and balance.

Finally test each expression modulo 27. The sole surviving formula
requires $16x\equiv185\bmod243$, or $x\equiv209\bmod243$.
The first-return computation for $371\to209$ lifts along the
whole progression, as claimed.

[FiveSources.lean](../../lean/Collatz/FiveSources.lean) proves
all assertions including the visit count. Build with
`lake build Collatz.FiveSources` and check with
`lake env lean CheckFiveSources.lean` in `lean/`.
[Verification](../../lean/five_sources_verification.txt) ·
[Related work on comparison at other clocks](STATES.md#connection-to-earlier-work).

This does not compare arbitrary arrivals with the same number
of visits and **different** balances. The [greedy examples](../word-growth-2026-12-13/GREEDY.md)
show why that further distinction is needed.
