# First agreement at the third landing

Keep the [earlier comparison](README.md). The shortcut map is $T$,
$S=20+27\mathbb N$, and $L$ stops at the next positive visit to
$S$ or 1. Write $\tau_j$ for the total number of shortcut steps in
$j$ jumps. A word is spaced if at least two rises precede its first
fall and separate each successive pair of falls.

## Theorem 3. The second sharp threshold

Fix nonnegative integers $j,d,N$ and rational $R\ge1$. The following
conditions are equivalent.

1. Some $x,y\in S$ have $y>N$, $(x+1)/(y+1)>R$,
   $\tau_j(y)=\tau_j(x)+d$, $L^2(x)\ne L^2(y)$ and $L^j(x)=L^j(y)\in S$.
   Require the word of $x$ through that landing to be spaced. There
   is no spacing condition on $y$.
2. $j\ge3$ and $(3/2)^d>2187 R$.

This characterizes **first** agreement at the third jump by setting
$j=3$. The first feasible delay for $R=1$ is 19. For comparison,
if the second landings may agree then the first feasible delay is
14, and the corresponding constant is 243. At fixed delay the new
restriction divides the supremum of feasible ratios by nine whenever
both problems have solutions. On the index map $F$ replace the
shifted ratio by $(9i+7)/(9k+7)$ with $x=27i+20$, $y=27k+20$.
The spaced path gives a positive index at each of its jumps.

## Theorem 4. A bound on the first meeting from the fall count

Under the hypotheses of part 1 let $r$ count the extra rises from
$y$, and $f=d-r$ its extra falls. Then
$$
  f\ge7,\qquad 3^r(y+1)\ge 2^r(128x+167).
$$
When $f=7$ the displayed size inequality is an equality, the third
landings already agree and
$\tau_3(y)=\tau_3(x)+d$. In particular, remaining apart at the
third landing requires at least eight extra falls.

### Why a finite table suffices

Remove the initial $d$ steps of the rival, leaving the same number
of steps on both paths. For $z=T^d(y)$ let $s$ be the remaining
rise deficit, so $z+2^s=3^s(x+1)+a$. It is positive by the visit
condition and the equal-length comparison. Read the reference
in blocks $1$ and $110$ as in [the state analysis](../spaced-inverses-2026-12-13/STATES.md).
The following certificates are evaluated by the Lean kernel.

* A set of 121 states is closed under every viable transition and
  avoids agreement. Hence none occurs in a path that agrees at the end.
* Nine other states carry a bound $b$ on the number of further
  reference falls needed to force agreement at a positive landing.
  A $1$ step does not increase the bound. A $110$ block decreases
  it by at least one. At bound zero the paths merge on the next rise.
  Once the values agree, the future visits coincide. Subtraction from
  the common total shows that they agree at the **same jump number**.

If $f\le7$, the first $d$ steps have at most $7-s$ falls, and
$d\ge14$ by the earlier theorem. Their last ten steps therefore have
at least $s+3$ rises. By [the suffix rule](../../research_report/rational_digits.md)
these steps fix $z$ modulo $3^{s+3}$, enough to determine $a$
since $x\equiv20\bmod27$. Of the $1024\cdot7$ possibilities for
the ten-bit input and $s$, only the following can avoid both the
closed set and agreement by the second landing.

| Input modulo 1024 | Last ten choices | $(s,a)$ | Bound $b$ | $c$ |
|---|---|---|---|---|
| 807 | 1110110011 | $(4,42)$ | 3 | 167 |
| 815 | 1111010100 | $(3,22)$ | 3 | 194 |

These are necessary candidates. Each has exactly $s+3$ rises.
Consequently $f=7$, the preceding $r-3$ steps are all rises and,
writing $v$ for the ten-step input, $27(v+1)=8(128x+c)$.
Thus $3^r(y+1)=2^r(128x+c)$.

**Why only 167 survives.** The second row forces $z=27x+41$ and
the next seven reference steps to be $1101101$. Those steps give
two visits from $x$ and none from $z$. The resulting values are
$u,3u+2$ with $u\in S$ and the remaining visit counts agree by
`Spread.three_visits`. Thus the initial $d$ steps from $y$ must
already have supplied two visits. No initial rise from $S$ can
return while the sequence of rises continues. The ten steps from
815 modulo 1024 supply only one visit, a contradiction
([the count in Lean](../../lean/Collatz/LastTen.lean)).
The surviving row also [forces a three-step predecessor](MINIMUM.md)
in $S$.

For $f\ge8$ the earlier
estimate $(56/29)^8x\le (3/2)^r(y+1)$ suffices, since
$x\ge47$. This proves Theorem 4. Theorem 3's necessary inequality
follows from $128(x+1)<128x+167$ and $r+7\le d$.

## Construction. Prescribing a shared continuation

For $j=3+k$ choose $r=d-7$. The strict inequality of Theorem 3
gives $r\ge12$. Find $w$ satisfying
$$
  2^rw\equiv21\pmod{27},\qquad
  3^{r+6}w\equiv-146673\pmod{2^{19+3k}}.
$$
These conditions pick one residue class modulo $27\cdot 2^{19+3k}$.
Use $128x+167=3^rw$ and $y+1=2^rw$. The first 19 binary digits
give $x=108263+110592m$. The initial $r$ steps from $y$ are rises
ending at $128x+166$ without any visits. Now compare

| Start | Word | Visit times in this word |
|---|---|---|
| $x$ | 111011101101 | 5, 9, 12 |
| $128x+166$ | 0110011010101001100 | 2, 9, 19 |

At the second visit the first value is strictly smaller. At the
third both equal $520256+27\cdot3^9m$. To see why the extra bits
work, take $v=T^8(x)$ and compute
$2^{15}(v+5)=3^{r+6}w+146673$. The remaining reference word is
$(110)^{k+1}1$, by the same shift by five as in
[Stérin and Woods, Example 47](https://arxiv.org/abs/2007.06979v4).
The first agreement is always at jump three. Every subsequent
landing keeps the time difference. Finally, for $R=a/b$,
$$
 128\bigl(b(x+1)-a(y+1)\bigr)=(b3^r-128a2^r)w-39b.
$$
Its leading coefficient is a positive integer. Taking $w$ large
enough meets both cutoffs and proves sufficiency.

For $r=12$, $k=0$ and $w=10455447$, the pair
$43409790695,42825510911$ reaches $208602273017$ in 12 and 31 steps.
Their second landings are $185424242681$ and $2637144784802$.

## Scope and verification

This applies the rational-base suffix idea to the comparison of two
sources. The [literature note](../related-work-notes-2026-12-12/10-formalizations.md)
credits the underlying representations and the [earlier comparison](README.md)
covers synchronization results. These works supply context. We have
not established priority for the sharp thresholds. The construction
controls relative costs, with no improvement in the known growth
exponent or conclusion about all trajectories.

**Open question** How late can the first common landing occur with
a fixed number of extra falls? The bound of three at seven falls
uses a decreasing integer on a finite set of states. Larger sets
can have cycles. A cycle must preserve the visit accounting as well
as the rise difference to permit arbitrarily late first agreement.

From `lean/` run `lake build Collatz.LaterRatio` and
`lake env lean CheckLaterRatio.lean`. The [27 axiom checks](../../lean/later_ratio_verification.txt)
use only standard Lean axioms. See [the bound](../../lean/Collatz/AgreementLimit.lean),
[the digit test](../../lean/Collatz/LastTen.lean),
[Theorem 4](../../lean/Collatz/LaterGap.lean),
[the infinite family](../../lean/Collatz/ThirdReturn.lean) and
[Theorem 3 in both coordinates](../../lean/Collatz/LaterRatio.lean).
