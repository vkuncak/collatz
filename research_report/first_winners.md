# From multiplier winners to first appearances

[Guide](../guide/first_winners.md) ·
[Chapter 21](../lean/book/Chapter21.html) ·
[Selection](../lean/Collatz/FirstWinner.lean) ·
[Gaps](../lean/Collatz/CopyGap.lean) ·
[Polynomial bound](../lean-mathlib/CollatzAnalysis/PolynomialCopies.lean)

Use $T(x)=x/2$ for even $x$, $T(x)=(3x+1)/2$ for odd $x$.
Fix a deadline $n$ and start all rows $0\le x<N=M2^n$.
A **new height** at time $n$ occurs in the last column and no
earlier column. Its **first row** is the least start giving it
at that time (`FirstRows.First`). A **winner** at time $n$
has the largest multiplier $3^h/2^n$ among all paths reaching
the same height in at most $n$ steps from any nonnegative
integer, with ties going to the least start. Here $h$ counts
odd inputs along the path. Equivalently `Multiplier.Loss` is
false. See [the comparison rules](multiplier_order.md) and
[the sums on one column](height_powers.md).

## Every new height has a winning row

Measure multipliers in units of $2^{-n}$. Let $B_n(y)$
be the best value strictly before time $n$, or zero at $n=0$.
For $n>0$ this is twice `FirstRows.profile (n-1) y`.
Write $y=T^n(x)$ and $H=3^h$.

**Theorem (Lean).** All rows arriving at a new height in
column $n$ have the same number of rises. A row $x<N$ is
first if and only if it wins and $M B_n(y)\le y$.
In particular the new heights are obtained by filtering
the distinct winning heights by this inequality.

For a rival $(v,s)$ with $T^s(v)=y$ and at least the
original multiplier, $3^{h(v,s)} v\le 2^s y$ while $y<MH$
by the [complete-period bound](../lean/Collatz/FirstWinner.lean).
Combining these inequalities puts $v$ inside the table.
Thus any defeat would contradict the time or start rule for
a first row. If two paths to a new height at time $n$ had
different counts, trim an initial segment from the one with
more rises until it has the smaller count. The remaining path
has strictly larger multiplier than the low-count path and
arrives earlier, so its source is in range, a contradiction.
The test $M B_n(y)\le y$ is exactly absence from earlier
columns by `FirstRows.profile_exact`. Given this and a winner,
there can be no smaller tied start, proving sufficiency.
See `first_counts`, `first_profile_iff` and `layer_winners`.

**Example (Lean).** Take $n=4,M=1$. The winners end at
$13,20,80$, and the values of $B$ are $18,24,54$. Only
$80$ is new. In fact $13$ is already in the first column
and $20=T(13)$ (`winner_example`).

## A whole interval of copies

Fix the word by specifying its least start $x<2^n$. Let
$Y=T^n(x)$, $H=3^h$ and $B=B_n(Y)$.

**Theorem (Lean).** If the row wins then $B<H$ and for
$0\le j<M$ the copy $x+2^n j$ is first exactly when
$$
 M B\le Y+Hj.
$$
If the row loses, none of its copies is first. In particular
for $M\ge1$ the **last** copy is first exactly when the word
wins and $H\le M(H-B)+Y$.

Winning depends only on the word. A winner has current
profile $H$, odd, while the previous bound $B$ is even
and no larger. Any earlier path to the same endpoint
has fewer rises, by trimming if necessary. Thus every
earlier path realizing the maximum can be lifted one period
and conversely lowered one period when the original endpoint
is raised by $H$. This preserves the earlier profile
(`previous_lt`, `previous_period`). Apply the first-row test
and the affine shift formula to obtain `earlier_grid` and
`last_copy_iff`. The $Y$ term can matter even when $H-B$
is very small.

Already $M=3^n$ suffices. In the last $2^n$ rows below
$6^n$ the first appearances are exactly the winners.
One consequence (`topRow_bound`) is the following equivalent
form of boundedness of all shortcut orbits. For each **fixed**
positive integer $x$, the last row below $6^n$ congruent to
$x$ modulo $2^n$ must eventually cease to be first and stay
so. The row varies with $n$. This follows from
[the prefix criterion](multiplier_order.md). Establishing
that condition for every $x$ remains open. Boundedness
allows cycles.

## How many periods suffice?

Say $M$ **works** at depth $n$ (`CopiesAll`) if the last
copy of every winning word is first and no losing word
passes this test. For $n>0$, write the multiplier of an
optimal earlier arrival in our units as $B=3^r2^d$,
where $d\in[1,n]$ counts the steps saved. Put $k=h-r$.
On a winner $1\le k\le n$ and $2^d<3^k$ (`gap_data`).

**Theorem (Lean).** A positive integer $M$ works if
$$
 3^k\le M(3^k-2^d)
 \quad\text{for all }1\le d,k\le n\text{ with }2^d<3^k.
$$
In particular $2^n+1$ works, so $4^n+2^n$ starts suffice.
Multiply the displayed bound by $3^r$ and use the last-copy
inequality. The elementary choice follows from $2^d\le 2^n$
and $3^k-2^d\ge1$. The case $n=0$ is immediate
(`covers_all`, `plus_one_covers`).

## An exact minimum at nineteen steps

**Theorem (Lean).** At $n=19$, $M$ works if and only if
$M\ge75$ (`sharp_nineteen`).

For sufficiency the $19^2$ tests on powers pass at 75.
For necessity $x=239$ wins, $Y=244$, $H=3^{12}=531441$,
$B=2^{19}=524288$. Even the trivial arrival at $244$
attains $B$. Checking this last equality by inverse
recursion rules out all stronger earlier competitors.
A same-time defeat would require a smaller start, and
none of $0,\ldots,238$ reaches $244$ at step 19.
Now $74(H-B)+244=529566<H$. Even the last copy would
already have its height present at time zero. These
finite computations use kernel reduction. The proof
does not build a table of $75\cdot 2^{19}$ starts.

## A polynomial bound from two logarithms

**Conditional theorem (Lean).** Given `CollatzAnalysis.RhinTwo`,
$M=2+n^{14}$ works at every depth. In particular the extra
binary digits in the starting range beyond the first $n$
are $O(\log(n+2))$.

For $2\le k\le d$ use the [same hypothesis](../lean-mathlib/CollatzAnalysis/Rhin.lean)
as for consecutive landings, with the opposite sign of the
logarithmic form. In the range $2^d<3^k$,
$$
 1\le d^{14}\log(3^k/2^d)
 \le d^{14}(3^k-2^d)/2^d.
$$
Thus $1+n^{14}$ already covers these pairs. For $k=1$
only $d=1$ can occur and $M=3$ suffices. For $k>d$,
$3^k\ge3\cdot 2^d$. This gives `reverse_gap`,
`polynomial_covers` and `polynomial_copies`.

The estimate is the weakened two-logarithm form of Rhin
(1987) quoted in [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf).
We use the same external input and attribution as in
[the book](../lean/book/related-work.html). No verification
of Rhin's original proof is claimed. The [earlier power-sum
argument](power_limit.md#ordering-the-competitors) ordered
arrivals by rises before time. Here time comes first and
the threshold is exact on complete periods. The count of
periods concerns realization in a finite table. It gives
no bound on the time needed to settle a fixed trajectory.