# The sharp correction between visits to 20 modulo 27

[Guide](../../guide/return_charge.md) · [Report](../../research_report/return_charge.md)
· [Period bounds](PERIOD.md) · [Example checker](check_sharp.py)

## Statement for a single path

Take $x>0$ with $3\nmid x$. Follow the shortcut $T$ for $t>0$
steps to $y$, with $q$ odd inputs. There is no visit to
$S=20\bmod27$ strictly between the endpoints. Define
$$
 B=2^t y,\quad Q=3^q x,\quad
 E=1-Q/B,\quad L=\ln(B/Q).
$$
Thus $E$ is the fraction of the endpoint due to the added ones.
$L$ is the logarithmic correction to the multiplier.

**Theorem.** Some input $w=T^i x$ with $0\le i<t$, before any
step from 26 back to 26, satisfies
$$
                B(w-1)< Q(w+1).
$$
The cut can be at the input of the first such step. For any lower
bound $m>1$ on the eligible inputs this implies
$$
            (m+1)E<2,\qquad (m-1)L<2.
$$
Both constants are optimal even on first returns from $S$ to
$S$ whose entire paths stay above an arbitrarily large threshold.
No cycle assumption or interval verification enters.

## Two comparisons that travel with the path

Here is the [elementary proof](../../lean/Collatz/Anchor.lean).
Partway along the path write $P=2^j$, $R=3^s x$ for $s$ rises
and $z=T^j x$. Put $v=z\bmod27$, $b=z\bmod2$, $k=1+2b$.
The next value $z'$ has $2z'=kz+b$. The new residue is
$v'=14(kv+b)\bmod27$. The tables are

| $v$ | $D(v)$ | $e(v)$ |
|---|---:|---:|
| 1, 7, 10, 16, 19, 25 | 8 | 2 |
| 2, 5, 11, 14, 20, 23 | 16 | 2 |
| 8, 17 | 28 | 2 |
| 4, 22 | 14 | 1 |
| 13 | unused | 1 |
| 26 | unused | 2 |

The first comparison, needed only off 13 and 26, is
$$
                   8Pz<8R+P D(v).
$$
It starts true and is preserved because on a step with
$v'\notin\{13,20,26\}$ we have $v\notin\{13,26\}$ and
$kD(v)+8b\le2D(v')$. A step from 26 stays there or goes
to 13, and from 13 we enter 20 regardless of parity. Whenever
the first comparison is needed, no self-step at 26 has occurred.

The second comparison retains an actual input $w$ as cut,
initially $x$,
$$
                 P(2z+e(v))(w-1)<2R(w+1).
$$
On a step before the last, it passes to the next state with
the same $w$ if $2(b+e(v'))\le k e(v)$. Whenever this fails
and $v'\ne20$, the step is even, $v\notin\{13,26\}$ and
$D(v)\le16$. The first comparison gives $2P(z'-1)<R$.
Take $w=z'$ and the second comparison holds again. This is
the only way we change the cut. Both table tests are checked
on all 36 unit and parity pairs by `Anchor.cases27`.

At the last step use zero in place of $e(v')$. This always
works, since $2b\le k e(v)$. The resulting strict inequality
is the theorem. Dividing gives the bound for $E$, and
$\ln(B/Q)\le B/Q-1$ gives the bound for $L$.

The [earlier proof](../landing-dynamics-2026-12-12/CYCLES.md)
added a charge for the last climb to a charge for its exit.
The present argument carries the unused part of the shifted
value through the exit. This improves $3.5/m$ to $2/(m-1)$
for $m\ge3$. The earlier estimates for 90 and 96 used only
large $m$. The local change leaves the growth estimates for
successive windows to be established separately.

## A family approaching both limits

For $n\ge1$ put $r=2n+4$. Choose $c=9+27d$ so that
$$
                3^n c+2\equiv2^r\pmod{2^{r+2}}.
$$
There is a unique residue for $d$ since its coefficient is odd.
Start at $x=2(1+4^n c)$ and put $m=1+3^n c$.
The word $0(10)^n1^r00$ is a first return. The first fall
takes residue 20 to 10, each pair takes $4z+1$ to $3z+1$
and ends at residue 1, and the last climb visits 2, 17, then
26. The congruence gives $m+1=2^r(4b+1)$. At the end of the
climb $3^r(4b+1)-1$ is divisible by four since $r$ is even.
The final two falls take us to 13 then 20. The minimum $m$
occurs at time $2n+1$. In particular even the endpoint is
at least $m$, since $3^r\ge4\cdot2^r$.

Here $t=4n+7$, $q=3n+4$ and
$$
  B/Q=\frac{m+1-(2/3)^r}{m-1+(3/4)^n}.
$$
It follows directly that $2(1-(3/4)^n)\le(m+1)E<2$.
Since $E\le L$ and $m\ge3^n+1$, the normalized logarithm
$(m-1)L$ also tends to two. The [core proof](../../lean/Collatz/AnchorSharp.lean)
rules out any smaller rational coefficient in the first bound.
[The analysis proof](../../lean-mathlib/CollatzAnalysis/LogCut.lean)
rules out every smaller real coefficient in the second one.

For $n=1$ the least solution gives $11090\to11846$ in 11 steps,
with minimum 4159. The [short checker](check_sharp.py) verifies
the parities and exact fractions for six examples. At $n=50$
the normalized fraction is about $1.99999943367834$. The examples
show sharpness on paths with growing minima. They need not close.

## What a short period would force

A closed shortcut path of length $P$ with minimum $x\ge M>1$
and $x>32$ has $O$ odd inputs and $J$ visits to $S$.
Rotate it to a visit and add the logarithmic bounds on its
successive first returns. The endpoint logarithms cancel, giving
$$
              (M-1)(P\ln2-O\ln3)<2J.
$$
Take $M=2^{71}$. Two [Farey comparisons](../../lean-mathlib/CollatzAnalysis/ShortLap.lean)
give the following exact consequences.

| $P$ strictly below | $P\ln2-O\ln3$ strictly above | $J$ at least |
|---:|---:|---:|
| 539,722,056,247 | 1/1,113,020,000,000 | 1,060,710,159 |
| 217,976,794,617 | 1/181,500,000,000 | 6,504,637,029 |

The first row gives the more useful dichotomy. The second range
is already excluded under the separate odd-count hypothesis
discussed in [the three-pair calculation](COUNTS.md).
These are implications for paths with a given minimum.
[Bařina’s verification](https://doi.org/10.1007/s11227-025-07337-0)
would supply that lower bound for any nontrivial cycle.
Neither row gives an upper bound on $P$. The universal
[bound on landings](PERIOD.md) uses a different argument.

## Scope and replay

This extends the project’s residue calculation. The multiplication
of step ratios on cycles and continued-fraction barriers are
classical, as in [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html).
[Halbeisen and Hungerbühler](https://doi.org/10.4064/aa-78-3-227-239)
study optimal words for a fixed density on rational cycles.
[Rozier and Terracol](https://arxiv.org/abs/2502.00948) compare
net multipliers with changes of actual values. Here a fixed
forbidden interior residue leads to an optimal local correction
constant on integer paths. We do not assert priority over all
other work.

Run `python3 -I -S check_sharp.py` in this directory for the sample
calculations. For the proofs see the [core](../../lean/anchor_verification.txt)
and [Mathlib](../../lean-mathlib/log_cut_verification.txt) checks.
No native reduction or new axiom enters these results.

**Open question** Can two successive returns both approach the
sharp local coefficient after normalization by the same minimum?
A bound on one return alone cannot use the fact that its endpoint
must start the next one.
