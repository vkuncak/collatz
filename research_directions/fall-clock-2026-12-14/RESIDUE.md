# A numerical premise for comparing stopping times

[Guide](../../guide/fall_clock.md) · [Report](../../research_report/fall_clock.md) ·
[Conditional Lean theorem](../../lean/Collatz/TerminalOrder.lean) ·
[Exact arithmetic](residue.py) · [Output](residue.txt)

## What is being bounded?

Use $T(x)=x/2$ for even inputs and $(3x+1)/2$ for odd inputs.
For a finite segment $x_i=T^i(x)$ write
$$
 R_t(x)=\frac{2^t x_t}{3^{h_t}x}
   =\prod_{\substack{i<t\\x_i\ {\rm odd}}}\left(1+\frac1{3x_i}\right),
 \qquad h_t=\#\{i<t:x_i\ {\rm odd}\}.
$$
At the first visit to one this is [Roosendaal's residue](https://www.ericr.nl/wondrous/#part3).
His clock counts $h_t$ odd steps and $t$ divisions by two.
With our shortcut there are $h_t$ rises and $t-h_t$ falls.

**Result with external input.** Assume the following finite statement.

> **Delay input.** For each positive $y<2^{64}$, the trajectory
> reaches a value below $2^{20}$ within 2500 shortcut steps.

Then every positive trajectory reaching one has first-arrival
residue **strictly below $4/3$**. The high part of the proof applies
even to a trajectory for which convergence is unknown. The estimate
also holds on every simple segment avoiding 1 as an input under
the same delay input. A segment is simple if its inputs are distinct.
We give details of every numerical bound below. The finite computation
is in Python. The deduction of the stopping-time formula from the
residue inequality is checked separately in Lean.

### Status of the external input

[Roosendaal's delay records](https://www.ericr.nl/wondrous/delrecs.html)
are records for the **ordinary** map. Entry 148 of the
[data](https://www.ericr.nl/wondrous/delays.txt) is
$28\,019\,077\,177\,231\,758\,495>2^{64}$. Its trajectory has 1531
shortcut steps including 925 rises, thus 2456 ordinary steps.
Being a confirmed record entails that all smaller positive starts
have smaller ordinary delay. This implies the stated input with
room to spare. [Rozier and Terracol, proof of Theorem 5.3, p. 17](https://arxiv.org/pdf/2502.00948v5#page=17)
use this same record and delay. Their §6 emphasizes why a
verification of convergence alone would not give a delay bound.

We checked the row and its counts on 14 December 2026. The
downloaded list of 149 entries had SHA-256
`25dab0168d3dafec39a30f3578168b1c19603e0ba836d36f7e89590429269bdf`.
The script needs no download. It replays the cited trajectory.
**It does not certify the completeness of the record table.**
All uses of the input are marked explicitly.

## Why the weak bound was already available

The weak residue question asks for a finite uniform bound on
first-arrival products, ranging over starts that actually reach 1.
Such a trajectory has no repeated input before its first arrival.
The [earlier reciprocal-tail estimate](../../research_report/sections/orbit_code_separation.tex)
with $N=1$ already gives this conclusion. Alternatively, sum the
[Lean count](../../lean/Collatz/ArcCount.lean) over shells
$[32^j,32^{j+1})$. There are at most $4\cdot29^{j+1}$ inputs
in the shell, so for any simple positive segment
$$
 \sum_{\substack{i<t\\x_i\ge32^m}}\frac1{3x_i}
 \le \frac{3712}{9}(29/32)^m.
$$
This bounds the log residue at $m=0$, without the delay input.
[SimpleResidue](../../lean-mathlib/CollatzAnalysis/SimpleResidue.lean)
proves the uniform bound in Lean and applies it to a finite test
for eventual repetition.
It also proves convergence of the reciprocal sum along an escaping
trajectory. Compare [Garcia and Tal](https://doi.org/10.4064/aa-90-3-245-250)
on orbit sparsity. We make no priority claim for the weak bound.

[Roosendaal's stronger conjecture](https://www.ericr.nl/wondrous/residues.html)
is $R\le R(993)=2^{61}/(993\cdot3^{32})\approx1.25314214$.
It remains open here. The reason for aiming at $4/3$ is that it
fixes the ordering of three terminal statistics and is the threshold
in [Nadir's step-ratio test, Theorem 4.3](https://doi.org/10.5281/zenodo.24989605).

## A binary test for a simple high segment [NoLean]

**Claim.** If the $t$ inputs are distinct and at least $X=2^{64}$,
then $\log R_t(x)<601/10000$, using natural logarithms. This claim
does **not** use the delay input.

The key idea comes from Nacerdine Nadir's
[9 December 2026 Zenodo manuscript](https://doi.org/10.5281/zenodo.24989605),
especially §6, Lemmas 6.1–6.3. He pays the accumulated cost on a
block by the increase of an inverse potential and bounds exceptional
odd Syracuse words. His Theorem 6.5 states high-segment estimates
at $2^{68}$ and $2^{71}$, and Corollary 7.1 gives the weak residue
bound. We use his potential coefficient $5/2$ and the harmonic
counting idea. We work directly on binary shortcut words, at a
different threshold, and close the infinite sum by the project's
integer sparsity estimate. Neither the numerical values in his
table nor his Markov contraction are assumed or audited here.

### Paying for a block

Write $q_i=1/(3x_i)$ on an odd input and zero otherwise, so that
$\log R_t\le\sum_{i<t}q_i$. At the start $x_0$ of a block reset
$$
 W_i=x_i\left(\frac5{x_0}+2\sum_{j<i}q_j\right),\qquad W_0=5.
$$
A block of positive length $i$ with $W_i\le5$ pays for itself,
$$
              \sum_{j<i}q_j\le \frac52(1/x_i-1/x_0).
$$
The exact update on even inputs is $W/2$. On odd inputs it is
$$
         \frac{3W+2}{2}\left(1+\frac1{3x_i}\right).
$$
Thus an upper test, valid while the inputs are high, needs only
one number and the next parity. Even a last output below $X$ is
allowed. Round upwards as follows.

* Store $a\ge256W$, initially 1280.
* Form $\lceil a/2\rceil$ on even and
  $\lceil(3a+512)(X+1)/(2X)\rceil$ on odd.
  Both expressions are monotone in the old state.
* For a result $z$ let $r=\max(0,\lfloor\log_2 z\rfloor-8)$
  and replace $z$ by $2^r\lceil z/2^r\rceil$.
  This keeps nine leading bits and preserves the upper bound.

Stop and pay the block as soon as the new state is at most 1280.
Starting from state 1280, let $C_m$ be the number of binary words
of length $m$ surviving every test. Propagate integer multiplicities
along the two updates and discard successful destinations. Therefore
$C_m$ is an exact count for the rounded test. Every survivor starts
odd, since the very first even step passes the test.

### Decomposing a walk

On the shell $2^u\le x<2^{u+1}$ allow $m=\min(288,u-6)$ steps.
Greedily take the first successful block, or just one step if the
word survives all $m$ tests. Restart the test at the next input of
the decomposition. If fewer than $m$ steps remain, leave the rest
as a short final piece. For a surviving start $x$ the extra cost
of the single step, over and above the potential increase, is
$$
 \frac1{3x}+\frac52\left(\frac1x-\frac{2}{3x+1}\right)
 \le \left(1+\frac52\left(1+\frac2{3X}\right)\right)\frac1{3x}
 <\frac{3501}{1000}\frac1{3x}.
$$
The total potential increase telescopes to at most $5/X$ since
the last output of any processed block is at least $X/2$.
The final piece costs at most $288/X$. We have to bound the sum
of $1/(3x)$ over the surviving starts, which are distinct.
At most one odd input can be divisible by three, since its image
is a unit modulo three and the units are forward invariant. Set
aside $1/(3X)$ for that input.

### Counting the remaining starts

For $64\le u<1000$ each surviving word gives one residue class
modulo $Q=2^m$ by the binary parity bijection. For one class in
$[A,2A)$ with $A=2^u$, discard multiples of three. The reciprocal
sum of the remaining class satisfies
$$
 \sum \frac1{3x}\le\frac{2\log 2}{9Q}+\frac2{3A}.
$$
Indeed, write the progression as $A+r+jQ$, $0\le r<Q$.
In each group of three consecutive indices at most two survive.
The first group costs at most $2/(3A)$. For group $p\ge1$ the
cost is at most $2/(3(A+3pQ))$. Bound that term by the integral
of $2/(9Qx)$ over $[A+3(p-1)Q,A+3pQ]$. All included intervals
end at or below $2A$.

For $u\ge1000$ use the previous shell bound at $m=200$, since
$2^{1000}=32^{200}$. The entire numerical inequality, with
$\log2<694/1000$ checked by five Taylor terms beyond the constant, is
$$
\begin{aligned}
 B&=\sum_{u=64}^{999} C_{\min(288,u-6)}
 \left(\frac{2(694/1000)}{9\cdot2^{\min(288,u-6)}}+
              \frac{2}{3\cdot2^u}\right)<\frac{17150}{10^6},\\
 \log R_t&\le\frac{293}{X}+\frac{3501}{1000}
 \left(B+\frac{3712}{9}(29/32)^{200}+\frac1{3X}\right)
 <\frac{601}{10000}.
\end{aligned}
$$
The large-shell estimate counts all inputs in those shells on the
one simple segment. There is no assumption about the path remaining
in any one shell. No independence of successive parities on an
integer trajectory is used.

## From the delay table to a bound for all terminating starts [NoLean]

End the high piece at the first value below $X$. Its inputs are
distinct on a first-arrival trajectory. Now use the delay input
once to get below $2^{20}$, even if the trajectory goes back above
$X$ en route. There are at most 2500 inputs in this middle piece,
all at least $2^{20}$. Its log cost is at most $2500/(3\cdot2^{20})$.
The two log costs sum to less than $r=61/1000$.

For each positive start below $2^{20}$ compute the exact time and
rise count to one by descending to the first smaller input, whose
counts are already known. The base row at 1 is $(0,0)$. A bound
on the loop in the script makes failure explicit. The largest
residue in this table is attained at 993 and is below $1254/1000$.
Since $e^r\le1+r+r^2/(2(1-r))$,
$$
 R\ <\ \frac{1254}{1000}\left(1+r+\frac{r^2}{2(1-r)}\right)
 =\frac{417222311}{313000000}<\frac43 .
$$
For a simple prefix avoiding 1 as an input there are two cases.
If it stays high, the high estimate suffices. Otherwise, under
the delay input and finite base check it extends to a first
arrival, and all the extra product factors are at least one.
A repeated lap on a hypothetical cycle is outside this claim.

### Reproduction

Run `python3 residue.py | diff -u residue.txt -`. This recalculates
the counts through depth 288 and both rational bounds. It also
enumerates all parity classes up to 14 bits directly as a check
on the count recursion. [The script](residue.py) and
[the output](residue.txt) are separate from the Lean proofs.
