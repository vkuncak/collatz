# After the last guarded step

Use the notation of [RUN.md](RUN.md). Here $R$ is either
`SingleClass.R` or `Selected.direct.retainedStep`, $N$ its normalization,
and $R=N\circ F$. Write $C(k)=27k+20$. Take

$$
 j_0=B(8^r a),\qquad r\ge1,\qquad a>0,\quad 8\nmid a.
$$

The last guarded step leaves $j_r=R^r(j_0)=B(9^r a)$. Its common
image with $A(9^r a)$ and the corresponding shortcut value are

$$
 f=F(j_r)=9^{r+1}a-1,\qquad X=C(f)=3^{2r+5}a-7.
$$

Put $M=27\cdot8^{r+1}a$, $W=27\cdot9^{r+1}a=X+7$. The original
thresholds remain

$$
 x_0=C(A(8^r a))=M-7,\qquad Y_0=C(j_0)=192x_0+149.
$$

The clocks to $X$ are $3r+3$ from $x_0$ and $3r+9$ from $Y_0$.
Indeed every $C(B(q))$ reaches $243q-7$ by 100000000, and the
guarded transitions each add 101 on the original trajectory.
These clocks follow $T$, without restarting at each representative.

We give an exact descent test with arbitrarily large intervening
landings, a separate comparison with five smaller retained sources,
and a limitation of those comparisons.

## 1. A contracting segment followed by another long odd run

Suppose the word at $X$ begins

$$
 0(10)^s 111\,1^\ell 0\delta,\qquad
 s,\ell\ge0,\quad \delta\in\{0,1\}.
$$

Every choice occurs for each $r$. It picks a single binary class
of $a$ modulo $2^{2s+\ell+6}$ by parity coding and the odd
coefficient in $X$. The first bit forces $a$ odd.

**Exact test.** If $\ell\ge s+3$, then $L(X)>X$ and

$$
 R^{r+1}(j_0)<j_0
 \quad\Longleftrightarrow\quad
 P:= (9/8)^{r+1}(3/4)^{s+1}<4^{1-\delta}. \tag{1}
$$

In particular, for $s\ge\lceil(r+1)\log_{4/3}(9/8)\rceil$
both choices of $\delta$ descend in the compressed map. At fixed
$r,s$ this includes families with $L(X)/X$ arbitrarily large.

**All continuations of a shorter prescription.** If

$$
 s\ge\lceil(r+1)\log_{4/3}(9/8)\rceil+7, \tag{2}
$$

the prefix $0(10)^s111$ alone suffices. Either $R^{r+1}(j_0)<j_0$,
or $R^{r+1}(j_0)=R(j')$ for a positive $j'\in H$ with $j'<j_0$.
Thus the certificate uses the original threshold for **both**
choices of the retained set. The unconditional part of this statement
concerns all continuations of the specified prefix.

### Calculating the next return

After $0(10)^s$ the value is
$v=1+(3/4)^s(X/2-1)$, since the word 10 acts by
$v\mapsto(3v+1)/4$. The initial halving gives residue 10, and
the pairs go through 2 to 1 modulo 27. All actual values at the
pair boundaries are greater than 1. The next three odd steps go
through 2 and 17 to 26. Write $v+1=2^{\ell+3}w$ with $w$ odd.
The further odd steps remain at residue 26 and $0\delta$ goes
through 13 to 20. Hence the first return is exactly

$$
 z=L(X)=\frac{3^{\ell+3+\delta}w-1}{4}
       =\frac{27}{32}3^\delta(3/2)^\ell(v+1)-\frac14 .
$$

For $\ell\ge s+3$, using $v+1\ge(3/4)^sX/2$ gives
$z+1/4\ge(729/512)(9/8)^sX$, so $z>X$.

The [single-class formula](../odd-landing-2026-12-12/UNIVERSAL.md)
applies when $\ell+\delta\ge1$. Indeed $v\equiv1\pmod3$ and
$2^\ell w=(v+1)/8\equiv1\pmod3$. Thus the exponent of two used
by that formula is $\ell+2\delta-1$, giving the representative

$$
 y=72\cdot4^\delta(v+1)-43,\qquad j'=(y-20)/27.
$$

It satisfies $F(j')=g=(z-20)/27$. If $z\ge X$ then $j'\in H$,
since $g$ is the target of the nondecreasing step from $f$. The
even index $f$ is omitted by both rules, so $R(j_r)=N(f)=j'$.

### The exact comparison, including the additive terms

Let $D=4^{1-\delta}$ and $\rho=(3/4)^{s+1}$, so $P=\rho W/M$.
Then

$$
 \frac{D(Y_0-y)}{192}
 = DM-\rho(W-9)-(6D+3).
$$

If $P\ge D$ the right side is negative. If $P<D$ it exceeds
$-(6D+3)$. Also $\rho(W-9)$ is an integer divisible by 27.
Indeed $W-9=X-2$ is divisible by 9, and
$\rho(W-9)=3(v-1)/2$ is integral. Thus the displayed quantity
is a multiple of 27 minus $6D+3$, where the latter is 9 or 27.
The strict lower bound therefore implies nonnegativity. Equality
would give the same first return from $Y_0$ and $y$, impossible
because $4L(Y_0)+1$ has 3-adic valuation 3 while $4z+1$ has
valuation $3+\ell+\delta\ge4$. This proves (1).

### Removing the length condition on the second run

Under (2) one has $P\le(3/4)^8$. Whenever the representative above
exists it is therefore smaller than $Y_0$. It remains to handle
returns with $z<X$, since normalization then follows $f$ to $g$
and can skip the representative. Two actual first-return paths
give membership in $H$ even in this situation.

| Condition | Source $p$ | Word from $p$ to $z$ |
|---|---|---|
| $\delta=1,\ \ell\ge4$ | $12v+8$ | $00\,1^{\ell+3}00$ |
| $\delta=0,\ \ell\ge8$ | $18v+2$ | $0000\,1^\ell 01$ |

Here $v\equiv1\pmod{27}$ since $s\ge1$. The first two halvings
in the first row give $3v+2$, and the four in the second give
$9(v+1)/8-1$. These formulas verify the runs and final steps.
The paths from residue 20 reach 5 and 8, respectively, by the
initial halvings. They then enter 26 by odd steps before the
final passage through 13 to 20. Both slopes exceed one, already
$3^7/2^{11}$ and $3^9/2^{14}$ at the respective thresholds.
Thus $p\in S$ and $p<z$, proving $j'\in H$. Since $z<X$,
$R(j_r)=N(g)=R(j')$.

In the other cases $\ell\le3$ for $\delta=1$ or $\ell\le7$ for
$\delta=0$. Using $3(v+1)/2=\rho(W-9)+3$ gives

$$
 z+1/4\le\frac{19683}{2048}(PM+3)<M-27/4
$$

by $M\ge1728$ and $P\le(3/4)^8$. Thus $z<x_0<X$.
In particular $R(j_r)=N(g)<j_0$, since $g<A(8^r a)$ and
$N(g)\le192g+147$. This last bound follows by skipping only
decreasing steps before retaining the input or applying the
single-class bound. This finishes the proof of (2).

## 2. Five smaller retained sources independent of the run length

A different certificate uses the indices
$B(c\cdot8^{r-1}a)$ for $c\in\{1,2,3,4,6\}$. All belong to
$H$ and all are strictly below $j_0$. Apply $9+3(r-1)$ shortcut
steps to the corresponding $S$ values to reach $c(X+7)/9-7$.
With the additional steps in the table we obtain the five
comparison states $Y_c$.

| $c$ | Extra steps | $Y_c$ |
|---:|---:|---|
| 6 | 1 | $X-3$ |
| 3 | 0 | $(X-14)/3$ |
| 2 | 1 | $(X-23)/3$ |
| 4 | 2 | $(X-8)/3$ |
| 1 | 0 | $(X-56)/9$ |

The extra words are 1 and 10 respectively for one and two
steps. A common future of $X$ and any $Y_c$ proves the desired
implication of convergence from a smaller retained source. It
does not require the meeting value itself to be small.

**A certificate for arbitrary continuations.** If $X$ starts
with 011010000, then after nine steps the states from $Y_3,Y_1$
are $3V+2,(V-2)/3$, respectively, where $V=T^9X$. The following
argument applies to any such pair. Write $V+1=2^h d$ with $d$
odd. All three states take $h$ odd steps, since their shifted
values are in ratios $3,1,1/3$. With $E=3^h d$, the states are
then $3E-1,E-1,E/3-1$. If $E\equiv3\pmod4$, the first two
agree after 00 and 01 respectively. If $E\equiv1\pmod4$,
the last two agree after 00 and 01 respectively. Thus the
comparison succeeds for every $h$, without a fixed clock bound.

**Finite cover.** Among the $7\cdot2^{18}$ possible first 21 parity
bits of $X$, the following test certifies $936\,778$ classes
(over 51 percent) for every $r\ge1$. The only forbidden initial
three bits are 101, equivalent to $8\mid X+7$. All other words
select actual classes of $a$ modulo $2^{21}$ with equal relative
frequency. No independence between the comparison paths is used.

For each path maintain exact integers $d,K$ satisfying
$3^{\max(-d,0)}Y=3^{\max(d,0)}X+K$ at the current clock. On
reading parity $p$ of $X$, the parity $q$ of $Y$ is $(p+K)\bmod2$.
With $d'=d+q-p$, substitution gives

$$
 2K'=3^{q+\max(-d',0)-\max(-d,0)}K
       +q3^{\max(-d',0)}-p3^{\max(d',0)} .
$$

Stop at $(0,0)$ for any path, or at the simultaneous occurrence
of $(1,2)$ and $(-1,-2)$ on two paths. These are exactly the
identity and the two neighbors above. The first test accounts
for 899,095 words, the second for 37,683, leaving 898,230
unmarked. These are counts for the stopping rules with the first
test given priority.

## 3. A family on which all five comparisons are delayed

For each $r\ge1$ set $D=2r$ and impose

$$
 X+1\equiv3\cdot2^D\pmod{2^{D+2}}.
$$

This gives one class of $a$ with $v_2(a)=1$. We can also insist
on $3\nmid a$ by taking one of its first two positive members.
The first $D$ steps from $X$ are odd and the next two are 01.
The path reaches 26 after two odd steps, stays there through
the run and lands at
$z=[3^{D+1}(X+1)/2^D-1]/4>X$. The index $f$ is 1 modulo 4,
so both maps skip it in favor of the representative
$y=192X+149$, using $2^{D-1}w=(X+1)/6\equiv2\pmod3$ with
$w=(X+1)/(3\cdot2^D)$. This is above $Y_0$, and the resulting
index $192f+147$ is outside the $B$ family since
$v_2(192(f+1))=7$.

There is no equality $T^i X=T^jY_c$ with **both** $i,j\le D$,
even allowing unequal clocks. Write $Y_c=(X+K)/3^e$ from the
table. For $m=\max(i,j)$, multiplying the equality by $2^m3^e$
gives a difference of leading coefficients

$$
 2^{m-i}3^{i+e}-2^{m-j}3^o,
$$

where $o$ counts odd inputs from $Y_c$. This is nonzero except
possibly when $i=j$ and $o=i+e$. The latter is impossible for
$e>0$. When $e=0$ the start $X-3$ is even, so equality of the
coefficients requires $i=j=0$, when the values already differ.
The numerator offset in a shortcut word of length $t$ is at most
$3^t-2^t$, attained on all odd inputs. Hence the equality would
force

$$
 X\le(|K|+2\cdot3^e)3^m\le74\cdot3^D,
$$

contrary to $X=3^{D+5}a-7$. With $a<2^{D+3}$ the delay is at
least a constant times $\log j_0$. This obstruction concerns
only the named comparison states and the indicated clocks. It
does not exclude other smaller sources or later meetings.

Run `python3 -B check_exit.py` for the
[exact 21-bit cover and sample replays](check_exit.py). The run
identities and delay bounds above apply to all stated parameters.
