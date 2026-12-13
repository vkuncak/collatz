# Large records at almost every bit length

Write $\kappa=\log_2 3$ and $M(k,t)=\max_{2^{k-1}\le x<2^k}T^t(x)$
for the shortcut map. In each row below put
$n=\lfloor(\log_2 k)/c\rfloor$, $t=k+sn$ and
$D=gn+\lfloor n/16\rfloor$.

**Theorem.** Outside a set of $O(X^{1-\delta})$ bit lengths $k<X$
the following statements hold.

* $2M(k,t)>3^k k^{1/d}$.
* At least $2^{D-9}$ distinct $k$-bit starts $x$ have exactly $bn$
  falls in these $t$ steps and satisfy **both**
  $T^t(x)>x^\kappa G^n$ and $T^t(x)>x^\kappa(\log_2 x)^{1/d}$.
* Each fall is followed by at least $q$ rises before the next fall
  or the end. When $q\ge2$, the endpoint and every even input are
  strict records relative to all earlier values on that walk.

| $q$ | $c$ | $b$ | $s$ | $g$ | $G=3^{s-b}/2^s$ | $1/d$ | $\delta$ | Lean |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 4 | 20 | 1 | 3 | 2 | $9/8$ | $1/120$ | $33/320$ | `previous_time` |
| 4 | 21 | 1 | 4 | 1 | $27/16$ | $1/28$ | $17/336$ | `abundant_four` |
| 2 | 20 | 1 | 5 | 0 | $81/32$ | $1/15$ | $1/320$ | `abundant_records` |
| 0 | 54 | 4 | 18 | 0 | $3^{14}/2^{18}$ | $1/13$ | $1/864$ | `abundant_any` |

The individual conclusions and natural density one are
[formalized](../../lean-mathlib/CollatzAnalysis/Excursions.lean)
**without any additional hypothesis**. The integer form of the
exception estimate is `PowerSaving`. If $E(X)$ counts failures,
$E(X)^{16c}\le A X^{16c-(16g+1)}$ from some cutoff onward.
These four properties also hold simultaneously outside a density-zero
set by a finite union. The starts and the times can differ between rows.

The first row improves the earlier
[Fourier argument](../coordinated-climbs-2026-12-13/DENSITY.md)
at its original time $k+3n$, replacing $2^{n-7}$ witnesses and
$O(X^{49/50})$ exceptional lengths by $2^{2n+\lfloor n/16\rfloor-9}$
and $O(X^{287/320})$. That proof additionally fixed a fall in
every twenty-step block. The new construction permits variable spacing
and a long first interval with no falls.

## 1. The choice of words

Use the [counting theorem for a shared prefix](HASH.md) with
$P=sn+2$, $L=(c-s)n$, $m=k-L-2$.
We start with $1^m01^{P-1}$. The suffix needs $bn-1$ falls.
Choose $bn-1$ slots from $u=(a+1)bn+q$ slots and write $01^q$
in each chosen slot, $1$ elsewhere. Here $a=12$ for the first
three rows and $a=8$ for the last. The words are distinct since
their blocks start with different letters. Their length is

$$
u+q(bn-1)=(a+1+q)bn=L.
$$

Thus $c=(a+1+q)b+s$. The common period is exactly $2^{cn}$.
The very long prefix makes it possible to use the same multiplier
to absorb the random shift in the counting theorem.

[Spacing](../../lean/Collatz/Spacing.lean) proves the record
property by a reusable rule. For every interval $[i,j)$ ending
at an even input or at the endpoint, each fall has room for its
$q$ rises. Hence $(q+1)e\le j-i$ for the number $e$ of falls
in the interval. This condition composes at every cut between
blocks. For $q\ge2$ and $i<j$ we get $3^{j-i-e}>2^{j-i}$,
so $T^j(x)>T^i(x)$. Conversely the interval condition enforces
the spacing. Start the interval at a fall and end it at the next
one or at the endpoint.

## 2. How many choices suffice?

Here is a certificate involving only integers. If $a,b\ge1$,
$(a+1)b\le64$, $s>0$, $q\le960$, and

$$
 2^{12(s+g)+1}a^{12ab}\le(a+1)^{12(a+1)b},
$$

then for $n\ge960$ we have
$64\binom{u}{bn-1}\ge2^{sn+D}$. The certificate is the same for
all three rows with records.

Indeed the largest term of $(1+a)^{(a+1)r}$ occurs at $r$ choices
of the 1, by comparing adjacent terms. Multiply the largest term
by $(a+1)r+1$ to bound the whole sum. With $r=bn$, the certificate
and a twelfth power comparison give

$$
 ((a+1)bn+1)\binom{(a+1)bn}{bn}
 \ \ge\ 2^{(s+g)n+\lfloor n/12\rfloor}.
$$

For $n\ge960$ we have $64n+1\le2^{\lfloor n/48\rfloor}$ by induction
on the quotient. Reserving one fall costs at most a factor $a+1$
by the adjacent binomial identity. These steps are in
[Binomial](../../lean-mathlib/CollatzAnalysis/Binomial.lean).
[Spaced](../../lean-mathlib/CollatzAnalysis/Spaced.lean) counts
the words. No factorial or search at large $n$ is evaluated.

## 3. Averaging over actual lengths

Let $N$ be the number of choices. Each period has at most a
fraction $8\cdot2^P/N\le2^{11-D}$ of failures at multiplicity
$N/2^{P+1}\ge2^{D-9}$. The finite statement holds for **every**
period starting at $C>cn$. See
[Supply](../../lean-mathlib/CollatzAnalysis/Supply.lean).

The range $2^{cn}\le k<2^{c(n+1)}$ consists of $2^c-1$ complete
periods. The weighted count $2^D E(2^{cn})$ is at most a constant
times $2^{cn}$ by induction, since the weight increases by at most
$2^{g+1}$ per band and $c\ge g+2$. Rounding the cutoff up to
the next band boundary costs at most another constant. Hence
$\delta=(16g+1)/(16c)$ works. See
[Density](../../lean-mathlib/CollatzAnalysis/Density.lean).
The large threshold and constants come from transparent uniform
estimates. They are unsuitable for predicting the first success.

## 4. Back to the two scales of growth

The product lower bound gives $T^t(x)\ge x(3/2)^k G^n$.
Use $x<2^k$ for the individual claim, $x\ge 2^{k-1}$ for $M$.
The comparison with logarithms uses $3^{53}>2^{84}$ to verify
$960d\log_2 G\ge961c$ in all four rows. Consequently
$n\log_2 G\ge c(n+1)/d>(\log_2 k)/d$ for $n\ge960$.

This sharpens a deterministic **lower** bound for the fixed-time
maximum. See [the literature review](LITERATURE.md) for the
distinction from a maximum along one trajectory, from typical
starting values and from stochastic models. [The hashing note](HASH.md)
identifies the outside ideas in the proof. We make no priority claim.
Our gains are powers of the logarithm of $x$. To improve the exponent
of $x$ itself by this method we would need successes for $k=O(n)$
with suitable constants. Every one of those early lengths could still
be exceptional.

[The inverse comparison](SECOND.md) holds on these very witnesses.
It adds unique minimality of both time and source for every shortcut
prefix at matching balance.
