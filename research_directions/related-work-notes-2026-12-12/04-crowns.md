# 4a. Checks on primes, crown visits and waiting times

This supplements the [coordinate analysis](04-williams.md) of Jennifer
Williams, [*A Coordinate System for Collatz Dynamics*](https://arxiv.org/pdf/2607.01718v1).
Numbered references below refer to that version. We use her full map $C$,
which halves an even input and sends an odd input to $3n+1$.

## What the prime obstruction covers

Row $k$ of the odd skeleton $L_\lambda$ consists of
$\lambda 2^a3^b-1$ with $a+b=k$, $a\ge1$ and $b\ge0$.
For $\lambda=1$ and $k\equiv2\pmod4$ with $k\ge6$, every entry
is composite, as claimed in Theorem 4.1. Even $a,b$ give a difference
of squares with both factors greater than one. Odd $a,b$ give
$a\equiv b\pmod4$, so $2^a3^b\equiv1\pmod5$ since $3$ is the inverse
of $2$ modulo 5. The entry exceeds 5. At $k=2$ the two entries are
the primes 3 and 5.

The uniqueness in Theorem 4.2 and Corollary 4.3 is relative to those
two tests. For odd $k$ all $k$ positions escape them. For $4\mid k$,
exactly the $k/2$ odd values of $a$ escape them. An extra elementary
test tightens these counts. For $b>0$, if $g=\gcd(a,b)>1$ then
$2^a3^b-1=u^g-1$ with $u\ge6$. It factors nontrivially. For $b=0$
one can discard composite $k$ by the usual Mersenne factorization.
Thus for $k\ge3$ the number surviving these tests is

$$
\begin{cases}
0 & k\equiv2\pmod4,\\
\varphi(k) & k\equiv0\pmod4,\\
\varphi(k)+[k\text{ is prime}] & k\text{ odd}.
\end{cases}
$$

Here $\varphi$ is Euler's totient, counting the $1\le a<k$ with
$\gcd(a,k)=1$. A survivor may still be composite.

Using the paper's SymPy primality test reproduces Observation 6.3
through row 300. The rows with no primes among the multiples of four
are $84,100,116,156,176,184,188,200,252,284,300$. The odd ones above
1 are $149,165,261$. Above $2^{64}$, a positive result from this test
is a probable-prime classification. The composites in the listed rows
are sufficient to certify those particular absences. Establishing
exhaustiveness by proof would also require a certified prime in every
other eligible row. The Figure 4 proportions for rows 1 through 20
are $69/210$ for $L_5$ and $29/210$ for $L_{59}$, within the deterministic
range. The prime number theorem alone gives no asymptotic prime count
on this thin family.

## An infinite covering for nonsquare parameters

Remark 4.7 describes how the two original tests extend to other
skeletons. Additional prime divisors give a different phenomenon.
For every nonnegative integer $m$, let

$$
\lambda=45410711+257887110m.
$$

Then $\lambda\equiv5\pmod6$, and $\lambda\equiv8\pmod{13}$ makes
it a nonsquare. **Every positive row divisible by 1200 is prime-free**
in each of these skeletons.

For the proof, write $2^a3^b=3^k(2/3)^a$. In each column of the table
$3^{1200}\equiv1\pmod p$ and $\lambda\equiv(3/2)^u\pmod p$.

| $p$ | 5 | 13 | 97 | 17 | 401 |
|---|---:|---:|---:|---:|---:|
| Order of $2/3$ modulo $p$ | 2 | 4 | 8 | 16 | 16 |
| $u$ | 0 | 1 | 3 | 7 | 15 |
| $\lambda\bmod p$ | 1 | 8 | 64 | 5 | 268 |

The classes $0\bmod2$, $1\bmod4$, $3\bmod8$, $7\bmod16$ and
$15\bmod16$ cover every $a$. The corresponding prime divides the
entry, which exceeds 401. The progression step is six times the
product of the five primes. More generally the Chinese remainder
theorem lets us choose a skeleton for any prescribed row class
$k\equiv c\pmod{1200}$ by replacing the target in each column by
$3^{-c}(3/2)^u$ and imposing $\lambda\equiv5\pmod6$.
Taking $\lambda>401$ suffices. This construction varies $\lambda$.
Williams's Question 6 about additional prime-free rows for
$\lambda=1$ remains open here.

## Three different ways to count visits

The distinction matters for Observation 6.1 and Figure 5.

* A **crown value** is an actual orbit value $c\equiv0,8\pmod{12}$.
  Its label is $\lambda=(c+2)/2$.
* The **containing triangle** of $n$ is determined by Theorem 2.13.
  Strip all factors 2 and 3 from $n+1$ for odd $n$, or from $n/2+1$
  for even $n$. The result is $\lambda$, with crown $2\lambda-2$.
* Section 6.5 also assigns the label of the **next crown** to an
  orbit position. This requires an extra terminal convention.
  No positive orbit visits the value zero, and the terminal cycle
  $1,4,2$ contains no crown values.

For example, through its first visit to one, the orbit of 27 encounters
the eight crown values

$$
668,3644,4616,488,92,80,20,8.
$$

Their labels are $335,1823,2309,245,47,41,11,5$. Appending label 1
at termination gives the nine labels reported in Section 6.2.
Direct application of the triangle partition gives 21 distinct labels
on this orbit, including 7 at the very first point. Restricting to the
odd points gives 14 distinct labels.

There is an exact count for literal visits to positive crowns divisible
by 12. After the first odd input every subsequent value is a unit
modulo 3. Thus these crowns appear only in the initial halvings, each
at most once. Their number from $n$ is

$$
[3\mid n]\max(0,v_2(n)-1).
$$

Its average over $1\le n\le X$ is

$$
\frac1X\sum_{j\ge2}\left\lfloor\frac{X}{3\cdot2^j}\right\rfloor
=\frac16+O\left(\frac{\log(2X)}{X}\right).
$$

At $X=10^7$ the sum is $1,666,654$. With an added terminal label
1 on every orbit the mean becomes $1.1666654$, consistent with
the reported $6.4\%$ of $18.2$ labels per orbit.

For actual containing triangles those two rounded figures cannot
both hold. All starts through $10^7$ reach one by
[published verification](https://doi.org/10.1007/s11227-025-07337-0)
and hence visit $T_0$. The disjoint starts $12q,12q+1,24q+2$ with
$q\ge1$ also belong at time zero to $T_{12q}$. These contribute
$2,083,332$ further visits in the same family. Its mean count is
therefore at least $1.2083332$, whereas even $18.25\cdot0.0645<1.178$.

## Question 3 and the time to reach the principal triangle

Let $H(n)$ be the first full-map time in the containing triangle
$T_0$, set to infinity if there is no visit. For $X\ge2$ and $t\ge0$,

$$
\#\{1\le n\le X:H(n)\le t\}
=O\left((\log X+t)^2\,2^{t/2}\right).
$$

Indeed, all values up to time $t$ are at most $4^tX$. There are only
$O((\log Y)^2)$ members of $T_0$ through $Y\ge2$, since they have
the form $2^a3^b-1$ or twice such a number. Each target has at most
two predecessors under $C^2$. To see this, a value $v$ with two
immediate predecessors must satisfy $v\equiv4\pmod6$. Its predecessor
$2v$ is $2\bmod3$ and its other predecessor $(v-1)/3$ is odd.
Neither has an odd predecessor. If $v$ has only one predecessor the
two-step bound is immediate. Iteration gives at most
$2^{\lceil j/2\rceil}$ ancestors at depth $j$. Summing this geometric
bound through $t$ proves the claim.

It follows that for any fixed $0<\varepsilon<2$, all but $o(X)$ starts
up to $X$ take more than $(2-\varepsilon)\log_2 X$ full steps to reach
$T_0$. This rules out an absolute waiting-time bound even for this
larger target containing all odd points of $L_1$. It leaves open
whether every positive orbit reaches it.
