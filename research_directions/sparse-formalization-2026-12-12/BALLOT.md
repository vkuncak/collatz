# A sharper count for ternary landing tests

This is an **ordinary proof**. The [Lean theorem](../../lean/Collatz/Sparse.lean)
establishes the exponent $19/20$ without this refinement. The
[literature comparison](LITERATURE.md) discusses the same ballot
exponent for future minima. Here it arises on **reversed** words
ending at particular visits to $20\bmod27$.

For $1<c<2$ put

$$
 B(c)=\frac{c^c}{(c-1)^{c-1}},\qquad \theta(c)=\log_3 B(c).
$$

We get the following two bounds, with constants independent of the
location of the interval.

| Family | $c$ | Number of residues at depth $d$ | Adaptive candidates in $H$ consecutive indices |
|---|---|---|---|
| The **unchanged** [practical test](../index-restrictions-2026-12-12/SPARSE.md) | $317/200$ | $O(B(c)^d/d^{3/2})$ | $O(H^{\theta(c)}/\log^{3/2}(2H))$ |
| A **refinement** of the [sharp exponential cover](../index-restrictions-2026-12-12/EXPONENT.md) | $\log_2 3$ | $O(B(c)^d/d^{3/2})$ | $O(H^{\theta(c)}/\log^{3/2}(2H))$ |

The respective exponents are $0.9499895495\ldots$ and
$0.9499555271\ldots$. Both families are nested and catch every
nonconverging orbit infinitely often. Only the exponential rate of
the second bound is known here to be optimal for the specified graph
criterion. The polynomial factor has no matching graph lower bound here.

## Counting every prefix

Write $o_j$ for the number of ones in the first $j$ letters. For fixed
$c$ and $C\ge0$ the number of binary words of length $n$ satisfying

$$
 c\,o_j-j\ge -C\qquad(1\le j\le n)
$$

is $O(\lambda^n/(1+n)^{3/2})$, where
$\lambda=2^{H_2(1/c)}$ and $H_2$ is binary entropy. Prepend a fixed
number $b$ of ones with $b(c-1)>C$. The resulting word has strictly
positive weight on every nonempty prefix, so the
[ballot estimate](VASILYEV.md#the-ballot-estimate) applies with
threshold $1/c$.

For clarity, the upper estimate works also for rational $1/c$.
Split a word at its **last** prefix minimum, including the empty prefix.
Reverse the first part. Its prefixes have nonpositive weight, and the
second part has strictly positive nonempty prefixes. This is a bijection
with pairs of such words. In the logarithm of the two-variable generating
function the nonpositive monomials belong to the first factor and the
positive ones to the second. Thus the same formula for the strict
positive factor holds with ties. The binomial tail starts at
$\lfloor n/c\rfloor+1$ and still has order $\lambda^n/\sqrt n$ by
Stirling and the geometric ratio bound since $1/c>1/2$.

Summing the prefix estimate over lengths up to $L$ gives
$O(\lambda^L/(1+L)^{3/2})$. The lengths above $L/2$ form a geometric
sum after bounding the denominator below. The shorter lengths cost
$O(\lambda^{L/2})$. For $L=cd+O(1)$ use $\lambda^c=B(c)$.

## The existing practical test

The search accepts only when **each** node on a successful path
satisfies $200j-317o_j\le P(v\bmod729)\le502$. Read the successive
inverse steps as a word. Thus the preceding estimate holds with
$c=317/200$ and $C=502/200$. We can prepend five ones.
The length is at most $\lfloor c(d-3)+C\rfloor$. Once the $d-3$ odd
inversions have been made, the word determines the shortcut endpoint
modulo $3^{d-3}$. At most $3^6$ lifts give that endpoint modulo
$3^{d+3}$, each giving at most one index residue modulo $3^d$.
This proves the first row's fixed-depth bound with the exact same test.

## A refinement at the limiting exponent

Use Sections 2–4 of [the graph exponent proof](../index-restrictions-2026-12-12/EXPONENT.md).
Keep its two lists and nesting rule with $h=d+3$. Add to **both** lists
the finite integer test

$$
 2^j\le 2^{109}3^{o_j}
 \quad\text{for every suffix of length }j,
$$

where $o_j$ now counts ones in that suffix. In the fixed-point list
orient the word so that the selected endpoint is the end of the period.
Here is why these extra tests preserve the required visits.

* For a mixed expanding closed walk, choose the record among the six
  classes as in Section 2. Every suffix ending there has logarithmic
  multiplier at least $-9$ in base two.
* For an escaping positive trajectory choose an actual maximum so far
  among the six classes. For the selected history ending at $y$,
  every suffix starts at $u\le 2^9y$. The inputs are distinct.
  The multiplicative correction is below $2^{100}$ by Section 3, so
  $2^j=3^{o_j}(u/y)\prod_{n\text{ odd}}(1+1/(3n))\le 2^{109}3^{o_j}$
  for **each** suffix.
* On a positive nontrivial cycle take a maximum among its visits to
  the six classes. If its least period has more than $h$ odd inputs,
  take the suffix beginning at the $h$th latest odd input. Otherwise
  take exactly one least period ending at that maximum in the second
  list. In either case every suffix uses distinct inputs and the same
  argument applies. The period itself satisfies the original second
  list bound since $u=y$.

Consequently the selected visit still passes the required lower levels.
The history needed on an escaping orbit is eventually available even
at the adaptive depth by Section 4. Reverse the words in the two lists.
The new suffix guard gives the prefix estimate with $c=\log_2 3$ and
$C=109$ (187 initial ones suffice). Both lists have length of word
at most $ch+109$. Every first-list word fixes an endpoint modulo $3^h$,
and every oriented second-list word fixes at most one rational point.
Counting all words up to this length proves the second row's
fixed-depth bound. This improves the previous cover's upper estimate
by a factor of $d$.

## Passing to any interval

For $H\ge27$ take $d=\lfloor\log_3 H\rfloor$. Above or at $3^d$,
all adaptive points project into level $d$. Each residue occurs at most
three times in $H$ consecutive integers. Below $3^d$, each block
$[3^j,3^{j+1})$ with $j\ge3$ costs at most twice the level-$j$ count.
Include the bounded initial segment and sum as before, since $B(c)>1$.
Replacing $d$ by $\lfloor\log_3 H\rfloor$ proves both uniform bounds
after adjusting constants for $1\le H<27$.
