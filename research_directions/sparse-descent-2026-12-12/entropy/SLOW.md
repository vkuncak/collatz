# Uniform count for endpoints with a long, controlled past

Use $K=10^{11}$ and $p=H_2(\log_3 2)-10^{-10}$ from the
[image theorem](../IMAGES.md). Put $J(y)=K\lceil\log_4 y\rceil$
for positive integers $y$.

**Lemma.** Consider the positive integers $y$ admitting a history

$$
 y_0=y,\quad T(y_i)=y_{i-1}\quad (1\le i\le J(y)).
$$

Let $m_i$ count odd inputs among $y_1,\ldots,y_i$, and put
$r_i=2^i/3^{m_i}$. Require that $r_i\le 2^{109}$ for every
$0\le i\le J(y)$ in that history. Every interval of $H$ consecutive
integers contains $O(H^p)$ such endpoints. Any fixed positive upper
bound in place of $2^{109}$ works with a corresponding implied constant.

The history can be chosen independently for each endpoint. Its values
may repeat. The bound is an ordinary proof with the ineffective constant
of the image theorem.

## Exact correction along a reverse path

For $b_i=y_i\bmod2$ the reverse step is
$y_i=(2y_{i-1}-b_i)/3^{b_i}$. Divide by $r_i$ and sum to obtain

$$
 y_i=r_i y-\frac13\sum_{\substack{1\le l\le i\\ b_l=1}}\frac{r_i}{r_l}.
 \tag{1}
$$

A small $r_l$ can amplify a correction at a later time. We therefore
first handle paths with a small minimum by cutting precisely there.
For a finite check of (1) and both correction estimates, run
`python3 -B check_bridge.py` in this directory. It covers all
length-12 parity words, including an orbit repeating the trivial cycle.

## Endpoints at or above the interval length

Take $H\ge2$ and consider only $y\ge H$ in the interval. Put
$j=K\lceil\log_4 H\rceil\le J(y)$. The same $j$ now works throughout.

* If $\min_{0\le i\le j} r_i < H^{-1/10}$, take the first minimizing
  $i$. All ratios $r_i/r_l$ in (1) are at most one. With $i,m_i$
  fixed, the possible $y_i$ lie in one interval containing at most
  $H^{9/10}+j/3+1$ integers. The value $y=T^i(y_i)$ is determined
  by such a predecessor. Summing over $O(j^2)$ pairs gives
  $O(H^{9/10}\log^2(2H)+\log^3(2H))=O(H^p)$.
* Otherwise fix $m_j=m$ and write $r=2^j/3^m$. Every correction
  in (1) uses $r/r_l\le r H^{1/10}$. Hence the $y_j$ lie in one
  interval containing at most
  $$
    r(H+jH^{1/10}/3)+1=O(r H)
  $$
  integers, since $r H\ge H^{9/10}$ and $j=O(\log H)$.
  Restrict to positive integers. Split into intervals of length at
  most $H$ if necessary. The number of pieces is bounded independently
  of $H$ since $r\le 2^{109}$. On each piece $j$ is at least the
  common time required by the [image theorem](../IMAGES.md), so there
  are $O((rH)^p)$ distinct images $y=T^j(y_j)$ in total for this $m$.
  As $m$ increases by one, $r$ decreases by a factor of three.
  The sum of $r^p$ over all the allowed $m$ is bounded by
  $2^{109p}/(1-3^{-p})$. This gives $O(H^p)$ without a logarithmic loss.

## Smaller endpoints

Below $H$ group the endpoints into $[2^a,2^{a+1})$ for $a\ge0$.
The preceding argument applies on each such block with its own
length $2^a$, treating length one directly. Sum the geometric bounds
$O(2^{ap})$ to get $O(H^p)$ there as well.
