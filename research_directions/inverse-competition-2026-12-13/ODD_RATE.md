# The exact exponential rate for distinct odd images

For $S(x)=(3x+1)/2^{v_2(3x+1)}$ on odd positives and
$D_X=\{x\le X:x\text{ odd},\ 3\nmid x\}$, let
$\rho_r=\lim_{X\to\infty}|S^r(D_X)|/X$. Put
$$
 f(a)=a\log_2 a-(a-1)\log_2(a-1),\quad f(1)=0,\qquad
 f(a_*)=\log_2 3,\quad p_*=1/a_*.
$$
The unique root is $a_*=1.6417941207\ldots$.

**Theorem.**
$$
 \boxed{\displaystyle
 \lim_{r\to\infty}\rho_r^{1/r}=3\,2^{-a_*}=0.9613731257\ldots .}
$$

[Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185)
prove the counting formula, an entropy upper bound, existence of
the root and the lower bound $0.8956628798$ (Theorems 3.1–3.3 and
3.8). Their **upper** endpoint is attained on the exponential
scale. No asymptotic equivalent for $\rho_r$ is claimed.
Their Theorem 3.2 even requires a polynomial loss at this base.

## Short proof by combining two sources

In their notation let $E_r(c)$ be the minimum total division count
over inverse words of $r$ odd steps giving a unit ancestor, on a unit
class $c\bmod3^{r+1}$. First ignore the ancestor unit condition and
write $F_r(b)$ for the minimum on $b\bmod3^r$. Use infinite cost
for inaccessible classes. Each word of cost $A$ fixes one such
$b$, and of its three lifts exactly two give a unit ancestor.
Indeed changing the gate by $3^r$ changes the inverse value by
$2^A$ modulo 3. Thus for $s>0$
$$
 2\sum_b2^{-sF_r(b)}\le Z_r(s):=\sum_c 2^{-sE_r(c)}
 \le3\sum_b2^{-sF_r(b)},\qquad Z_r(1)=6\rho_r.
$$

Take independent positive geometric gaps $g_i$ of parameter $p_*$
and the law $Q$ of the residue
$$
 b=\sum_{i=1}^r3^{i-1}2^{-(g_1+\dots+g_i)}\pmod{3^r}.
$$
Reversing the gaps gives exactly the gate congruence of their
equation (3), hence $\mathbb E_Q F_r\le r/p_*$.
[Leen, Theorem C, §6](https://doi.org/10.5281/zenodo.23268832)
gives entropy in bits $H(Q)=r\log_2 3-o(r)$ since
$H_2(p_*)/p_*=\log_2 3$. By Jensen's inequality applied to
$2^{-F_r(b)}/Q(b)$ on its support,
$$
 \log_2(3\rho_r)\ge H(Q)-\mathbb E_Q F_r
 \ge r(\log_2 3-a_*)-o(r).
$$
This matches the upper bound. Full entropy dimension suffices.
It is compatible with singularity at the critical parameter, as
discussed in [rStation 135, Theorem 1](https://rstation.ai/problems/collatz/papers/135/v1).

## A proof for every weight using finite words

An inverse word with $r$ odd letters and total divisions $A\le t$
is a binary word of length $t$ after prepending $t-A$ zeros.
Conversely remove leading zeros and group each 1 with the zeros
following it. The assigned cost of this group is one plus its
zero count. Leading zeros cancel from $2^{-t} C_w$. It follows that
$$
 \#\{b:F_r(b)\le t\}=U(r,t).
$$
By the [fixed-count theorem](ENTROPY.md), for $t/r\to a\ge1$
finite, the base-two log of this count divided by $r$ tends to
$\min(f(a),\log_2 3)$. This also follows by using Leen's geometric
law with mean just below $a$, truncating the total cost at $t$ and
letting the mean increase to $a$. The discarded mass tends to zero,
so by the entropy chain rule it costs $o(r)$ bits on $3^r$ residues.

Put $s_*=\log_2(a_* /(a_*-1))$. For all $s>0$ we obtain
$$
 \lim Z_r(s)^{1/r}=
 \begin{cases}
 3\,2^{-sa_*}, & s\le s_*,\\
 (2^s-1)^{-1}, & s\ge s_*.
 \end{cases}
$$
Indeed $Z_r(s)\ge 2\,2^{-st}U(r,t)$ at each $t$. Conversely,
group by minimum costs $r\le t\le4r$ (their Theorem 3.1) and sum
the upper bounds $3\,2^{-st}U(r,t)$. There are only linearly many
costs. Take a converging subsequence of maximizing ratios $t/r$.
The exponent is exactly the maximum of
$\min(f(a),\log_2 3)-sa$ on $[1,4]$. Differentiation gives the
two cases with maximizers $a_*$ and $2^s/(2^s-1)$ respectively.
At $s=1$ this proves the theorem independently of Leen's result.

## Consequences for the same paper

* Their Proposition 3.4 has uniform additive error $O(3^r)$.
  Thus for each $0<\epsilon<p_*$ the relative error tends to
  zero uniformly for $1\le r\le(p_*-\epsilon)\log_2 X$.
  Indeed for any fixed $b<3\,2^{-a_*}$ sufficiently close to it,
  $\rho_r\gg b^r$ and $(p_*-\epsilon)\log_2(3/b)<1$.
  This raises the coefficient in Proposition 3.9 from
  $0.5734159393\ldots$ to $0.6090897679\ldots$. We do not
  assert optimality of the uniform range.
* At their optimizing norm exponent $s_*$, the defect $d_j$
  in §3.3 satisfies $n^{-1}\sum_{j<n}\log(1-d_j)\to0$, hence
  the average $d_j$ tends to zero too. Indeed for $g_n$ of
  Theorem 3.6, $3^n\|g_n\|_1$ has the same root as $\rho_n$.
  With $c=[3(2^{s_*}-1)]^{-1}$, the bounds
  $\|g_n\|_1\le\|g_n\|_{s_*}\le c^{n/s_*}$ have matching roots.
  Substitute into their exact product
  $\|g_n\|_{s_*}^{s_*}=c^n\prod_{j<n}(1-d_j)$.
  A positive mean defect cannot improve the exponential bound there.

These are deductions relative to the cited versions. The proof
does not rely on novelty or independence of the two literatures.
The fixed-depth statistic here differs from avoiding all smaller
predecessors at all earlier depths as in
[rStation 167](https://rstation.ai/problems/collatz/papers/167/v1).
Only the [residue concatenation](../../lean/Collatz/ResidueProduct.lean)
is formal among the new entropy arguments.
