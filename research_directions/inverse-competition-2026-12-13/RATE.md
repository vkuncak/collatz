# The exact rate for first records

For each $k\ge1$ take natural density in $n$ **first**, then
let $k$ grow. Write $d_k=d(K_k)$. Use binary entropy $H_2$,
$\kappa=\log_2 3$ and
$$
 H_2(p_*)=p_*\kappa,\quad p_*=0.6090897679\ldots,\quad
 \tau_*=(2p_*-1)^{-1}=4.5833812787\ldots,\quad
 R=2^{(p_*\kappa-1)/(2p_*-1)}=0.8958590683\ldots .
$$

**Theorem.** $d_{k+l}\ge d_kd_l$ and
$$
 \lim_{k\to\infty}d_k^{1/k}=\sup_k d_k^{1/k}=R.
$$
In fact $d_k\ll R^k k^{-0.42751}$.
Under natural density conditioned on $K_k$, the shortcut duration
divided by $k$ concentrates exponentially at $\tau_*$ and
$k^{-1}\log_2(P^k(n)/n)$ at $\log_2 R$. This means that for each
fixed positive tolerance the relative density of deviations is
exponentially small. The exponent $R$ describes a population
dominated by paths that have **already descended**.

**Theorem for large outputs.** For fixed $c>0$,
$$
 \lim d\{n\in K_k:P^k(n)\ge c n\}^{1/k}
 =2^{(H_2(\alpha)-1)/(2\alpha-1)}=0.8759303612\ldots,
 \qquad \alpha=1/\kappa .
$$
At $c=1$ [a separate ballot proof](LOWER.md) gives the stronger
polynomial lower factor $k^{-3/2}$. In that proof each retained
source grows to its endpoint, so the least source for the same
endpoint grows too.

## A finite formula with a controlled tail

A word reaches $k$ for the first time at its end iff it has balance
$k$ and all its nonempty suffixes have positive balance. Such a
word of length $t=2h-k$ gives, up to finitely many small exceptions,
a map between progressions
$$
 n=a+2^t j\ \longmapsto\ m=P^k(n)=b+3^h j.
$$
Indeed parity fixes that input progression. If the word contains
a zero, its final zero is followed by at least two ones, restoring
$8\bmod9$ at the endpoint. An all-ones word preserves the section.
Every fixed sufficiently large lift avoids 1 through the word.

Count distinct outputs from $1\le n\le X$. This counts exactly
$K_k\cap[1,X]$ after discarding zero. On each output class take
the **largest slope** $3^h/2^t=2^k(3/4)^h$ among available words.
For any finite cutoff in $h$, refine all output progressions to a
common ternary modulus. The union on each class is an interval
up to bounded end effects. Thus its contribution to density is the
slope times the fraction of residues in the class. Ties change only
bounded terms in this count.

The omitted paths with $h>H$ give at most
$X(3/2)^k(9/10)^{H-k}$ distinct outputs by shifted contraction
([previous estimate](../shifted-runs-2026-12-12/STRIP.md)).
This proves the limiting formula with effective truncation.
Equivalently, take the average of $2^k(3/4)^{h_{\min}}$ over
uniform ternary digits, with zero for missing outputs. Here
$h_{\min}$ is the least admissible odd count. For a restriction
$m\ge cn$, the same count works with an additional affine cutoff
on each progression, since the least source for $m$ is best. At
a tied slope equal to $c$ the constant terms decide inclusion.

For supermultiplicativity, take finite cutoffs for depths $k,l$.
Partition the targets for $l$ by **shortest** available word with
a fixed tie rule. A winning word with $h$ odd bits occupies its
whole residue class modulo $3^h$ since earlier competitors all use
at most that many bits of ternary precision. On this class the
corresponding predecessor is $a+2^{2h-l}j$ as the target ranges
over $b+3^h j$, so its residues at every finite ternary precision
are uniform. Prepend the best available $k$-word there. The
concatenation is a first hit of $k+l$ and its slope is the product.
Averaging and passing to the limit proves the inequality, hence
the supremum formula by Fekete's lemma. This adapts the lift
argument of [Alhawarat and Schimmelpfennig, Theorem 3.3](https://doi.org/10.5281/zenodo.24998185).

## The cost of imposing first records

Let $B(k,t)$ count distinct terminal classes of $m\bmod3^h$ among
the first-hit words. Then
$$
 \max_t B(k,t)2^{-t}\le d_k\le\sum_t B(k,t)2^{-t},\qquad
 B(k,t)\le\min\{\tbinom th,3^h,9U(h,t)\}.
$$
The [ordinary numerator](ENTROPY.md) determines $9m-1$ modulo
$3^h$, hence at most nine choices of $m\bmod3^h$ for each residue.
For $h/t\to p>1/2$ the **exact** exponent is
$$
 \lim t^{-1}\log_2 B(k,t)=\min(H_2(p),p\kappa).
$$

To see the lower bound, use the block construction of
[the fixed-count theorem](ENTROPY.md) with a fixed block of length
$t_0$ and weight $h_0>t_0/2$. Reserve $t_0+1$ final ones before
packing the blocks. Put unused zeros then unused ones at the very
front. Every full block has positive balance. The final run exceeds
any overshoot within a block, and the initial filler cannot exceed
the final balance. Every resulting word is therefore a first hit.
Different ordinary product residues remain different after the
fixed prefix and suffix. For the prefix, subtract its common
contribution and cancel a power of two. For the suffix cancel
the corresponding power of three. Distinct ordinary residues give
distinct section classes. Reserving a fixed run costs zero in the
limiting fraction. Now let the block approximation tend to $p$.

## Optimization and what survives it

At $t/k\to1/(2p-1)$ the base-two exponent per record of one term
is
$$
 G(p)=\frac{\min(H_2(p),p\kappa)-1}{2p-1}.
$$
The linear branch increases strictly. On the entropy branch the
derivative has sign $\log_2(4p(1-p))<0$. Hence the unique maximum
is $G(p_*)=\log_2 R$. Only linearly many terms with $t\le Ck$
are needed, since the remaining geometric sum of $3^h2^{-t}$
has arbitrarily small exponential base as $C$ increases. Taking
a maximizing subsequence and rounding $t$ to the correct parity
for the lower bound proves the rate and exponential concentration
of $t/k$. For each fixed $k,t$ the log ratio at large $n$ tends to
$h\kappa-t$ before division by $k$, proving the second concentration
claim. Affine inequalities and truncation justify natural densities
also when an endpoint lies on the threshold.

For $m\ge cn$ a slope below $c$ can contribute no density, requiring
asymptotically $p\ge\alpha$. Conversely, any fixed $p>\alpha$
has exponentially growing slope, so all corresponding classes
contribute their lower bound for sufficiently large $k$. A smaller
source only improves the ratio. Let $p$ decrease to $\alpha$.
In particular a least shortcut failure $4n-1$ requires
$9P^k(n)-1\ge4n-1$ for every $k$, placing it in this thinner
population with $c=4/9$. No exchange of $k$ and $n$ is justified.

For the polynomial upper bound put $a=2-\kappa$,
$b=-\log_2(4p_*(1-p_*))$. Split at
$$
 h_0=\left\lfloor\frac{p_* k}{2p_*-1}+
                   \frac{\log_2 k}{2(a+b)}\right\rfloor .
$$
Through $h_0$ sum $2^{k-2h}\binom{2h-k}h$. The ratio of each
preceding term to the next is $4h(h-k)/((2h-k)(2h-k-1))$,
uniformly below one for large $k$. Stirling at $h_0$ gives
$O(R^k k^{-1/2+b/(2(a+b))})$ since the entropy exponent as a
function of $h$ has derivative $b$ at the crossing and is concave.
The remaining slope sum is $O(2^k(3/4)^{h_0})$, giving the same
power $-a/(2(a+b))=-0.4275198\ldots$.

The two rates and the concentration statements are written proofs.
See [the odd-depth result](ODD_RATE.md) for the different clock
and a comparison with the literature.
