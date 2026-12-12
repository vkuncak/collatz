# Fewer distinct endpoints than the one-word entropy bound

All times count applications of the shortcut map $T$. Put

$$
 \rho=\log_3 2,\quad \theta=H_2(\rho)=0.949955527\ldots,\quad
 p=\theta-10^{-10},\quad K=10^{11}.
$$

Here $H_2$ is binary entropy. Constants are deliberately conservative.
The arguments are ordinary mathematics using the $p$-adic Subspace
Theorem through the [two-sided estimate](entropy/BRIDGE.md). They
give no effective crossover scale. We compare to the exponent in the
[previous landing bounds](../sparse-formalization-2026-12-12/BALLOT.md),
without a priority claim.

**Image theorem.** For every integer $s\ge1$ and every interval $I$
of $4^s$ consecutive positive integers,

$$
 |T^{Ks}(I)|=O(4^{ps}).
$$

The constant is independent of the location. The same estimate holds
at every later common time, since the cardinality of an image cannot
increase. Taking $s=\lceil\log_4 H\rceil$ and enlarging an interval
gives the bound $O(H^p)$ for length $H\ge2$.

**Orbit consequence.** The distinct values of **any one** trajectory
in any $H$ consecutive integers number $O(H^p)$ uniformly. This applies
also to every subset of its values. Indeed $T^{Ks}$ is injective on
a nonrepeating trajectory and permutes a cycle. In the eventually
periodic case discard at most the last $Ks$ preperiodic terms. Earlier
ones land injectively in the preperiod, disjoint from the cyclic images.
The discarded $O(\log(2H))$ terms fit the bound. The same estimate
applies to a set with at most one representative of each eventual
merger class, by injectivity. Compare the
[earlier $39/40$ argument and literature](../orbit-code-separation/UNIFORM_ORBIT_SPARSITY.md).

## 1. Classify actual prefixes

Write $o_t(x)$ for the number of odd inputs up to step $t$, excluding
the endpoint. Define

$$
 \Delta_t(x)=o_t(x)-\rho t,\qquad r=10^{-10},\qquad q=2\cdot10^{-5}.
$$

Call a start low if $\Delta_t<-rs$ at some $t\le3s$.
We first prove the shorter image bound

$$
 \#\{T^s x:x\in I,\ x\text{ is not low}\}=O(4^{ps}). \tag{1}
$$

**Exceptional positive deviations.** Count non-low starts for which
$\Delta_s>qs$ or $\Delta_{2s}>qs$. Every length-$2s$ parity
word occurs once in $I$. Give the letters independent Bernoulli
weights with probability $\rho$ for 1. This is a device to count
words. A word ending at $\Delta_{2s}\ge-rs$ has weight at least

$$
 2^{-2\theta s}\left(\frac{\rho}{1-\rho}\right)^{-rs}
 \ge 2^{-(2\theta+r)s}.
$$

The two upper tails have combined weight at most $2\exp(-q^2s)$
by Hoeffding's inequality. The count is therefore at most
$2\cdot 2^{(2\theta+r-q^2/\log 2)s}=O(4^{ps})$ since
$q^2/\log 2>r+2\cdot10^{-10}$, with natural logarithm here.
This pays even for every such start separately.

**Balanced cases.** Now $-rs\le\Delta_s,\Delta_{2s}\le qs$ and
all $\Delta_t\ge-rs$ up to $3s$. Set
$b=\lfloor(1-10^{-5})s\rfloor$ and $y=T^s x$. For large $s$ we
can apply the [two-sided bound](entropy/BRIDGE.md) at scale $b$.

* Since $o_s(x)\ge\rho s-rs\ge\lfloor\rho b\rfloor$, end a
  history at $y$ by taking the suffix starting at the
  $\lfloor\rho b\rfloor$th last odd input. Its length is at most
  $s\le(1+10^{-4})b$.
* At $y$, $\Delta_j(y)=\Delta_{s+j}(x)-\Delta_s(x)\ge-(r+q)s$
  for $j\le2b$. Also
  $\Delta_b(y)\le(q+r)s+\rho(s-b)$ since $s+b\le2s$.
* In particular $\Delta_b(y)\le10^{-4} b$ and
  $\Delta_{2b}(y)-\Delta_b(y)\ge-2(q+r)s-\rho(s-b)\ge-10^{-4}b$.
  These prove both forward tests with room for rounding.

For a fixed count $m=o_s(x)$ the endpoint lies in one interval
containing at most

$$
 4^s\,3^m/2^s+(3/2)^m+1
 \le 2^{(2+2q)s}+2^s+1
$$

integers. Indeed the slope is $3^m/2^s=3^{\Delta_s}$ and the
additive term is at most $(3/2)^m-1$, by putting the odd letters last.
Subdivide into intervals of $4^b$ integers. The resulting count is

$$
 O\left((s+1)2^{(2+2q)s-2b}2^{1.89b}\right)=O(2^{1.891s}).
$$

Here $s+1$ pays for the odd count. This proves (1) since $1.891<2p$.
We count distinct endpoints in this step. There is no assumption on
how many starting values share an endpoint.

## 2. Recycle intervals which contract

Prove the image theorem by strong induction on $s$ with a constant
$C$ independent of the interval. Non-low starts cost at most
$C_0 4^{ps}$ by (1). For each low start choose a violating time $t$
and group these starts by $t,m=o_t(x)$. There are $O(s^2)$ groups.
After $t$ steps each group lies in an interval containing at most

$$
 4^s 3^{-rs}+(3/2)^{3\rho s}+1\le 4^{s'},
 \qquad s'=s-\lfloor rs/2\rfloor ,
$$

for all sufficiently large $s$, because $\log_2 3>1$ and
$3\rho\log_2(3/2)<1.2$. The endpoint estimate is valid also when
$t>2s$. We do not count a word of that length as a free choice.
For large $s$ we have $s'<s$ and
$K(s-s')\ge3s\ge t$. From that interval there is enough time to
apply the induction hypothesis, then iterate to time $Ks$.

The low starts together cost at most $C\,O(s^2)4^{ps'}$, bounded
by $(C/2)4^{ps}$ for large $s$. Take $C\ge2C_0$ and enlarge it
to handle the remaining bounded range by $4^s$. The thresholds
used to absorb the polynomial are independent of $C$. This closes
the induction.

## 3. A computable sieve for mergers

For any decidable family $B$ of positive sources, retain $x\in B$
only if no $u\in B$ with $u<x$ satisfies

$$
 T^{K\lceil\log_4 x\rceil}u = T^{K\lceil\log_4 x\rceil}x.
$$

The test is finite. Every rejected source has a smaller source
in the **same family** with the same future. By induction convergence
on the retained set is equivalent to convergence on $B$.
Whenever $B$ contains a nonconverging point, its least one survives.

On an interval of length $H\ge2$, two retained points at or above
$H$ cannot have the same image after $K\lceil\log_4 H\rceil$
steps, since that equality persists to the larger point's test time.
Their count is $O(H^p)$. Below $H$ apply the same argument separately
to $[2^j,2^{j+1})$ and sum the geometric series. This proves the
**uniform interval bound** for the retained set. It applies also in
index coordinates with $B=\{27k+20:k\in\mathcal A\}$ by using an
interval of length $27H$ in shortcut coordinates.

This sieve certifies mergers. Actual visits to the retained set
are a separate question. For a different construction guaranteeing
visits see [the recurrent subset](RECURRENT.md).
