# A bound on large shifted valuations with unrestricted intervening switches

This estimate applies even if all long factors are distinct. Use the
ordinary shortcut orbit $x_j=T^j x$ of a positive integer $x$, logs
base two, $\kappa=\log 3$ and $\Lambda(u)=v_2(u)+\kappa v_3(u)$.
Let $H$ be a time horizon and $S=H+\log(x+1)$ the scale.
All estimates below are uniform as $S\to\infty$. In particular
$x$ may stay fixed. There is **no lower bound** required on the
intermediate values.

## Statement

Mark $t_0=0$ and at most $m$ more times $t_i\le H$ in increasing
order. Put
$$
 y_i=x_{t_i},\qquad u_i=y_i+1,\qquad a_i=v_2(u_i).
$$
The next $a_i$ steps are odd and end at an even input. Require
$t_{i+1}\ge t_i+a_i+1$ so different marks end their odd runs at
different even inputs. A zero length is allowed. The final run
may extend beyond the horizon.

Let $B_i$ be the entire intervening word from $t_i+a_i$ up to but
excluding $t_{i+1}$, of length $d_i\ge1$. In particular it starts
with an even step. Write
$$
 W(B)=\max_{V\text{ suffix of }B}(\kappa\,\#1(V)-|V|),
$$
including the empty suffix. This is the largest logarithmic multiplier
of a suffix, as in [Theorem J](../../research_report/sections/december_individual.tex).

**Theorem.** For fixed $m$,
$$
 \boxed{\displaystyle
 \sum_i\Lambda(u_i)
 \le \log(x+1)+\sum_{i\text{ except last}} W(B_i)+o_m(S).} \tag{1}
$$
The number of switches, returns and odd runs **between** marks is
unrestricted. The term $W(B_i)$ measures the price of intervening
growth. The [previous joint estimate](JOINT.md) used boundedly
many actual events to control all its connecting paths. Here one can
select the positions after inspecting the full path.

## Exact identity and proof

In coordinates $u=x+1$, odd steps multiply by $3/2$ and even steps
send $u$ to $(u+1)/2$. For any word $B$ of length $d$ with $b$ odd
steps, the endpoint obeys
$$
 2^d u'=3^b u+C(B),\qquad
 C(B)=\sum_{\substack{0\le j<d\\B_j=0}}2^j3^{\#1(B[j+1:d])}.
$$
In particular, for our bridges
$$
 0<C(B_i)/2^{d_i}\le (d_i/2)\,2^{W(B_i)}. \tag{2}
$$
This follows term by term, since each contribution after dividing
by $2^{d_i}$ is one half the multiplier of a suffix. The preceding
odd run contributes no offset. With $b_i=\#1(B_i)$ we have
$$
 2^{a_i+d_i}u_{i+1}=3^{a_i+b_i}u_i+2^{a_i}C(B_i). \tag{3}
$$

Suppose (1) fails by some fixed positive fraction of $S$ along a
sequence. Pass to a subsequence fixing the number of marks and
making each $\Lambda(u_i)$ bounded or tending to infinity. Discard
the bounded marks at total cost $O(1)$. Their $a_i$ are bounded,
and $W(UV)\le W(U)+W(V)$. Thus the sum of suffix bounds for the
merged bridges, together with the initial word up to the first
kept mark, is at most the original sum plus $O(1)$. This remains
true if final marks are discarded, since all the suffix bounds are
nonnegative. If the initial word is $D$, its endpoint satisfies
$$
 \log u_{\rm first}\le \log(x+1)+W(D)+O(\log(2+H))
$$
by the same affine formula. This proves the bound if at most one
mark survives.

Renumber the kept marks from $1$ to $s\ge2$, retaining their
absolute times. Reuse $B_i,d_i,b_i$ for the merged bridges and
let $h_i$ be the number of odd inputs before $t_i$. Set
$$
 Z_i=2^{t_i}u_i3^{h_s-h_i},\qquad
 Z_{i+1}-Z_i=2^{t_i+a_i}C(B_i)3^{h_s-h_{i+1}}.
$$
At the real place take the first coordinate and successive
differences. At 2 and 3 take the coordinate forms. The product
over all forms at the three places is exactly
$$
 u_1 \left(\prod_{i<s} C(B_i)/2^{d_i}\right)
 2^{-\sum_{i=1}^s\Lambda(u_i)}. \tag{4}
$$
The displayed powers of three cancel. The net exponent of two
outside the valuation terms is $t_1-t_s+\sum_{i<s}a_i=-\sum_{i<s}d_i$.
By (2), the initial bound and the assumed violation, (4) is
$\le 2^{-\delta S}$ for some fixed $\delta>0$ eventually.
The entries are integers of size $2^{O(S)}$, since every shifted
step multiplies by at most $3/2$. The projective height has the same
upper bound. The [rational Subspace Theorem](../../research_report/sections/paper173_algebra.tex)
forces a fixed nontrivial rational linear relation on a subsequence.

But consecutive binary valuations are separated by
$$
 v_2(Z_{i+1})-v_2(Z_i)=d_i+a_{i+1}\longrightarrow\infty .
$$
Indeed, if this gap stayed bounded on a subsequence, $v_3(u_{i+1})$
would tend to infinity since its mark was kept. Meanwhile
$a_i+b_i+v_3(u_i)\to\infty$ because the earlier mark was also kept.
Equation (3) would force $v_3(C(B_i))\to\infty$, impossible since
$B_i$ has bounded length and positive offset. The first nonzero
term of a fixed relation would have uniquely smallest binary
valuation. This contradiction proves (1).

## The contribution of every large run

Let $O$ count all odd inputs in $[0,H)$. Mark the start of each
selected maximal nonempty odd run in this interval, as well as
time zero. Let $A_i=\min(a_i,H-t_i)$ count the marked odd steps
inside the horizon. Since $W(B_i)\le(\kappa-1)\#1(B_i)$, (1) gives
$$
 \kappa\sum_i\big(A_i+v_3(u_i)\big)
   +\sum_i(a_i-A_i)
 \le \log(x+1)+(\kappa-1)O+o_m(S). \tag{5}
$$
This includes an untruncated cost for any overhang, with coefficient
one. The unmarked tail after the last run can only increase the
right hand side used here.

**No preset count of large runs is needed.** For any fixed
$\delta>0$, one can select **all** these run starts for which
$\Lambda(u_i)\ge\delta S$, with error $o_\delta(S)$.
Indeed choose any fixed integer $m>1/\delta$ of them if available.
From (1) their total charge is bounded by
$\log(x+1)+(\kappa-1)H+o_m(S)\le S+o_m(S)$, a contradiction for
large $S$. Include zero only once and, if needed, allow one extra
mark for it. Thus the fixed-count theorem applies to the whole
selection. This argument also allows selecting, for instance, the
largest five runs without prescribing their positions.

## Two consequences and the remaining obstruction

1. **Mersenne ascents.** Start at $2^L-1$. After exactly $L$ odd
   steps the value is $3^L-1$. Take any further $O(L)$ shortcut
   steps and let $O'$ count the odd steps **after** that ascent
   in the window. The initial term on the left of (5) is
   $\kappa L$, exactly $\log(x+1)+(\kappa-1)L$. Thus
   $$
    \sum_{i>0}\big(A_i+v_3(u_i)\big)
      \le (1-1/\kappa)O'+o(L).
   $$
   This applies in particular to the report's $L=2\cdot3^r+1$,
   and does not depend on whether the path descends below its
   original start. It counts all steps since the ascent, including
   the six steps to $H_r$ if that checkpoint is used.
2. **Any fixed positive start.** As $H\to\infty$, the same bound
   holds with $O$ and $o(H)$, including the mark at zero. Here
   $O=\Omega(H)$, since each even step halves the value and each
   odd step multiplies it by at most two, while the endpoint is
   at least one. Consequently the largest fixed number of odd
   runs together contain at most $1-1/\kappa+o(1)$, about **36.91%**,
   of all odd inputs. This is a bound on concentration of odd steps,
   not on their frequency among all shortcut steps.

The proof returns to the two exponent coordinates that started
this investigation, now across unrestricted switches. It still
permits a path whose growth is spread among many short runs.
A global descent proof would have to address that case. No
positive divergent example or bound on cycle lengths follows.

## Verification boundary

[ShiftBridge.lean](../../lean/Collatz/ShiftBridge.lean) proves the
exact sum, positivity, the initial run identity and the connector
bound in natural-number form. Its `SuffixBound` uses an integer
upper bound on suffix multipliers. `even_bound` uses the number
of even inputs in place of $d_i$. The Subspace Theorem argument
and its asymptotic conclusions here are written mathematics.
[Direct checks](check_switches.py) verify the local terms, gaps and
norm product (4) for 4,476 selections with 54,688 bridges, including
643 with the final odd run extending past the endpoint.
