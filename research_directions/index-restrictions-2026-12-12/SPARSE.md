# An arbitrarily sparse recurrent set of indices

Let $x=27k+20$ and let $F$ be the landing map on indices, with 0
absorbing. We prove a restriction for **every** nonconverging orbit.
The density here counts candidate indices. It is unrelated to the
frequency of visits along one orbit.

## Theorem

There are explicit sets $A_d\subseteq\{0,\ldots,3^d-1\}$ for
$d\ge3$, beginning with the six classes $6,9,15,18,24,26\bmod27$,
such that

1. $A_{d+1}$ reduces into $A_d$ modulo $3^d$.
2. For each $d$, every orbit of $F$ avoiding 0 visits $A_d\bmod3^d$
   infinitely often. Every positive cycle meets it.
3. $|A_d|=O(3^{0.95d})$. In particular the fraction of allowed
   residues tends to zero.

Even a **single decidable set of density zero** suffices. Take
$D(k)=\max(3,\lfloor\log_3 k\rfloor)$ for $k>0$, $D(0)=3$, and put

$$
 \mathcal A=\{k:k\bmod 3^{D(k)}\in A_{D(k)}\}.
$$

Every orbit avoiding 0 visits $\mathcal A$ infinitely often, and its
size in **any** interval of $X$ consecutive indices is $O(X^{0.95})$.
The Collatz conjecture is therefore equivalent to convergence just
on $\mathcal A$. The [sharp exponent result](EXPONENT.md) refines the
count and explains why many distinct residues are needed by this method.

Here are the first sizes from [the executable test](sparse.py). They
are for this nested construction. The [individually optimized
sets](GRAPH.md) can be smaller at a given depth.

| $d$ | Modulus of $k$ | Number of classes | Fraction |
|---:|---:|---:|---:|
| 3 | 27 | 6 | 22.222% |
| 4 | 81 | 15 | 18.519% |
| 5 | 243 | 30 | 12.346% |
| 6 | 729 | 69 | 9.465% |
| 7 | 2,187 | 140 | 6.401% |
| 8 | 6,561 | 348 | 5.304% |
| 9 | 19,683 | 944 | 4.796% |
| 10 | 59,049 | 2,177 | 3.687% |
| 11 | 177,147 | 5,387 | 3.041% |
| 12 | 531,441 | 12,104 | 2.278% |
| 13 | 1,594,323 | 31,516 | 1.977% |

## 1. Finding distinguished visits

Write $R=\{182,263,425,506,668,722\}\bmod729$ in shortcut coordinates.
The [six-class theorem](GRAPH.md) supplies infinitely many visits to
$R$ whenever the positive trajectory avoids 1. Start the clock at its
first such visit. All subsequent values are units modulo 3.

Give a shortcut step with parity $b$ the integer score $317b-200$.
Write $s(t)=317o_t-200t$ for the running sum, where $o_t$ counts the
odd inputs before time $t$. This score strictly overestimates
200 times the logarithmic gain in base two on odd inputs of a
nonconverging orbit. Indeed for $n>16384$,

$$
 (3+1/n)^{200} < 2^{317}.
$$

The checker verifies this inequality at 16384 with integer powers.
It verifies descent for every start from 2 through 16384 in at most
105 shortcut steps. Strong induction gives convergence there. Thus on
an orbit avoiding 1, for a fixed $\delta=317-200\log_2(3+1/16384)>0$,

$$
 s(t)-s(i)\ge 200\log_2(x_t/x_i)+\delta(o_t-o_i),
 \qquad 0\le i\le t. \tag{1}
$$

There are infinitely many odd inputs, since an infinite tail of
halvings is impossible. Consequently $s(t)\to+\infty$ even for a
hypothetical positive cycle. Select the visits to $R$ at which $s$
is at least as large as at all earlier $R$ visits. There are
infinitely many of them. We call these score records.

## 2. Controlling the part between two visits

The following small integer table is defined and checked in
`potential()` in [sparse.py](sparse.py). Start with value $p=0$
on $R$, leave other residues unset, and propagate maxima along
$u\to v=365(3^b u+b)\bmod729$. Do not update entries of $R$ or
propagate out of 728 or 364. After stabilization, every unit except
364 is assigned. Verify for every edge with $u\ne728,364$ among
these units and $v\notin R$ that

$$
 p(v)\ \ge\ p(u)+317b-200 .
$$

Set $P=p$ except for $P(728)=400$ and $P(364)=200$. The maximum of
$P$ is 502. The checker tests the inequalities on $p$ **before**
changing these two values. It checks all 486 unit residues or their
stated exclusions, so the relaxation need not be trusted.

For any score record at time $t$ and any $0\le i\le t$ we have

$$
 200(t-i)-317(o_t-o_i)\le P(x_i\bmod729). \tag{2}
$$

For an ordinary residue, start at the last $R$ visit at or before
$i$. The segment to $i$ cannot contain 728 or 364 because escaping
them leads directly to $R$. The potential bounds the gain on this
segment, and the score at its start is at most $s(t)$. For 728
the remaining path to $R$ has some number of odd steps and then
two steps, with total score at least $-400$. For 364 just one step
remains. Apply the record inequality at this next visit, which is
no later than $t$. This proves (2) in all cases.

## 3. An algorithm using only the low ternary digits of the index

Given $k\bmod3^d$, take the representative $0\le k<3^d$.
Start at $v=27k+20$ and reject if $v\bmod729\notin R$. Run a
backward search, branching at each step as follows.

* The even predecessor is $2v$.
* For $v\equiv2\bmod3$, also try the odd predecessor $(2v-1)/3$.
* At each node, with $\ell$ steps taken and $j$ odd inversions,
  require $3\nmid v$ and $200\ell-317j\le P(v\bmod729)$.
* Accept the index as soon as any path passes these tests with
  $h=d-3$ odd inversions. Otherwise reject.

The score bound gives $200\ell\le317h+502$, so the test is finite.
It depends only on the initial residue. After $j$ odd inversions
a change of $3^d$ in $k$ changes the current $v$ by
$2^\ell 3^{d+3-j}$, a multiple of 729 through $j=h$. All guards,
including the odd inversion, are therefore unchanged. Positivity
holds even with the least representative because an allowed odd
inversion has input at least 2. Truncating a successful path proves
the nesting assertion.

A score record with at least $h$ preceding odd inputs supplies the
required path by (2). This proves recurrence for every fixed depth.
For the adaptive depth use $x_t\le 2^{o_t}x_0$. It implies

$$
 \log_3 k_t \le \log_3 x_0+o_t\log_3 2
$$

at a visit with index $k_t>0$. As $\log_3 2<1$, eventually
$D(k_t)-3\le o_t$. Thus the **same** records eventually pass the
adaptive test too.

## 4. Counting the possible endpoints

For $h\ge1$ stop the reverse path just at its $h$th odd inversion.
Written forward, its first letter is odd. Its length is at most
$L=\lfloor(317h+502)/200\rfloor$. The number of such binary words
is at most

$$
 \sum_{\ell=h}^L\binom{\ell-1}{h-1}=\binom{L}{h}.
$$

A word of length $\ell$ and odd count $h$ has affine equation

$$
 2^\ell x_{\rm end}=3^h x_{\rm start}+B.
$$

The word determines the endpoint modulo $3^h$ since $2^\ell$ is
invertible there. There are at most $3^6$ lifts to the full endpoint
modulus $3^{d+3}=3^{h+6}$, and hence at most as many possible
indices per word. This is where the ternary modulus enters.

For $\alpha=317/200$, put
$\beta_\alpha=\alpha^\alpha/(\alpha-1)^{\alpha-1}$.
The binomial theorem with $z=1/(\alpha-1)$ gives

$$
 \binom{L}{h}\le(1+z)^L z^{-h}=O(\beta_\alpha^h).
$$

The strict inequality $\beta_\alpha<3^{0.95}$ is the integer
comparison $317^{317}<3^{190}117^{117}200^{200}$, included in
the checker. This proves the bound on $|A_d|$.

On $3^d\le k<3^{d+1}$ the adaptive test takes at most
$2|A_d|$ indices for $d\ge3$. Geometric summation bounds the count
below $X$ by $O(X^{0.95})$. In an arbitrary interval of length
$X\ge27$, take $d=\lfloor\log_3 X\rfloor$. Points below $X$
are already accounted for. Every remaining candidate reduces
into $A_d$ by nesting, and each such residue occurs at most
three times in the interval. This proves the uniform statement.

## 5. Search time and the outstanding quantifier

There is a uniform $O(d+\log(x+1))$ shortcut time to reach 1 or a
level-$d$ candidate from any positive start $x$. For the adaptive
test the bound is $O(\log(x+1))$. These count shortcut steps and
exclude the cost of running the membership test.

Indeed the first $R$ visit or 1 takes $O(\log(x+1))$ steps by
[the graph bound](GRAPH.md). At a first visit $x_0$ its logarithm
is $O(\log(x+1))$, since a step at most doubles the value.
Work from there, stopping the estimate if a value at most 16384
is reached, since those starts have a uniform finite time to 1.
Until that happens, (1) holds. It gives
$o_t\ge(200/317)(t-\log_2 x_0)$ and
$s(t)\ge\delta o_t-200\log_2 x_0$. Thus after a sufficiently large
constant times $d+\log_2(x_0+1)$, the score is at least $317d$.
Within another $O(d+\log(x+1))$ steps there is an $R$ visit or a
small value, again by the graph bound. The highest score among the
visits up through that visit is a record with at least $d$ prior
odds. For the adaptive test replace $d$ in this argument by
$\lceil3\log_2(x_0+1)\rceil+3$. At this many prior odds the
inequality in Section 3 guarantees enough history for the adaptive
test. A strictly positive return can be found by starting one
shortcut step later.

The preceding proof gives $\forall d$ infinitely many suitable
visits. For a periodic orbit a maximum among its $R$ visits works at
all depths by extending the past periodically. For an unbounded
orbit the selected index may change with $d$. A density tending
to zero does not eliminate these orbits.

Run `python3 -B sparse.py --check --depth 13` to reproduce the
bounds and counts, or `python3 -B sparse.py --index 182` for an
individual index. This is an ordinary proof with finite integer
checks. The six-class hitting theorem used here is also in Lean.
