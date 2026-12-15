# Certifying an interval, its all-time peak and the inverse problem

[Guide](../guide/drop_scan.md) · [Chapter 44](../lean/book/Chapter44.html) ·
[Lean dependencies](../lean/drop32_verification.txt) ·
[Discovery code](../research_directions/inverse-error-2026-12-15/drop32.cpp)

Write $T$ for the shortcut, $T(2a)=a$ and $T(2a+1)=3a+2$.
Let $\sigma(x)$ be the first $j$ with $T^j(x)<x$, or infinity.
All deadlines include the endpoint. The starting interval in the numerical
statements is $1\le x\le 2^{32}$. It includes one more input than the
positive part of the table $0\le x<2^{32}$ used to define first arrivals.
The additional input is even.

## A column, a deadline and a return

For $k>0$, write $M(k,t)=\max_{2^{k-1}\le x<2^k}T^t(x)$ and
$R(k,t)=\max_{i\le t}M(k,i)$. A column with $M(k,t)<2^{k-1}$ gives
a strict drop on the whole band. This asks every row to be low
at the **same** time. It suffices to find
$$
             \forall x\in[2,N]\quad\exists j\le D,\quad T^j(x)<x .
$$
Then every positive start through $N$ converges, by strong induction.
A density bound on the exceptional set alone leaves the induction
incomplete. The parity estimates in [D1](../guide/collatz_research_guide.md#62-exact-parity-concentration-and-classical-first-descent)
help explain why most branches can be removed early. They do not
supply the finite check below.

For all future heights there is a weaker sufficient condition.
If every $x<N$ returns below $N$ at some positive time through $D$,
then every value ever reached from the table occurs **before** $D$.
Indeed a first visit at or after $D$ would admit an earlier visit by
starting at the return. Thus the number of new states per column is
zero from $D$ onwards. For $N=2^k$, $R(k,t)=R(k,D-1)$ for
$t\ge D-1$, by the [whole-table identity](../lean/Collatz/FirstBand.lean).
The individual $M(k,t)$ can change.

For $N>2$ the drop condition implies this return condition, since
$0,1$ return immediately. The converse need not hold with the same
deadline. For $N=12$ every row returns below 12
within five steps. Only 9 and 11 leave the table at step one.
They return at steps two and five respectively. But 7 first drops
below itself after seven steps.
[DropClock](../lean/Collatz/DropClock.lean) proves the two sufficient
conditions.

## A certificate for all future heights

Supply a target height $H>N$, an earliest date $U$, a deadline $D$
and a list $L$ of possible pairs (start, time). For each $1<x\le N$
verify the existence of a drop at $j\le D$ such that for $i<j$
$$
    T^i(x)<H\quad\text{or}\quad
    \big(T^i(x)=H,\ U\le i,\ (x,i)\in L\big).
$$
A certified drop can be later than the first drop. Each path
reaching $H$ then factors through **one of the listed visits**.
Follow the path to the certified drop if the visit was later,
and apply the same argument to the smaller start. This process
terminates. More precisely, a hit from $x$ at $t$ gives
$(z,i)\in L$ with $z\le x$, $s+i=t$, $T^s(x)=z$ and $T^i(z)=H$.
All heights are at most $H$, and a hit takes at least $U$ steps.
These are [general Lean theorems](../lean/Collatz/DropPeak.lean).

For the computation, split by parity of the parameter in
$x+dm\mapsto y+sm$. When $y<x$ and $s\le d$ the row family
drops together. The sharp shifted growth inequality
$$
       2^i(T^i(x)+1)\le3^i(x+1)
$$
bounds the first $k$ steps of all starts by a number strictly below
$H$ if $3^k(N+1)\le2^kH$. At the leaves precompute the $2^w$
pairs $(T^w(r),3^{h_w(r)})$, where $h_t$ counts odd inputs.
For $y=r+2^wq$ one lookup gives $T^w(y)=T^w(r)+3^{h_w(r)}q$.
The guard $y<\lfloor 2^wH/3^w\rfloor$ excludes **every** hidden tie
or overshoot by the same growth inequality. If the guard fails or
the sampled times miss a drop, replay the original row step by step.
An accepted jump cannot lose a possible visit at the proposed record.
See [the checker](../lean/PrefixScan.lean), [block proof](../lean/Collatz/DropBlocks.lean)
and [tree proof](../lean/Collatz/DropTree.lean).

## The precise range and two clocks

For $N=2^{32}$ use $k=26$, batches of $2^6$, $w=11$, at most
38 jumps, and up to 447 single steps on the fallback path.
Thus $k+38w=444\le447$. The numerical proof
[DropNative](../lean/Collatz/DropNative.lean) verifies the certificate.

| Quantity | Shortcut | Ordinary | One witnessing start |
|---|---:|---:|---:|
| Latest first drop over $2\le x\le N$ | 447 | 729 | 2,788,008,987 |
| First date of the all-time peak | 189 | 326 | 4,015,548,263 |
| Peak value | 3,562,942,561,397,226,080 | 7,125,885,122,794,452,160 | 4,015,548,263 |

The drop witness first falls below itself at $2\,710\,690\,535$.
Every start in $[1,N]$ reaches 1 on both clocks. This gives
$M(32,189)=H$ and $R(32,t)=H$ **if and only if** $t\ge189$,
where $H$ denotes the shortcut peak. Every column from 447 onwards
introduces zero new states in the table below $2^{32}$. There is no
claim that 447 is the least such threshold or the time to reach 1.

At a strict drop $3^{h_t(x)}<2^t$ by the affine lower bound.
Since $2^{447}\le3^{283}$, at most 282 of these steps had odd
inputs. Expanding the walk takes at most 729 steps. The witness
has 282 odd inputs and a partly expanded odd step cannot drop.
For the peak each ordinary entry is a shortcut entry or twice
the following shortcut entry. The common last 189 steps proved below
include 138 odd inputs. The doubled peak is reached one ordinary
step before that shortcut endpoint, hence no earlier than 326.
See [DropOrdinary](../lean/Collatz/DropOrdinary.lean).

## Five visits settle infinitely many deadlines

Fix a target $H$ with a certified list as above. An eligible
pair reaches $H$ within the requested deadline $n$. For a given
pair $(x,t)$ the multiplier is $p=3^{h_t(x)}/2^t$. We compare all
eligible starts, including those larger than $N$.

**Reduction.** Suppose a listed visit $(x,t)$ has
$x+\lfloor t/3\rfloor\le N$ and wins both on least start and
on largest multiplier among eligible listed pairs. It wins both
comparisons globally. Indeed every maximizing source $v$ satisfies
$$
  v\le \left\lfloor H/p_{\max}\right\rfloor
    \le x+\lfloor t/3\rfloor
$$
by [the inverse bound](../lean/Collatz/LeastShift.lean).
A best multiplier cannot have a dropping prefix, since deleting it
strictly improves the multiplier at an earlier date. Therefore that
visit is itself listed. A least source is at most $x$, and the
factorization through a listed pair gives an eligible listed visit
with the same least source. The [general proof](../lean/Collatz/DropInverse.lean)
applies with any target satisfying the certificate.

For the record $H$ the following is the **global** answer.
The final column is the error $\lfloor H/p_{\max}\rfloor-x$.

| Deadline $n$ | Least start $x$ | Date $t$ | Odd inputs | Error |
|---|---:|---:|---:|---:|
| 189 | 4,015,548,263 | 189 | 138 | 1 |
| 190–192 | 2,677,032,175 | 190 | 139 | 1 |
| 193–195 | 2,379,584,155 | 193 | 141 | 1 |
| 196 | 2,115,185,915 | 196 | 143 | 2 |
| 197 onward | 1,410,123,943 | 197 | 144 | 1 |

Before 189 any successful start is larger than $N$. The five rows
are the positions 8, 7, 4, 1 and 0 on the same trajectory from
$1\,410\,123\,943$. Thus for every $x\le N$ we have
$$
 T^t(x)=H\quad\Longleftrightarrow\quad
 \exists s,\quad t=s+189,\quad T^s(x)=4\,015\,548\,263 .
$$
The [five-row calculation](../lean/Collatz/DropTable.lean) uses
kernel reduction. Its application to all starts uses the compiled
check. The identity explains why the fastest start differs from the
traditional record holder. It also gives a concrete example where
the inverse error rises and then falls even though the choice of
source always agrees with the best multiplier.

## Prior records and trust

[Oliveira e Silva](https://doi.org/10.1090/S0025-5718-99-01031-5)
studies excursion and stopping-time records.
[Kontorovich and Lagarias, Table 3](https://arxiv.org/pdf/0910.1944#page=13)
already give the shortcut height $H$ at $1\,410\,123\,943$.
[Roosendaal’s path record 44](https://www.ericr.nl/wondrous/pathrecs.html)
uses that start. [Glide record 22](https://www.ericr.nl/wondrous/glidrecs.html)
gives 729 ordinary steps at $2\,788\,008\,987$.
We claim no first discovery of those records. The exact dependence
on the deadline, common final segment and comparison with the
inverse estimate answer further questions. The compiled calculation
also gives a much smaller interval than
[Bařina’s reported verification](https://doi.org/10.1007/s11227-025-07337-0)
below $2^{71}$.

The earlier [kernel calculation](../lean/Collatz/PrefixMerge.lean)
through $2^{22}$ remains independent. The $2^{32}$ proof uses one extra
native-evaluation axiom, confined to `DropScan.checked32`
and its consequences. The [witnesses](../lean/Collatz/DropWitness.lean)
and proofs that the checker is sound are independent of that axiom.
No externally verified interval enters. See the [commands and checks](../research_directions/inverse-error-2026-12-15/README.md#18-a-drop-deadline-and-an-all-time-record).
