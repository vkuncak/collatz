# Why the backwards graphs must grow exponentially

[Chapter 79](../lean/book/Chapter79.html) · [Languages](backward_languages.md) · [Guide](../guide/binary_transducers.md)

For the shortcut write $E_n=\{x:T^n(x)=1\}$ and $B_n=\bigcup_{j\le n}E_j$.
Use ordinary integers and all binary encodings with arbitrary leading
zeros. The theorem works even on strings of exactly $n$ bits.

## A lower bound for both questions

**Theorem.** Let $n=d+t$, $d\ge16k$, $t\ge20k$, $k\ge1$. For any
set $S$ with $E_n\subseteq S\subseteq B_n$, the table
$$
    \big[ x+2^d q\in S \big]_{0\le x<2^d,\ 0\le q<2^t}
$$
contains an identity submatrix of size $2^k$. Thus **at least**
$2^{\lfloor n/36\rfloor}$ states are required for $n\ge36$,
for either the exact or cumulative question. This holds in
either reading direction, even for nondeterministic automata.
A deterministic stream needs linearly many bits of memory, even
with a free clock. The support bound from
[Chapter 78](backward_languages.md) gives a linear upper bound
on bits as well.

Each state at a cut can combine any prefix reaching it with
any suffix accepted from it. These pairs form a rectangle of
ones in the table. Covering an identity matrix by such rectangles
requires at least its side length. Reversal interchanges rows and
columns and reverses each word, leaving the bound unchanged.
The argument applies separately to each allowed cut, including
in a branching program whose transition table changes by layer.

The numerical constant comes from a self-contained construction.
The main statement below transfers **any** count of distinct
ancestors prime to three. It is this transfer that connects the
inverse-tree literature to a lower bound on memory.

## The binary and ternary restrictions

Let the prefix have low value $x<2^d$, with $h$ rises and
$c=T^d(x)$. The binary restriction of the question about a set
$S$ at time $d$ becomes a **ternary** restriction of $S$,
$$
        T^d(x+2^d q)\in S \quad\Longleftrightarrow\quad c+3^h q\in S.
$$
At $h=0$, $x=c=0$. Otherwise $0<c<3^h$ and $3\nmid c$.
An odd step ends at 2 modulo 3. Halving a unit keeps it a unit.
For the strict upper bound use the [carry invariant](binary_transducers.md).

**Realization theorem.** Every $c$ in that range prime to three
occurs for **every** $d\ge4h$. By the [inverse time bound](inverse_lengths.md)
we can reach $c$ using $h$ odd steps in at most $4h$ total
steps. Prepend halvings to reach exactly $d$. Any resulting
source $x$ satisfies $3^h x\le2^d c<2^d3^h$, as required.
This uses the inverse construction of
[Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185)
as verified in [FirstTime](../lean/Collatz/FirstTime.lean).

In particular the layer after $d$ low bits of $E_{d+t}$ consists
of a subset of the ternary restrictions of $E_t$ through depth $d$,
including **every** unit restriction of depths up to $\lfloor d/4\rfloor$.
The same holds for $B_{d+t}$ with $t\ge1$, since then even a visit
before the cut is recognized by $B_t$ after it.

Let $U_t$ be the number of integers in $E_t$ prime to three.
At most $2+dU_t$ distinct residuals are needed for the exact
question at this layer. Allow one for rejection and one for
$h=0$. Every nonempty residual at $h>0$ has a successful
continuation with $c+3^h q=y$ for some such unit $y$. The pair
$(h,y)$ fixes $c=y\bmod3^h$ and hence fixes the residual.
For the cumulative question at $t\ge1$ replace $U_t$ by
$U_t+U_{t-1}$.

## Isolating one multiple of a power of two

**Lemma.** If $a>0$ and $y$ has at most $r$ rises in $s$ steps,
then either $y=2^s a$ or
$$
                  2^s\le 4^r |y-2^s a|.
$$
For $y=2^s a+z$ with $z>0$ use the common parities of $y,z$ through
$s$ steps. A rise at most doubles and a fall halves. Hence
$2^s\le 2^s T^s(z)\le4^r z$.

If $y=2^s a-z$ with $0<z<2^s$, put $w=2^s-z$. This time $y$
shares its parities with $w$. For $u$ rises the carry is an
integer strictly below $3^u$, so
$$
           3^u(2^s-z)\le 2^s T^s(w)\le 2^s(3^u-1).
$$
This gives the stronger $2^s\le3^u z$. Larger distances need
no argument.

**Consequence.** Let $r>0$ and $s\ge4r$. The only possible
member of $B_{s+r}$ at distance strictly below $3^r$ from
$2^s a$ is the center itself. Indeed $2y\ge2^s$ in this
neighborhood. Membership gives $T^s(y)\le2^r$. If $u$ counts
the rises, then
$$
             3^u y\le2^s T^s(y),\qquad 3^u\le2^{r+1}<3^{r+1}.
$$
Thus $u\le r$, which settles the claim since $4^r3^r<2^s$.

## From ancestors to a square of answers

**Transfer theorem.** Take $r>0$, $d,s\ge4r$ and $t=s+r$.
The table at the cut contains an identity submatrix of size
$U_r$. For each unit $a$ in $E_r$ write
$$
        2^s a=3^r q_a+c_a,\qquad 0\le c_a<3^r .
$$
All $c_a$ are units. They are distinct since $2^s$ is invertible
modulo $3^r$ and $a\le2^r<3^r$. We have $q_a<2^t$.
Choose $p_a<2^d$ realizing the column with $r$ rises and
remainder $c_a$. After $d$ steps from the row $p_b$ and
column $q_a$ the height is
$$
                    3^r q_a+c_b .
$$
For $b=a$ the $s$ halvings and last $r$ steps reach 1 at the
deadline. Every other case misses even $B_{s+r}$ at the cut,
by isolation. Thus the claim holds for any test between the
two. For example $d=s=8$, $r=2$ gives the following four inputs.

| Row | $q=28$ | $q=113$ |
|---:|---:|---:|
| $p=96$ | **7264** | 29024 |
| $p=196$ | 7364 | **29124** |

The two bold entries are at 1 at step 18. Neither other entry
has reached 1 by step 18.

Every unit target has at least two distinct unit ancestors
four steps earlier. Use four halvings or one rise padded with
halvings, by the inverse time bound. Different targets have
disjoint preimages. Thus $U_{4k}\ge2^k$. Taking $r=4k$
proves the opening theorem.

## Rates and literature [NoLean]

The count $U_t$ is the pruned leaf count $N_t^*(1)$ in
[Kontorovich and Lagarias, §6.1, (6.2)](https://arxiv.org/abs/0910.1944).
It counts **all** the preimages at this exact depth that
are units, including starts that reached 1 sooner. The
[Applegate and Lagarias tree estimates](https://doi.org/10.1090/S0025-5718-1995-1270612-0)
as stated in Kontorovich and Lagarias, Theorem 2.4, give
$1.302053^t\le U_t\le 1.358386^t$ for all sufficiently
large $t$. We use this published benchmark without requiring
any conjectural growth rate.

Write $A_n$ for the minimum complete deterministic state count
on padded low-bit-first words, for either $E_n$ or $B_n$, and put
$\beta=\log_2(1.358386)$. Then
$$
 \frac{\log_2(1.302053)}9\,n-O(1)
 \le \log_2 A_n
 \le \frac{\beta}{1+\beta}\,n+O(\log(n+1)).
$$
The coefficients are about $0.04231$ and $0.30647$. For the
lower bound take $r=\lfloor n/9\rfloor$ and $d=4r$. For the
upper bound sum the layer bounds. Each layer with $d<n$ costs
at most $\min(2^d,O((n+1)2^{\beta(n-d)}))$. Balance the two
exponents. At depth $n$ at most the four subsets of $\{0,1\}$
remain and later layers have only the two terminals.

The rectangle argument is the classical method of
[Glaister and Shallit, Theorem 1](https://doi.org/10.1016/0020-0190(96)00095-6).
Our application builds the pairs from the common inverse time
and the isolated multiples. These are state bounds for sequential
readers. They do not give a gate lower bound on a general circuit
with simultaneous inputs, nor imply anything about the regularity
of the infinite union by themselves.

## Formal scope

[StreamColumns](../lean/Collatz/StreamColumns.lean) and
[StreamBasinWidth](../lean/Collatz/StreamBasinWidth.lean) give
the two directions of the restriction calculation and the width
bound. [StreamBranches](../lean/Collatz/StreamBranches.lean)
through [StreamCross](../lean/Collatz/StreamCross.lean)
prove the branching, isolation, identity matrix and four-input
example. [StreamCoverCut](../lean/Collatz/StreamCoverCut.lean)
through [StreamExponential](../lean/Collatz/StreamExponential.lean)
give the rectangle lower bound, both input orders and the transfer
from any list of distinct unit ancestors. See the
[receipt](../lean/stream_exponential_verification.txt).
The historical tree estimates and the asymptotic calculation
are separate from these unconditional kernel proofs.
