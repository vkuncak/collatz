# Smaller adaptive partners, first returns and long ascents

Let $x=27k+20$. Write $T$ for the shortcut map, $F$ for the index
update and $G$ for `sparseStep`, the first positive $F$-return to the
[adaptive set](../../index-restrictions-2026-12-12/SPARSE.md) or zero.
A smaller partner in this note is itself adaptive. The proofs are
ordinary mathematical proofs with separate finite checks.

For $d\ge 3$ put

$$
 Q_d=\lceil349d/700\rceil+19,\qquad
 B_d=\{3^d\le k<3^{d+1}:3^{Q_d}\mid4k+3\}.
$$

**Results.** For every $k\in B_d$ the indices $k$ and $a=(k-6)/9$
are adaptive, and $0<a<k$. There are
$\Theta(3^{351d/700})$ such pairs in the indicated interval.

* An explicit fraction tending to $1/64$ has $F(k)=F(a)$ and
  $G(k)=G(a)$. Five further dyadic conditions give $G(k)<k$ after
  exactly two $F$ steps. This gives $\Omega(X^{351/700})$ certified
  strict adaptive descents below $X$.
* All but an $O(d^{-1/2})$ fraction of $B_d$ have a certified merger
  with this same smaller partner in $O(d)$ shortcut steps. This
  estimate uses the earlier affine coalescence theorem.
* Every fixed finite shortcut prefix occurs infinitely often in these
  sets, including arbitrarily long sequences of **strictly increasing
  first adaptive returns** with word `111100`. There are also inputs
  requiring $\Omega(\log k)$ steps for the specified partner comparison,
  even allowing unequal clocks.

These statements give new families for induction within the adaptive
set. The relative estimate is on $B_d$, with no claim that these sets
exhaust the adaptive starts.

## 1. Extending an adaptive history

Put $R=\{182,263,425,506,668,722\}\bmod729$. At a shortcut endpoint
in $R$ with index $k$, the adaptive test at $D(k)=\max(3,\lfloor
\log_3 k\rfloor)$ needs $D(k)-3$ odd inversions. Each reversed prefix
of length $t$ with $o$ odd inversions must stay among units modulo 3
and have debt $200t-317o$ at most the residue potential $P$ of its
current node. The [original test](../../index-restrictions-2026-12-12/SPARSE.md)
can equally use the actual endpoint or its low-digit representative.

**Extension lemma.** Start at an adaptive index $k$. Any subsequent
$R$ visit with index $j$ setting a record for the cumulative score
$317o-200t$ among $R$ visits since departure is adaptive. Include
time zero in the record comparison.

Indeed all reversed prefixes back to departure satisfy the debt guard
by [the record inequality](../../../lean/Collatz/Sparse/Potential.lean).
The debt on arrival back at the starting point is nonpositive.
Append the original successful history. Its guards still hold, since
only a nonpositive debt was added. There are enough odd inversions:
each odd step multiplies the shifted point $x+1$ by $3/2$ and each
even step decreases it. Hence

$$
 27j+21\le(3/2)^o(27k+21)<27\cdot 3^{D(k)+1+o},
 \qquad D(j)\le D(k)+o.
$$

Truncate when $D(j)-3$ odd inversions have been taken. This proof
also works when the departure history has length zero.

## 2. A uniform budget for continuing backwards

**Finite lemma.** From any positive unit $v$ there is a choice of
successive unit-preserving odd inversions, with doublings inserted,
for which every prefix ending at the $j$th odd inversion uses at most
$(7j+47)/6$ doublings.

Here and below unit means coprime to three. The
[certificate](inverse_budget.cpp) uses $M=3^{12}$ and constructs
an integer table $0\le H\le47$ on units modulo $M$. For each of the
$1,062,882$ units $u$ modulo $3M$ it verifies that there is an
$e\in\{0,\ldots,9\}$ with

$$
 2^e u\equiv 2\text{ or }8\pmod9,\qquad
 6e+H((2^{e+1}u-1)/3\bmod M)\le7+H(u\bmod M).
$$

This is a complete finite check. To produce the table, initialize
$H=0$. For each lift of each entry find the minimum of
$6e+H(\text{child})-7$ over legal choices, then raise the entry
to at least the maximum of these minima over its three lifts.
The code computes the minima by sweeping the cycle of inverse
doubling twice and **independently checks** the displayed inequalities
in ordinary residue order. The construction need not be optimal.
The reported maximum is 47 and no checked choice needs more than
seven doublings.

For an actual $v$, use the choice for $u=v\bmod3M$. After doubling
$e$ times, the odd predecessor $(2^{e+1}v-1)/3$ is a positive odd
unit. Its residue modulo $M$ is exactly the checked one. Summing
the inequalities along any number of such choices proves the lemma.

**High valuation criterion.** Suppose $D(k)\le d$, $k>0$, and
$3^q\mid 4x+1$ for an integer $q\ge349d/700+20$. Then $k$
is adaptive.

Indeed $x\equiv182\bmod729$ and the first two inverse doublings
reach residues 364 and 728 with allowed debts 200 and 400. The next
$q-6$ odd inversions are possible and stay in residue 728: after
$j$ of them the value plus one is $2^j(4x+1)/3^j$. The debt only
decreases on these inversions. Stop earlier if enough odds have
already been obtained.

Otherwise at most $d+3-q$ further odd inversions are required.
Continue by the finite lemma. At any intermediate node through the
$j$th additional odd inversion, including just before that inversion,
the debt in its block is bounded above by

$$
 400-117(q-6)+200(7j+47)/6-117(j-1).
$$

This increases with $j$. At $j=d+3-q$ it is
$(18808+698d-1400q)/6$, at most $-1366$, the minimum of $P$.
Thus all nodes pass. This is a uniform certificate on actual integers
with no assumed distribution of past histories.

## 3. A smaller adaptive comparison and a strict return descent

Now take $k\in B_d$. Since $4k+3$ is divisible by nine,
$k=9a+6$ with $0<a<k$. Put $y=27a+20$. Then

$$
 x=9y+2,\quad 4x+1=27(4k+3)=9(4y+1).
$$

Both indices meet the preceding criterion, even after losing two
ternary digits at $y$.

Suppose $y=46+64m$, so $x=416+576m$. Both paths land at the same
point in six steps:

$$
 y\xrightarrow{011100}20+27m,
 \qquad x\xrightarrow{000001}20+27m.
$$

The residues strictly between the endpoints are respectively
$10,2,17,26,13$ and $10,5,16,8,4$ modulo 27. Thus these are actual
first landings. Neither arm can hit one before arriving in $S$.
Also $m\equiv19\bmod27$ since $y\in S$. Therefore $m$ is not
adaptive. Both $G$-returns continue from the identical intermediate
point and have equal destinations. This is a smaller adaptive
merger even when the common return is large.

For a strict descent require $20+27m$ to have next word $1^r00$,
$6\le r\le10$. This is a single additional class modulo $2^{r+2}$
of $m$: $21+27m\equiv 2^r3^{-r}\bmod2^{r+2}$. Its endpoint $z$
satisfies

$$
 4z+1=(3/2)^r(21+27m).
$$

After departure the residues are 17, then 26 until the first
halving, then 13 and 20. This is the next first landing and
$z\equiv182\bmod729$ since $r\ge6$. The score from $y$ to $z$ is
$317(r+3)-200(r+8)=117r-649>0$. There was no intervening $R$
visit. The extension lemma on the **smaller arm** makes the index of
$z$ adaptive. Since $(3/2)^{10}<60$,

$$
 z<15(21+27m)<416+576m=x.
$$

Consequently $G(k)=G(a)=(z-20)/27<k$ and both first positive
adaptive returns take exactly two $F$ steps. For instance,

$$
 G(147808897907859906496664038427613742116)
 =19730106184356055634045669680248489624 .
$$

## 4. How often the comparison works

The indices in $B_d$ form a progression with step $3^{Q_d}$, of
length $N_d=2\cdot3^{d-Q_d}$ for all sufficiently large $d$.
The corresponding $y$ have odd step $3^{Q_d+1}$. Hence the early
merger class has fraction $1/64+O(1/N_d)$. The disjoint strict
descent classes just proved have combined fraction
$\sum_{r=6}^{10}2^{-(r+8)}+O(1/N_d)$. Applying this to the previous
complete ternary interval below $X$ gives the stated lower count.

Apply [Theorem A](../../affine-coalescence-2026-12-12/COALESCENCE.md)
to $y,9y+2$ through $n=\lfloor\log_2 N_d\rfloor$ steps. Among
$N_d$ consecutive terms of an odd-step progression at most
$O(N_d/\sqrt n)$ fail the class identity at time $n$. This is the
claimed $O(d^{-1/2})$ exceptional fraction. A shortcut meeting suffices
for induction: follow the common path to the next adaptive visit or
one using the [hitting theorem](../../../lean/Collatz/Sparse.lean).
The two adaptive clocks may differ.

## 5. Long initial ascents and a limit of this comparison

For a prescribed binary parity word of length $L$ there is exactly
one class of $x\bmod2^L$ following it, by successively lifting the
parity bits. The $x$ in $B_d$ run with odd step. If $N_d\ge2^L$,
the prefix occurs, and for fixed $L$ it occurs infinitely often.
The first realization in these sets therefore has size at most
$O(2^{700L/351})$. The same statements hold for the adaptive source
$a$ of the comparison when the desired word is prescribed on its arm.

In particular $h$ successive words `111100` occur for arbitrary
$h$. Each is an actual first return
$64m+33\mapsto81m+42$ on indices. Its target is $15\bmod27$
and its score gain is 68. Thus the extension lemma gives **every**
one of these $h$ returns as an immediate $G$ step. Each strictly
increases the index. The run length can be proportional to the
binary length of the starting point. This precludes any fixed bound
on the number of forward adaptive returns needed for direct descent.
A later point in the run already has a smaller adaptive predecessor.

There are also arbitrarily long waits for the **particular partner**
$y$ above. Choose $L=\lfloor d/2\rfloor$ and require the first $L$
inputs of $x$ to be odd. For large $d$, $N_d\ge 2^L$ and
$y=3k+2>4\cdot6^L$. A meeting with both shortcut clocks $i,j\le L$
would give

$$
 \frac{3^{i+2}y+3^{i+1}-2^i}{2^i}
 =\frac{3^o y+B}{2^j},
 \qquad 0\le o\le j,\quad 0\le B<3^j.
$$

Indeed $B\le 3^j-2^j$ by induction, since the next offset is
either $B$ or $3B+2^j$.
The slopes cannot agree: their powers of two force $i=j$, after
which $o=i+2$ is impossible. Clearing denominators would then give
$y<4\cdot6^L$, a contradiction. This allows unequal clocks and
gives no obstruction to other smaller adaptive sources.

## Reproduce

Run the following in this directory. The first check supplies the
uniform finite lemma. The Python checks use the original adaptive
test on examples, including increasing runs through length 12.

```sh
g++ -std=c++17 -O2 -Wall -Wextra -pedantic inverse_budget.cpp -o /tmp/sparse-inverse-budget
/tmp/sparse-inverse-budget
python3 -B check.py
```
