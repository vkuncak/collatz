# Which index classes must an orbit visit?

Write $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs.
The landing map starts at $x=20+27k$ in $S=20+27\mathbb Z_{\ge0}$
and follows $T$ until the next visit to $S$ or the terminal value 1.
A return to $20+27j$ gives the index update $F(k)=j$.

**Six-class theorem.** If a positive orbit never reaches 1, the index
sequence visits the following union infinitely often.

$$
 k\bmod 27\ \in\ \{6,9,15,18,24,26\}.
$$

Equivalently, the shortcut orbit visits the union

$$
 x\bmod729\ \in\ \{182,263,425,506,668,722\}.
$$

This leaves $6/27$ of the indices and $2/243$ of all positive integers.
Every hypothetical nontrivial positive cycle must meet this union.
The conclusion requires neither a cycle nor growth to infinity. It
does not require visiting each of the six classes individually.

The [Lean proof](../../lean/Collatz/Residues.lean) gives a decreasing
rank bounded by $516x$, a hitting theorem for 1 or this union,
recurrence on every nonconverging orbit, and the resulting equivalence
with the Collatz conjecture. The [generator](make_weights.py) reproduces
the weights checked in Lean. The other moduli, logarithmic time estimate
and graph optimality below have ordinary proofs with a separate
[exact integer checker](check_graph.py).

## More sufficient sets

For every row take $M=27m$ and let $A$ be the indicated set of indices
modulo $m$. Set

$$
 D=\{x>0:x\bmod M\in\{20+27k:k\in A\}\}.
$$

Every positive input $x$ reaches 1 or $D$ within $O_m(\log(x+1))$
shortcut steps, allowing time zero. Consequently, if 1 is never
reached, every tail meets $D$. All visits to $D$ are visits to $S$,
so taking consecutive landings from $S$ preserves them. Convergence
on any one row implies global convergence.

| $m$ | $A$ | $\#A$ | Maximum weight |
|---:|---|---:|---:|
| 2 | 0, 1 | 2 | 19 |
| 3 | 0, 2 | 2 | 39 |
| 4 | 0, 1, 2, 3 | 4 | 18 |
| 6 | 0, 3, 5 | 3 | 42 |
| 8 | all | 8 | 18 |
| 9 | 0, 6, 8 | 3 | 127 |
| 12 | 0, 3, 6, 9, 11 | 5 | 47 |
| 18 | 0, 6, 9, 15, 17 | 5 | 244 |
| 27 | 6, 9, 15, 18, 24, 26 | 6 | 516 |
| 81 | 6, 9, 17, 18, 24, 33, 36, 42, 60, 71, 78, 80 | 12 | 776 |
| 243 | [list in CASES](check_graph.py) | 29 | 791 |
| 729 | [list in CASES](check_graph.py) | 66 | 1288 |

The last row has density $66/729$ among the indices and
$66/19683=22/6561$ among positive integers. The sets in successive
rows need not be nested. The argument applies to each union
separately and gives no conclusion about their intersection.

## Proof of the hitting theorem

Let $H$ be the odd part of $M$. In these rows $H$ is a power of 3
divisible by 27. Each list includes **all** residues satisfying
$4x+1\equiv0\pmod H$. The checker verifies the inclusion modulo $M$.
Use two intermediate sets of residues

$$
 E_1=\{x:2x+1\equiv0\pmod H\},\qquad
 E_2=\{x:x+1\equiv0\pmod H\}.
$$

From $E_1$ either parity leads to $D$, since $4T(x)+1$ is either
$2x+1$ or $3(2x+1)$. From $E_2$ an even step leads to $E_1$.
An odd step stays in $E_2$ and lowers $v_2(x+1)$ by exactly one,
as $T(x)+1=3(x+1)/2$. Thus positive inputs in $E_2$ reach $D$ in
$v_2(x+1)+2$ steps. For $m=27$ this is the route from 728 to 364
to 182 modulo 729, preceded by the possible odd run at 728.

It suffices to find positive integers $w_0,\ldots,w_{M-1}$ such that

$$
 w_{x\bmod M}\, x > w_{T(x)\bmod M}\, T(x)
 \qquad(x\ge2,\ x\notin D\cup E_1\cup E_2). \tag{1}
$$

Only $2\le x\le 2M+1$ need checking. Adding $2M$ leaves the parity
and both residues fixed, while $T(x)/x$ stays constant or decreases.
For each row start all weights at 4. Scan this range in order, skipping
the three sets. For the input and output residues $i,j$, raise $w_i$
if necessary to

$$
 1+\left\lfloor w_j T(x)/x\right\rfloor .
$$

The checker allows up to 200 scans and verifies **every** inequality
on the resulting list, so no general convergence assertion about this
iteration is needed. For example the six-class certificate checks
1,442 inequalities and uses weights from 4 to 516.

Let $q$ be the largest right-to-left ratio in this finite check,
so $q<1$. Up to the first hit on 1 or one of the three sets,
$w_{T^t(x)\bmod M}T^t(x)\le q^t w_{x\bmod M}x$. The left side is
at least 4. This gives the logarithmic time bound for that first hit
and bounds its value by $x\max_i w_i/4$. The remaining steps from
$E_1$ or $E_2$ take at most logarithmic time in the hit value.

## A sharp obstruction for this residue graph

The following statement specifies exactly what the minimum in the
checker means. Form a graph on residues modulo $M$. For each
$x=2,\ldots,2M+1$, draw the edge from $x\bmod M$ to $T(x)\bmod M$
with label $b=x\bmod2$. This includes both possible lifts of the
division by two when $M$ is even. Give the edge the multiplicative
weight $3^b/2$. Call a set of indices a **cover** if deleting its
$20+27k$ residues leaves no closed walk containing an even step and
having product at least one. Pure odd walks are exempt because a
positive integer cannot take only odd steps forever.

**Optimality for the graph.** For each displayed modulus the given
list is a cover of minimum cardinality. In particular, modulo 27 the
six classes form the unique smallest cover. This optimality concerns
the specified graph test. It gives no lower bound on the size of a
sufficient set proved by other arguments.

**Upper bound.** In the graph with $D$ removed, any closed walk
visiting $E_1$ or $E_2$ can only stay in $E_2$ on odd edges, by the
transitions proved above. Elsewhere (1) applies on each edge and
$3^b/2\le T(x)/x$. Multiplying cancels all the weights $w_i$ and
gives a product strictly below one.

**Lower bound.** For each row the checker supplies $\#A$ expanding
closed walks containing both parities. Their sets of visited $S$
indices modulo $m$ are pairwise disjoint. A cover must meet every
one of these sets. For the six-class result the entire obstruction
fits in the following table. Letters are read in time order.

| Walk | Sole $S$ index modulo 27 | Product |
|---|---:|---:|
| 111101 | 6 | $243/64$ |
| 1101 | 9 | $27/16$ |
| 111100 | 15 | $81/64$ |
| 011101 | 18 | $81/64$ |
| 11101 | 24 | $81/32$ |
| 101 | 26 | $9/8$ |

Here is how to recover and check a walk from its word at any of
the moduli, including the even ones. For length $t$ and odd count
$o$, the affine composition is $(3^o x+B)/2^t$. Compute $B$ from
zero by replacing it with $(1+2b)B+2^i b$ at letter $i$, starting
with $i=0$. Put $d=2^t-3^o$. Each witness has $d<0$ and
$\gcd(d,M)=1$. Its formal fixed point is $B/d$. Starting with
$c=B$, record the residue $c d^{-1}\bmod M$ at each step, verify
$c\equiv bd\pmod2$, and update

$$
 c\gets ((1+2b)c+bd)/2 .
$$

These are actual graph edges. To see this, take a positive integer
$x\equiv c d^{-1}\pmod{2M}$ using the inverse modulo $2M$.
Then $x$ has the prescribed parity and the updated residue of
$T(x)$ agrees with the updated numerator divided by $d$ modulo $M$.
The final numerator equals $B$. This check establishes a closed
walk in the graph. Its negative rational fixed point does not
supply a positive integer cycle.

Run `python3 -B check_graph.py` in this directory to verify all ranks
and all disjoint walk certificates using only the standard library.
Run `python3 -B make_weights.py` for a comparison with the Lean
certificate.
