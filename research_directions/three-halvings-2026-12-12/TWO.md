# Removing every positive multiple of four from the index map

Write $S=20+27\mathbb N_0$, $x=27k+20$ and $F(k)=\lfloor L(x)/27\rfloor$,
where $L(x)$ is the first **positive** shortcut visit to $S$ or 1.
For $x\in S$, divisibility by four is equivalent to $4\mid k$.

**Theorem.** If $4\mid x$, then $L(x)<x$ or there exists $y\in S$
with $4\nmid y$, $y\le24x+53$ and $L(y)=L(x)$. Consequently if
$k>0$ and $4\mid k$, then

$$
 F(k)<k\quad\text{or}\quad
 \exists j\le24k+19,\quad 4\nmid j,\quad F(j)=F(k).
$$

Indeed $24x+53=27(24k+19)+20$. The
[Lean proof](../../lean/Collatz/DeleteFour.lean) is independent of
the [sharpness calculation](TWO_SHARP.md). For every $k=2872+27648m$,
$m\ge0$, the image increases and the least allowed $j$ equals $24k+19$.

## Why exactly two halvings can be handled

Suppose $x=4u$ with $u$ odd. The two halvings pass through 10 to 5
modulo 27, so $u\equiv5\bmod27$. In the following tables the first
word is a forward parity prefix starting at the named input. The
second word is read **backwards from the endpoint**, applying the
letters from left to right. Here $E(n)=2n$ and $O(n)=(2n-1)/3$.
When an inverse word is given, the result is a new source $y$.
Both paths have avoided every earlier stop. This proves equality
of the first landings even if the common point precedes the landing.

| From $u$ | Inverse word | Result |
|---|---|---|
| 11 | `EEEEEEO` | $y=96u+53$ |
| 101 | | $L(x)=(9u+7)/8<x$ |
| 1001 | `EEEEOE` | $y=12u+14$ |
| 1000 | | Continue at $v=(3u+1)/16$ |

For instance, 11 reaches $(9u+5)/4$. Six inverse doublings and one
odd inversion give $96u+53$. The inverse residues are
$25,23,19,11,22,17,20$. The two forward residues are 8 and 26.
On 1000 the residues are $8,4,2,1$, and $16v=3u+1\equiv16\bmod81$
gives $v\equiv1\bmod81$. Also $v\le u$.

At $v=1$ we have descent. Otherwise use the next table.

| From $v$ | Inverse word | Result |
|---|---|---|
| 000 | `O` | $y=(v-4)/12$ |
| 001 | `EEEEEEOE` | $y=32v+42$ |
| 0100 | `OE` | $y=(v-2)/4$ |
| 0101 | | $L(x)=(9v+14)/16<x$ |
| 011 | `EEEEEEO` | $y=48v+53$ |
| 11 | `EEEEOE` | $y=48v+26$ |
| 10 | | Repeat at $v'=(3v+1)/4$ |

Each table exhausts the parity choices. The one repeat preserves
$1\bmod81$ and strictly decreases $v$ while $v>1$. Equivalently
$v'-1=3(v-1)/4$. Thus any number of repeats is covered, with no
fixed deadline. For each nonrepeating word of length $d$, substitute
the unique binary class modulo $2^d$ together with the stated
ternary class. Every branch then consists of affine expressions
in the lift parameter. The Lean lemmas starting with `u` and `v`
verify all parities, positivity, section residues, absence of
earlier stops, and the size bound on the full progressions.
All displayed sources are odd or twice an odd number.

## Why the same bound covers more halvings

Use strong induction on the original $x$.

* For $16\mid x$ apply [S36](../adjacent-runs-2026-12-12/README.md).
  Apart from a descent this gives a strictly earlier source of the
  same first landing.
* For $x\equiv8\bmod16$ use the stronger form of the
  [three-halving argument](RANK.md). It gives $y\le4x+21$ with
  the same landing and **either** $4\nmid y$ **or** $y<x$. The
  right-neighbor source is odd. The left-neighbor source $3u-1$
  is smaller, now with $x=8u$. On the nine inverse rows only
  row 6 produces a multiple of four. There $n=566+729m$ and
  $y=668+864m<8u$ by $32n=3u+1$. The same condition survives
  the recursive step to a smaller input. This is
  [`DeleteEight.replace_strong`](../../lean/Collatz/DeleteEight.lean).

Whenever the earlier source is divisible by four, apply the
induction hypothesis to it. A descent there descends below $x$.
An alternative representative has size at most $24x+53$. This
proves the result without multiplying the replacement costs.

## Two executable maps

[Retained.lean](../../lean/Collatz/Retained.lean) implements the same
operation for two choices of which indices to remove.

| Namespace | Omitted $k$ | Search ends at |
|---|---|---|
| `Collatz.DeleteEight` | $k\equiv4\bmod8$ | $4k+3$ |
| `Collatz.DeleteFour` | positive $k\equiv0\bmod4$ | $24k+19$ |

Start at $k$. While the current index is omitted and its $F$ image
is strictly smaller, follow $F$. If the resulting index is retained,
return it. Otherwise take the least retained index with the same
$F$ image. The theorem bounds the search. This defines $N(k)$,
called `normalize`. Define $R(k)=N(F(k))$, called `retainedStep`.

For example, with the second rule,

$$
 F:\quad29\to16\to4\to0,\qquad R:\quad29\to0.
$$

The other possibility is $N(2872)=68947$ with $F(2872)=F(68947)=6135$.
A replacement need not lie on the original orbit. Its **successor**
does. Here is the precise correspondence.

1. Every normalized index is retained, $N(N(k))=N(k)$, and
   $N(0)=R(0)=0$.
2. Either $N(k)=N(F(k))$ or $R(N(k))=N(F(k))$. An original
   step projects to zero or one compressed steps. Reaching zero
   in $t$ steps from $k$ under $F$ gives a visit in at most $t$
   steps from $k$ under $R$.
3. Conversely $F(N(k))=F^i(k)$ for some $1\le i\le k+1$.
   Iterating gives $F(R^t(k))=F^j(k)$ for some $j>t$. Thus
   compression cannot create convergence.
4. A positive period projects to a period no longer than the
   original one. A whole period cannot consist of decreasing
   steps. In reverse, the $F$ successor of a periodic point of
   $R$ is periodic for $F$. Because reaching zero is equivalent,
   existence of a positive cycle is equivalent as well.

These are Lean proofs. Collatz is equivalent to convergence under
the second map on just the three nonzero classes modulo four, with
zero absorbing. This gives no upper bound on periods. Fewer steps
to zero can still require more computation, since the bounded search
in `normalize` can inspect linearly many indices.
