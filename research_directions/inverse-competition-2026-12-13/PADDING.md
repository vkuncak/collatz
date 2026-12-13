# Every binary factor survives inverse competition

Choose **any** binary word of length $m\ge1$. It occurs inside an
actual trajectory from $x=9n-1$ of at most $7m+5$ shortcut steps from a least source
of a positive record. Throughout the segment

* every subsequent value is strictly above the start, and
* **no smaller positive integer**, from any residue class and with
  any time budget, can reach any displayed state at the same
  odd-minus-even balance.

The word can be embedded on a single infinite binary progression
of section indices, and also on terminating paths. This is a limit on
the proposed method. An indefinitely least source would have to obey
a rule stronger than forbidding any fixed list of interior patterns.

The proof gives an exact finite classification after an initial run
of ones. A coincidence of two formal affine evaluations at $-1$
is the only possible cause of a loss in this range. Formal evaluation
uses the indicated branches even when their parities would be wrong
at $-1$. The positive trajectories in the theorem always have the
correct parities.

## The finite test

Use shifted values $X=x+1$ on the physical shortcut trajectory.
An odd input, denoted 1, takes $X$ to $3X/2$. An even input, denoted
0, takes $X$ to $(X+1)/2$. For a word $W$ of length $\ell$ with
$h$ ones and $d$ zeros define

$$
 D_W=\sum_{p:\,W_p=0}2^p3^{\#\text{ones after }p},\qquad
 X\longmapsto(3^h X+D_W)/2^\ell ,
$$

with positions starting at zero. This $D$ is a shifted **numerator**,
different from the inverse offset of [the unshifted comparison](COMPETITION.md).
In particular $D_W/2^\ell$ is the formal shifted endpoint from
$X=0$. Since the $i$-th zero has $i-1$ previous zeros,

$$
 0\le D_W/3^h
   =\sum_{i=1}^d 2^{i-1}(2/3)^{\#\text{ones before zero }i}
   \le 2^d-1. \tag{1}
$$

**Classification theorem.** Suppose an actual path starts with
$1^A W$, where $W$ starts with 0, $d\ge1$, $A\ge3d$.
Let $k=A+h-d$.

1. There is a smaller positive start reaching this endpoint at
   balance $k$ iff some word $V$ of the same length as $W$ has
   $D_V=D_W$ and strictly fewer zeros.
2. For a first record at the endpoint, require every nonempty suffix
   of $W$ and of the proposed $V$ to have strictly positive balance.
   Under this convention the equivalence holds for reaching $k$
   **first** there. If $x=9n-1$, the constructed smaller start is
   again $9n'-1$, so this is an exact test for $n\in K_k$.
3. The same test in part 1 controls all meetings on this segment.
   A meeting at an earlier state with matching balance would continue
   to one at the last state.

To see why suffixes occur, the total balance exceeds each earlier
balance exactly when every nonempty suffix has positive balance.
Adding leading ones preserves this condition.

## An integer lemma for inverse steps

Consider a nonzero signed integer $v$ with $|v|\le2^s$. Apply $i$
operations $v\mapsto2v/3$ and $j$ operations $v\mapsto2v-1$ in
any order, requiring all intermediate values to be integers. Then

$$
 i>0\quad\Longrightarrow\quad i<2(s+j). \tag{2}
$$

Here is a proof using a squared size. For $v>0$ put $Q(v)=4v^2$.
For $v<0$ put $Q(v)=8$ if $v\equiv1\bmod3$, $Q(-6)=50$ and
$Q(v)=(|v|+1)^2$ otherwise. Then $Q(v)\le4v^2$ and

$$
 Q(2v-1)\le4Q(v),\qquad 2Q(2v/3)\le Q(v)\quad(3\mid v).
$$

For the first inequality negative inputs in the exceptional residue
stay there, and $2v-1$ cannot be $-6$. For the second, on negative
multiples of three check $-3,-6,-9$ directly. For $a=|v|\ge12$,
$(2a/3+1)/(a+1)\le9/13<1/\sqrt2$. Positive cases follow by
squaring. After one division operation the absolute value is at
least two and stays so. Thus $2^i8\le4^j4^{s+1}$, proving (2).
The cycle $-9\to-6\to-4\to-9$ shows that the coefficient two
cannot decrease uniformly. [Shadow.lean](../../lean/Collatz/Shadow.lean)
formalizes this lemma and the cycle in `Collatz.Record.Shadow.sharp`
and `cycle`. The remaining classification argument is a written proof.

## Proof of the classification

We have $2^A\mid X$, so $X\ge2^A$. Each initial odd step increases
the shifted value and every point in the tail has shifted value at
least $X(3/2)^A2^{-d}>X$. The final shifted value $Y$ exceeds 9.

**Construct a rival.** If $V$ has $d-r$ zeros with $r>0$, use
the word $1^{A-2r}V$ from $X'=(3/4)^r X$. It is integral,
strictly smaller and greater than 1. The output is exactly $Y$
by the affine formula. Integrality of both endpoints forces all
parities, since the first wrong step would introduce a denominator
two which every later step increases. A factor of 9 in $X$
is preserved. The new balance is again $k$.

**Exclude longer rivals.** Let a competing path have $d'$ zeros,
hence $k+d'$ ones, and shifted start $X'\le X$. An even input on
such a path is at least 10, since 2, 4, 6 and 8 never reach the
endpoint. Comparing shifted multipliers gives

$$
 (3/2)^k(3/4)^d X\le Y\le(3/2)^k(9/11)^{d'} X'.
$$

Consequently $d'<2d$. If $d'>d$, (1) applied to the entire rival
gives
$$
 X'>(4/3)^{d'-d}X-2^{d'}>X,
$$
since $2^{2d-1}<2^{3d}/3$. This is impossible.

**Force an exact coincidence.** Put $r=d-d'\ge0$. The rival has
$\ell+A-2r\ge\ell$ letters. Let $V$ be its last $\ell$ letters,
with $q$ ones and $s$ zeros, and let $i,j$ count the ones and
zeros before $V$. Thus $s+j=d-r$ and $i=A-2r-j$.

Reverse the rival, starting also a second calculation at the formal
value $D_W/2^\ell$ instead of $Y$. After reversing $V$ this second
value is
$$
 v=(D_W-D_V)/3^q .
$$

It is an integer, and stays integral through all remaining steps.
Indeed the difference from the actual reverse value just after
undoing $V$ is $3^{A+h-q}(X/2^A)$. There are only
$i=A+h-r-q$ inverse odd operations left, so all needed factors of
three are available. The inverse maps on the formal value are exactly
those of (2). Also $|v|\le 2^s$ by (1), since
$D_W/3^q\le(2^d-1)3^{s-d}\le2^s$ and $D_V/3^q<2^s$.

Now $i\ge2(s+j)$ and $i\ge d>0$. By (2) we must have $v=0$,
so $D_V=D_W$. If $s=d$, then $j=r=0$, the rival prefix consists
entirely of ones, and $X'=X$. A strictly smaller rival therefore
gives $s<d$, as claimed.

## Insert a prescribed factor

Let $U$ be the desired $m$ bits and take

$$
 A=3(m+1),\qquad W=0\,1^{2m}U\,1^{m+1}.
$$

The total length is $7m+5$. Every nonempty suffix has positive
balance. The first zero in (1) contributes one and the later
zeros contribute at most $2(2/3)^{2m}(2^m-1)<2$. Thus
$D_W<3^{h+1}$. Any $V$ with fewer zeros has at least $h+1$
ones. Since $D_W$ is odd, $V$ must start with a zero to match
it, and its first term already contributes at least $3^{h+1}$.
There is no such rival. This proves the assertion for every
binary factor, with strictly increasing *records* unnecessary.

Each word of length $N$ fixes a single binary class of inputs,
by successively choosing the next bit. On $9n-1$ it therefore
fixes a single class of indices modulo $2^N$. We can take a
positive $n\le2^N$, or choose arbitrarily large lifts. On this
class [the terminating lift](../../lean/Collatz/Ternary.lean)
also permits any sufficiently late first arrival at 1 from a
suitable lift, by preserving the $N$ bits and the section residue.

## A useful contrast and prior work

With $W=00111$ and $V=01111$ the numerators **are** equal.
The first formal even step sends $X=0$ to $1/2$, where the two
branches agree. Replacing these bits saves one zero and reduces
the shifted source $X$ by a factor $3/4$. This explains the example 52 versus
39 even though its initial run is shorter than the sufficient
bound of the theorem.

Compare the negative rational branches of
[Lee, §§6–7](https://doi.org/10.5281/zenodo.24912676),
the finite inverse dictionaries of [rStation 108](https://rstation.ai/problems/collatz/papers/108/v1)
and guarded valuations in [rStation 148](https://rstation.ai/problems/collatz/papers/148/v1)
and [334](https://rstation.ai/problems/collatz/papers/334/v1).
Our comparison permits arbitrary odd depth with equal balance.
The distinctive conclusions are an exact equal-numerator test
after $3d$ initial ones and an explicit linear construction for
a whole prescribed factor. See [the literature notes](LITERATURE.md)
for the relation to qualitative factor existence. We make no
publication priority claim.

**Assessment.** The test has memory of the start. It does not
impose a forbidden interior word. For a fixed positive source the
initial one-run is finite. The open issue is whether the source
can stay least far beyond the linear range in this theorem.

Run `python3 -B check_padding.py` for 196 comparisons against
positive inverse trees, including 74 losses, and realizations of
all 1,022 nonempty words of length at most nine. These finite
tests are independent of the integer lemma.
