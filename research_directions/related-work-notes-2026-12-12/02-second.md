# 2a. The second-largest minimum over rotations

How much does the maximum fall if we exclude the Christoffel rotation
class? In the range relevant to nontrivial positive cycles, the exact
loss comes from moving a carefully chosen `1` a single place to the
left. Even when the Christoffel word repeats, **only one copy** needs
to change.

Use the [notation of the maximum calculation](02-christoffel.md).
Assume $\kappa=\log_2 3<\alpha=N/r<2$ and write

$$
g=\gcd(N,r),\qquad t=r/g,\qquad q=2^\alpha/3>1,\qquad
p_h=\lfloor h\alpha\rfloor .
$$

The ones of $w$ occur at $p_0,\ldots,p_{r-1}$. Each of its $g$ copies
of the primitive word contains $t$ ones. Moving the one at $p_h$ left
one place, when possible, decreases the unrotated offset by

$$
\Delta_h=2^{p_h-1}3^{r-1-h}.
$$

Choose $j_0$ minimizing $\Delta_h$ over $1\le h<t$ with
$p_h-p_{h-1}=2$, and put $j=r-t+j_0$. The reduced denominator $t$
is at least three since the interval contains no half-integer.
Index 2 is eligible since $p_1=1$ and $p_2=3$. The powers of 3
distinguish the eligible losses, so $j_0$ is unique. In particular,

$$
\frac{2^{p_{j_0}}}{3^{j_0}}\le \frac89,\qquad
\Delta_j=q^{r-t}\Delta_{j_0}.
$$

**Theorem.** Among words of length $N$ and weight $r$ outside the
rotation class of $w$, the largest $C_{\min}$ is

$$
U(N,r)-\Delta_j.
$$

The unique maximizing class consists of the rotations of the word
$v$ obtained by replacing $p_j$ with $p_j-1$ in $w$.

For example, at $(N,r)=(10,6)$ the two copies of `11010` give
$U=1357$. Moving the last one from position 8 to 7 gives `1101011100`
and lowers the minimum by $128$ to $1229$.

## Why every other class loses at least this much

By the prefix argument for the maximum, rotate the competing word so
its ones are at $s_h\le p_h$. Write $z_h=p_h-s_h$. Then $z_0=0$ and
some $z_h>0$. Extend both position lists by adding $N$ every $r$
indices, making $z$ periodic.

An index $i$ divisible by $t$ with $z_i=0$ provides another useful cut.
After rotating to $s_i$ the new positions are

$$
s_{i+h}-s_i=p_h-z_{i+h},
$$

since $i\alpha$ is integral. In particular no position is later than
its counterpart in $w$.

If some $z_{\ell t}>0$, choose a multiple $i$ of $t$ with $z_i=0$
and $z_{i-t}>0$ by reading the block starts cyclically. After this cut
the deficit at $r-t$ alone costs at least $\Delta_{r-t}$, which exceeds
$\Delta_j$ since $\Delta_j/\Delta_{r-t}=2^{p_{j_0}}/3^{j_0}\le8/9$.

Otherwise all block starts are exact. Cut immediately after a block
containing a positive deficit so that this block comes last. At its
first deficit $h$ the preceding one is still at $p_{h-1}$. Thus
$p_h-p_{h-1}=2$, since a gap of one would leave no room. The loss
at $h$ alone is at least $\Delta_h\ge\Delta_j$ by the choice of
$j_0$ and the common factor $q^{r-t}$ in the last block. Equality
requires $h=j$, a move by exactly one place, and no other change.
This proves the upper bound and leaves only the class of $v$ for
attainment.

## Why rotating the proposed word never lowers its offset

We have $C(v)=U(N,r)-\Delta_j$. A rotation beginning with zero
cannot minimize the offset since moving that zero to the end halves
it. Compare cuts at the $i$-th one of $v$ and $w$, counting from zero.
In the rotated $w$ the one indexed by $h$ occurs at or after $p_h$,
by $\lfloor(i+h)\alpha\rfloor-\lfloor i\alpha\rfloor\ge p_h$.

The cut $i=0$ gives $v$ itself. At $i=j$ the cut moves one place
earlier, so all the other ones move one place later relative to the
cut. The offset is then at least $U(N,r)$.

For $i\ne0,j$ the cut stays at $p_i$. Only the one with index
$h=(j-i)\bmod r$ moves left. Its loss is

$$
L=2^{p_j-p_i+N[\,i>j\,]-1}3^{r-1-h},
$$

where brackets denote an indicator. If $t$ divides $i$, then $i<j$
and the rotated $w$ equals $w$. Here $L=q^{-i}\Delta_j<\Delta_j$.

It remains to consider $t\nmid i$. At index $k=r-i$ the rotated $w$
has a one at $N-p_i=p_k+1$ since $i\alpha$ is nonintegral. This
single term contributes a gain over $U(N,r)$ of

$$
G=2^{N-p_i-1}3^{r-1-k}.
$$

* If $i<j$, then $L/G=2^{p_j-N}3^{r-j}\le q^{j-r}<1$.
* If $i>j$, then $k<t$. At index $k+r-t<r$ the same displacement
  of one place occurs because $(r-t)\alpha$ is integral. Its gain is
  $q^{r-t}G$. Thus

$$
\frac{L}{q^{r-t}G}
=\frac{2^{p_j}}{3^j q^{r-t}}
=\frac{2^{p_{j_0}}}{3^{j_0}}\le\frac89.
$$

In both cases the rotated offset after the move exceeds $U(N,r)$.
This proves attainment and completes the uniqueness argument.

## Implication for cycle searches

The relative loss tends to zero as $\alpha\to\kappa$ from above.
Indeed $2^{p_h}3^{-h}$ lies between $q^h/2$ and $q^h$, giving

$$
\frac{\Delta_j}{U(N,r)}
\le \frac{q^{r-1}}{\sum_{h=0}^{r-1}q^h}
=\frac{1}{\sum_{h=0}^{r-1}q^{-h}}.
$$

Here $r\to\infty$ by irrationality of $\kappa$, and $q\to1$.
Every fixed number of terms of the last sum tends to that number.

The second class has Hamming distance two from $w$. The
[integer cycle analysis](02-cycle-words.md) excludes this distance
at large least periods. When $g>1$ there is also a direct obstruction.
Concatenating identical copies shows that

$$
\frac{2^N-3^r}{2^{N/g}-3^t}
$$

is an integer greater than one dividing both $U(N,r)$ and $D$.
It is coprime to $6$, hence cannot divide $\Delta_j$. Thus the
second class fails the integer divisibility test in this case.
