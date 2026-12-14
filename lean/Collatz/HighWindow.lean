import Collatz.ThreeHigh

/-!
# Lowering the threshold

How many steps can we save by lowering the target from the
maximum? Choose a positive integer $d$. We look at entries
$y\ge 3^{t-d}$ for $2^t$ starts and $t$ steps, with $d\le t$.
For example $d=2$ asks for all entries within roughly a
factor of nine of the maximum.

Count the steps remaining after an occurrence of $y$ as
$j$. Count the even inputs before it as $f$ (the zero bits
in the path word, `ResidueProduct.ones` counts the ones).
Precisely $t-j-f$ steps were rises. By the progression
bound (`ResidueProduct.Line.bound`),
$$
  3^{t-d}\le y<2^j 3^{t-j-f}.
$$
Thus $3^{j+f}<2^j3^d$. Cube both sides and use $8^j\le9^j$
to see that **every occurrence** satisfies
$$
  j+3f<3d .
$$
In particular it has fewer than $d$ falls and is in the
last $3d$ columns. Each fall uses up three of those columns.

The same argument works for $b2^t$ starts if we raise the
target to $b3^{t-d}$. The proof uses $h=t-d$ to avoid
subtraction at zero.
-/

namespace Collatz.ResidueProduct

theorem Line.window {b x y j h d : Nat} {w : Word} (e : Line w x y)
    (r : w.length+j=h+d) (p : x<b*2^(h+d)) (q : b*3^h≤y) :
    let f := w.length-ones w
    3^(j+f)<2^j*3^d ∧ j+3*f<3*d := by
  let f := w.length-ones w
  have s : j+f+ones w=h+d := by
    have a : ones w≤w.length := List.count_le_length
    unfold f
    omega
  have u := e.bound (b:=b*2^j) (by rwa [Nat.mul_left_comm,← Nat.pow_add,r])
  rw [Nat.mul_left_comm,Nat.mul_comm (3^ones w)] at u
  have v := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt q u)
  have t : 3^(j+f)<2^j*3^d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^ones w)
    rw [← Nat.pow_add,s,Nat.pow_add,Nat.mul_right_comm (2^j)]
    exact Nat.mul_lt_mul_of_pos_right v (Nat.pow_pos (by decide))
  refine ⟨t,?_⟩
  have l : 3^(3*(j+f))<3^(2*j+3*d) := by
    have a := Nat.pow_lt_pow_left t (by decide : 3≠0)
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (j+f),
      Nat.mul_comm j 3,Nat.mul_comm d 3,Nat.pow_mul 2] at a
    rw [Nat.pow_add,Nat.pow_mul 3 2]
    exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  have a : 3*(j+f)<2*j+3*d := by
    apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) ge) l
  change j+3*f<3*d
  omega

/-!
## How many different values get that high?

From now on write $m=t-1$. This is the last column with
**two** complete copies of every word among $2^t$ starts.
There are $\binom mh$ words of length $m$ with $h$ rises.
Each gives an entry between $3^h$ inclusive and $2\cdot3^h$
exclusive. Some entries could coincide.

To keep them apart, start with zero points and read a word
from left to right. Earn one point per rise and spend two per
fall. Never go into debt (`ResidueProduct.Credit`). For
instance $110$ is fine, $101$ goes into debt. The exact
number of permitted words for $3h\ge2m$ is
$$
  \frac{3h+1-2m}{h+1}\binom mh .
$$
This is a [classical ballot count](related-work.html#lit-growth)
(`CollatzAnalysis.Near.ballot`). At $m=8,h=7$ this gives
**six**. The five [earlier examples](results.html#r-band-count)
keep the score strictly positive after the first step. Allow
the third step to be a fall and we get one more.

The point of using this score is that **every permitted
word gives a different entry** (`ResidueProduct.endpoint_unique`).
For $h\ge3m/4$ we keep at least a third of all $\binom mh$
words, even if we discard everything in other columns.

## A matching upper bound

Write $H$ for the number of **distinct** entries at least $3^h$
in all the columns together. Fix any $p$ strictly between $3/4$
and $1$. For every integer $h$ with $pm\le h\le m$,
$$
  \frac13\binom mh \le H \le C_p\binom mh .
$$
The constant $C_p$ is independent of $m,h$
(`CollatzAnalysis.Near.uniform_count`). In particular, the
cutoff $3^{t-2}$ gives order $t$ entries and $3^{t-3}$
gives order $t^2$. Moving just a few steps down the powers
of three leads from [three values](results.html#r-top-three)
to whole families.

<details class="proof" markdown="1">
<summary>Why earlier columns cannot change the order</summary>

A word with $s$ rises in column $m-l$ gives $2^{l+1}$
entries. To reach $3^h$ we need $2^{l+1}3^s>3^h$.
If the final column reaches the target, its predecessor
also passes this test at $l=0$.

Compare the earlier word with all its completions to length
$m$. Weight each rise by $z$ so that the largest term of
$(1+z)^m$ is $\binom mh z^h$. For $h<m$ take $z=h/(m-h)$.
Each added rise count gives at most that largest term, so
$$
 \binom{m-l}s z^s (1+z)^l
 \le (l+1)\binom mh z^h .
$$
The gain of $2^{l+1}$ copies has to compete with the
completion factor $(1+z)^l$. Above three quarters, $z$
can be taken uniformly greater than three. [The estimate](results.html#r-last-columns)
leaves a summable bound proportional to $(l+1)r^l$ for
some $0<r<1$. See `CollatzAnalysis.Near.one_column`.

</details>

## Most first appearances are very late

For any error fraction $\varepsilon>0$, choose a number of
final columns depending **only** on $p,\varepsilon$. All but
at most $\varepsilon H$ of the high values first appear in
these columns (`CollatzAnalysis.Near.uniform_time`). For
example, use $h=\lceil4m/5\rceil$. Even though the number
of high values grows rapidly, a fixed number of columns
suffices to capture 99% of their first appearances.

Compare [Chapter 13](results.html#r-table-center). It deals
with the transition around **three quarters itself**. The
constant in the upper bound here deteriorates as $p$ goes
down to $3/4$. At that boundary one cannot just substitute
$p=3/4$ in the argument.

**Open question** For a fixed proportion strictly between
three quarters and one, does the count divided by
$\binom mh$ converge as $m$ grows with $h=\lceil pm\rceil$?
-/

end Collatz.ResidueProduct
