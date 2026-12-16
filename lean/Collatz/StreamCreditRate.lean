import Collatz.StreamDigitsBudget

/-!
# What does all the extra time buy?

Here is a quantitative result [proved with
Mathlib](results.html#r-credit-floor). For example,
bias each chronological parity independently to be a
rise with probability $2/3$. At **every date** $d$ and
**every allowance** $R$, at least a fixed positive
fraction of the mass surviving without the allowance
still survives. We use a uniform choice of the extra
ternary digits. The statement holds on every full period
for the multiplier test. It also concerns actual smaller
visitors on complete periods above the first one.

Why? Replace each ordinary winner with the path found
above. For fixed extra steps $i$ and extra rises $j$,
the ratio of the original mass to its replacement's is
$$
                 \frac{(1+z)^i}{(3z)^j}.
$$
At odds $z=2$ we have $3^8<6^5$ and $5i\le8j$, so
this ratio decays geometrically with $j$. The number
of possible $i$ grows at most linearly with $j$.
Summing over winners gives a convolution bound.
The [averaging lemma](Chapter19.html) for decreasing
sequences then gives the positive fraction.
The same proof works for odds near those at the
critical rise probability $\log_3 2$.

More precisely, at $z=2$ the proved fraction is at
least $3/200$. There is also a useful **unweighted**
conclusion [proved in the companion
development](results.html#r-credit-number). Put
$\eta=H_2(\log_3 2)=0.9499555\ldots$ with $H_2$ binary
entropy. Among the $2^d3^R$ starts in a full period, the
number surviving is
$
                       3^R\,2^{(\eta+o(1))d}
$
as $d$ tends to infinity, uniformly in $R$. The upper
bound comes from the usual count of words with at least
$d\log_3 2$ rises. For the lower bound, bias the word just
above this threshold. The preceding argument leaves
positive mass, and no small collection of words near
the new mean can carry that mass. [Weaver 178](related-work.html#ref-weaver2026meeting)
already gives the sharper order for fair-bit natural
density via unrestricted visitors. The finite table
argument here also supplies the biased result.

This result counts **mass on a full period**. It does
not give a lower bound on the running time of a program
that represents many winners by one rule.

## Exercise 89.1

**Statement.** Why is it important to average over all
ternary digits? What would go wrong with counting an
arbitrary specified lift of each binary word?

<details class="proof" markdown="1">
<summary>Solution</summary>

The inverse image of a winning replacement is unique
for given $i,j$, but the ratio of parity weights alone
is $(1+z)^i/z^j$. It can grow with $j$. Averaging over
a complete period produces the additional factor
$3^{-j}$ because the replacement uses a smaller
ternary range.

</details>
-/

namespace Collatz.Credit

theorem two_thirds {i j : Nat} (a : 2^i≤3^j) :
    (3^i)^5*32^j≤(6^j)^5*27^j := by
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm i,Nat.mul_comm j]
  have h := Nat.pow_le_pow_right (by decide : 0<3) (five_eight a)
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow,show 3^8*32=6^5*27 by decide]
  exact Nat.le_refl _

end Collatz.Credit
