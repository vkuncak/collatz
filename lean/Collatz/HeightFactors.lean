import Collatz.HighSplit

/-!
# Raising the cutoff

The early and late lists have [the same limiting proportions](results.html#r-high-halves)
above each fixed multiple of the cutoff. How fast may that
multiple grow before we see a difference?

Start again with the five values at least 21. Double the cut
to 42. This removes **every** early value and keeps both
late ones. We can raise the cutoff before or after splitting
the list. A first appearance cannot change its date
(`FirstRows.raised_later`).
-/

namespace Collatz.FirstRows

theorem raised_early {N i L R y : Nat} (a : L ≤ R) :
    y ∈ highThrough N i R ↔ y ∈ highThrough N i L ∧ R ≤ y := by
  simp only [high_member]
  exact ⟨fun h => ⟨⟨h.1,Nat.le_trans a h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem raised_later {N t i L R y : Nat} (a : L ≤ R) :
    y ∈ highLater N t i R ↔ y ∈ highLater N t i L ∧ R ≤ y := by
  simp only [later_member,raised_early a]
  grind

theorem double_example :
    highThrough 16 2 (2*21) = [] ∧ highLater 16 4 2 (2*21) = [53,80] := by
  decide +kernel

/-!
## When the two lists part company

In the large example, $N=256^n$ and $X=432^n$. We count each
value at least $X$ once through step $8n$. Write $H$ for this
count. As before, a value is early if seen by $4n$. For a
factor $b\ge1$, count the early and late values at least
$bX$, then multiply **both** counts by $b/H$
(`CollatzAnalysis.Table.raised` for the early count).

**Theorem.** Allow $b$ to vary with $n$, with $\log b=o(n)$.
The two scaled counts together tend to one. They split as
follows (`CollatzAnalysis.Table.factor_split`).

* If $\log b/\sqrt n\to0$, the limits are **half and half**.
  Any fixed power of $n$ works.
* If $\log b/\sqrt n\to\infty$, the limits are **zero and one**.
  For instance, take $b=\exp(n^{2/3})$.

Why does $\sqrt n$ appear? Raising the cutoff moves its
logarithm by $\log b$. At step $4n$ we started at the center,
where a displacement of order $\sqrt n$ matters. By step
$8n$ we have room for much larger changes.

## An average can see the difference

Divide the mean of each list by $X$
(`CollatzAnalysis.Table.groupMean`). The early answer grows
like $\sqrt n$ up to constant factors. The late answer grows
linearly, with slope $8\gamma$, where
$\gamma=\tfrac34\log3-\log2$ (`CollatzAnalysis.Table.early_mean`,
`CollatzAnalysis.Table.late_mean`).

To see why the early mean must grow, draw horizontal lines
at $X,2X,4X,\ldots$. Charge each value the height of every
line it reaches. Even if it reaches many, the geometric sum
of its charges is at most twice the value
(`CollatzAnalysis.Table.dyadic_total`). For the first
$c\sqrt n$ lines, with $c>0$ small enough, the total charge
**per line** is at least $XH/4$. The falling count cancels
the rising price. The [prediction error bound](results.html#r-time-cut)
supplies the matching upper estimate.

## A shortcut for adding many probabilities

For a more precise calculation we would like to add the
probability of clearing a fixed height at many different
times. Return to the [binomial comparison](results.html#r-table-center).
Its running score $S_i$ starts at zero and adds $\log(3/2)$
with probability $3/4$, or $-\log 2$ with probability $1/4$,
independently at each step. This is an auxiliary calculation.
The deterministic table does not branch at random.

Write $u_+=\max(u,0)$. For **every** real $x$ and deadline
$k$, the following expression is between zero and two
(`CollatzAnalysis.Visits.ramp_tally`).
$$
 \mathbb E[(S_k-x)_+]-(-x)_+
 -\gamma\sum_{i=0}^{k-1}\Pr(S_i\ge x).
$$

The idea is to track the excess over the line. Well above it,
the expected increase is $\gamma$. Well below, it is zero.
Near a crossing we make an error. The bounded function
$(1-e^{x-S_i})_+$ pays for all those errors together. Its
exponential term has mean multiplier $(2+3\cdot 2/3)/4=1$.

At $k=4n$ and $x=4n\gamma$ only one binomial mass is needed
to compute the expected excess exactly. It is [the same
mass](results.html#r-center-factor) that explained the extra
square root at the boundary (`CollatzAnalysis.Visits.ramp_center`).

## The precise early mean

Now the size of the earlier group has a second use.
At its deadline $t=4n$, the [rule in Chapter 13](results.html#r-endpoint-price)
accepts every entry. Its entire cost is the sum of the high
entries. Divide by the earlier group's size. The unknown
tail constant $K$ appears in both calculations and cancels.

**Theorem.** Put $m_n=\binom{4n}{3n}(27/256)^n$. The early
mean $\mu_A$ satisfies
$$
 \frac{\mu_A}{432^n\,n m_n}\longrightarrow\frac32\log 3.
$$
This form (`CollatzAnalysis.Table.early_exact`) uses no
factorial approximation. With Stirling's formula it becomes
$$
 \frac{\mu_A}{432^n\sqrt{n+1}}\longrightarrow
 2\sqrt{2v/\pi},\qquad v=3(\log3)^2/16 .
$$

The [general result](results.html#r-center-height) uses the
cut $X=N e^{\gamma t}$ for **any** growing deadline $t$ with
$2^t=o(N\sqrt{t+1})$. Divide the mean of all distinct
entries at least $X$ through $t$ by $X\sqrt{t+1}$. The
limit is $\sqrt{2v/\pi}$ (`CollatzAnalysis.Table.Fits.center_height`).
The factor two in our example comes from $\sqrt{4n+1}/\sqrt{n+1}$.
-/

end Collatz.FirstRows
