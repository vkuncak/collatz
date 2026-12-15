import Collatz.BinaryWords
import Collatz.Excursion

/-!
# Chapter overview

Consider a piece of an exact trajectory, $x_i=T^i x$.
If $h$ of the $t$ inputs are odd, ignoring the added
ones predicts $x_t=(3^h/2^t)x$. How far from the true
value can this be?

Take $x>0$. Assume that all inputs before $x_t$ are **distinct** and
at least $2^{32}$. There is no limit on their size or
number. We will show that
$$
              1\le\frac{2^t x_t}{3^h x}<e .
$$
A second calculation with the same proof will give a
factor below $4/3$ from $2^{63}$ and below $10/9$
from $2^{96}$. None of these estimates uses an
interval verification. The distinctness condition
(`BandRecord.Simple`) is essential to our argument.
Repeated laps could count a small input many times.

This question arose from the [unsigned loop](Chapter01A.html).
Between successive wraps its steps are exact. A bound on
**any one such piece**, independent of the maximum, lets
us compare its entire accumulated error with the effect
of just one wrap. In this chapter the map is always
the exact shortcut (`T`). [Chapter 55](Chapter55.html)
will show how to remove the size threshold.

The score calculation below belongs to the core Lean
development. The proof using sums and logarithms is in
the Mathlib project. The result cards link to the
corresponding Lean declarations.
-/

/-!
# A familiar score with a shorter test

Give an odd step two points and an even step minus
three. The score after $j$ steps with $h_j$ odd inputs
is $5h_j-3j$. Say a word survives through $m$ if the
score stays **strictly positive** after every one of
the first $m$ steps (`Score.live`). The function
`Score.points` truncates at zero. We only read it on
surviving words.

We used this score to [mark difficult starts](results.html#r-quiet-blocks)
(`Excursion.Exceptional`). Now shorten the test by four
steps. For $2^u\le x<2^{u+1}$ with $u\ge32$, flag $x$
if its word survives through $m=u-4$ (`Score.flagged`).
Why four? Splitting $x$ at bit $m$ gives
$$
                   x=2^m j+r,\qquad 16\le j<32 .
$$
The low part $r$ determines survival by `Score.live_mod`.
The short list of high parts lets us sum reciprocal costs
without treating every number as if it were at the bottom
of the interval.
-/

namespace Collatz.Score

def live (n x : Nat) : Prop :=
  ∀ j < n+1, 0 < j → 3*j < 5*oddCount j x

instance (n x : Nat) : Decidable (live n x) := by
  unfold live
  infer_instance

def points (n x : Nat) := 5*oddCount n x - 3*n

theorem start (x : Nat) : live 0 x ∧ points 0 x = 0 := by
  simp [live, points, oddCount]

theorem earlier {n x : Nat} (h : live n x) {j : Nat} (u : j ≤ n) : live j x :=
  fun _ a => h _ (by omega)

theorem marked {x : Nat} (gt : 32 < x) : Excursion.Exceptional x ↔ live x.log2 x := by
  unfold Excursion.Exceptional live
  constructor
  · intro h j l p
    exact Nat.lt_of_not_ge fun d => h.2 ⟨j,l,p,d⟩
  exact fun a => ⟨gt,fun ⟨j,l,p,d⟩ => Nat.not_lt_of_ge d (a j l p)⟩

theorem live_iff (x n : Nat) :
    live (n+1) x ↔ live n x ∧ 3*(n+1) < 5*oddCount (n+1) x := by
  refine ⟨fun a => ⟨earlier a (by omega),a _ (by omega) (by omega)⟩,?_⟩
  intro a j p q
  by_cases e : j = n+1
  · exact e.symm ▸ a.2
  exact a.1 j (by omega) q

theorem prefix_count (x n m : Nat) {j : Nat} (le : j ≤ n) :
    oddCount j (x + 2^n*m) = oddCount j x := by
  have e : 2^n * m = 2^j * (2^(n-j)*m) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le]
  rw [e]
  exact (walk_lift j x _).2

theorem live_lift (x n m : Nat) : live n (x+2^n*m) ↔ live n x := by
  constructor
  · intro a j l p
    rw [← prefix_count x n m (show j ≤ n by omega)]
    exact a j l p
  intro a j l p
  rw [prefix_count x n m (show j ≤ n by omega)]
  exact a j l p

theorem live_mod (x n : Nat) : live n (x%2^n) ↔ live n x := by
  have z := live_lift (x%2^n) n (x/2^n)
  rw [Nat.mod_add_div] at z
  exact z.symm

def rank (x : Nat) := x.log2 - 4

def flagged (x : Nat) : Prop := live (rank x) x

instance (x : Nat) : Decidable (flagged x) :=
  inferInstanceAs (Decidable (live (rank x) x))

theorem band {x n : Nat} (h : 2^(n+4) ≤ x) :
    n ≤ rank x ∧ 2^(rank x+4) ≤ x ∧ x < 2^(rank x+5) := by
  have p := Nat.two_pow_pos (n+4)
  have d := (Nat.le_log2 (by omega : x ≠ 0)).mpr h
  have e : rank x + 4 = x.log2 := by unfold rank;omega
  refine ⟨by omega,?_,?_⟩
  · rw [e]
    exact (Nat.le_log2 (by omega : x ≠ 0)).mp (Nat.le_refl _)
  rw [show rank x+5 = x.log2+1 by omega]
  exact Nat.lt_log2_self

end Collatz.Score
