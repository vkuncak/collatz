import Collatz.RowWinner

/-!
# An escape test with one moving start

Fix an ordinary positive integer $x$. At each depth $n$,
form $u=x+2^n$. Say the test fails at $n$
(`Multiplier.ShiftLoss`) if
$$
        \exists v<u,\ \exists s\le n,\quad T^s(v)=T^n(u).
$$
Only the shortcut map and comparisons of integers appear.
The rival may arrive earlier.

**Prior work.** This is the criterion in
[207, Corollary after Theorem 1](https://rstation.ai/problems/collatz/papers/207/v1).
The proof here passes through the word test. Below we
also check the precise positive-integer convention
(`Multiplier.bounded_visitors`).

**Theorem.** All shortcut trajectories are bounded if and
only if for each positive $x$ the test fails at least once.
An escaping component is precisely one containing a fixed
positive $x$ for which the test never fails. Being in the
same component (`FirstRows.Meet`) means that two trajectories
meet, possibly at different times.

[Chapter 23](Chapter23.html) kept the last copy in
every table consisting of complete periods, with an
extra parameter for the number of periods. Now the
table ends **at the tested start**. A larger row
that arrives earlier lies outside the question.
This removes the extra parameter.

[The same-deadline result](results.html#r-one-binary)
says failure at $n$ is exactly losing the word test
at $n$. It uses a number-theoretic estimate.
For the all-depth criterion we can avoid it.

* If the shifted row fails, the word loses by
  `Multiplier.winner_lift`.
* If the word loses at $k$, take any $n\ge3k$.
  At time $k$ the shifted row has reached at least
  $2^{n-k}\ge3^k$. If that row were the least
  start for its endpoint at $n$, it would also be
  the least at $k$. The [one-shift theorem](results.html#r-one-shift)
  would force it to win the word test there. Its
  first $k$ bits agree with those of $x$, a contradiction.

Apply [the word criterion](results.html#r-prefix-bounded).
This proves an equivalence. It leaves both the required
failure for each positive integer and the exclusion of
nontrivial cycles open.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {x k n : Nat}

def ShiftLoss (x n : Nat) :=
  ∃ v, v<x+2^n ∧ ∃ s, s≤n ∧ walk s v=walk n (x+2^n)

theorem shift_loss_iff (x n : Nat) :
    ShiftLoss x n ↔ ¬LeastBy n (walk n (x+2^n)) (x+2^n) := by
  constructor
  · rintro ⟨v,b,s,l,e⟩ h
    exact Nat.not_lt_of_ge (h.2 v s l e) b
  intro f
  apply Classical.byContradiction
  intro g
  exact f ⟨⟨n,Nat.le_refl _,rfl⟩,
    fun v s l e => Nat.le_of_not_gt fun b => g ⟨v,b,s,l,e⟩⟩

theorem ShiftLoss.loss (f : ShiftLoss x n) : Loss x n :=
  Classical.byContradiction fun p => (shift_loss_iff ..).mp f (winner_lift p).least

theorem middle_profile (l : 3*k≤n)
    (h : LeastBy n (walk n (x+2^n)) (x+2^n)) : ¬Loss x k := by
  have u : k≤n := by omega
  have q := least_prefix h u
  have r : x+2^n=x+2^k*2^(n-k) := by rw [← Nat.pow_add,Nat.add_sub_of_le u]
  rw [r] at q
  refine mt (loss_shift x k (2^(n-k))).mpr (least_wins_high ?_ q)
  rw [(walk_lift k x _).1]
  calc
    _ ≤ (2^2)^k := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*k) := (Nat.pow_mul ..).symm
    _ ≤ 2^(n-k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 3^oddCount k x*2^(n-k) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    _ ≤ _ := Nat.le_add_left ..

theorem Loss.late (p : Loss x k) (l : 3*k≤n) : ShiftLoss x n :=
  (shift_loss_iff ..).mpr fun b => middle_profile l b p

theorem shift_test (x : Nat) : (∃ k, Loss x k) ↔ ∃ n, ShiftLoss x n := by
  constructor
  · rintro ⟨k,p⟩
    exact ⟨3*k,p.late (Nat.le_refl _)⟩
  rintro ⟨n,p⟩
  exact ⟨n,p.loss⟩

theorem bounded_one_copy :
    (∀ z, ∃ B, ∀ t, walk t z≤B) ↔ ∀ x, 0<x → ∃ n, ShiftLoss x n := by
  rw [word_criterion]
  simp only [← shift_test,rejected_iff_loss]

theorem component_one_copy (z : Nat) :
    Escapes T z ↔ ∃ x, Meet T z x ∧ 0<x ∧ ∀ n, ¬ShiftLoss x n := by
  rw [word_component]
  simp only [← not_exists,← shift_test,rejected_iff_loss]

/-!
## Two races

For $x=15$ and $n=6$ the start is $79$. It stays above
its starting value at every positive step up to the
deadline. Yet $39$ arrives at the same endpoint, 101,
one step sooner. A test looking only for a drop misses
this defeat.

For $x=27$ the first failure is at $59$. The proof
uses [the old comparison](results.html#r-copies-27)
through $58$. For $n\ge59$, step 59 itself produces a
smaller starting value for the remaining $n-59$ steps.
-/

theorem small_race :
    walk 6 (15+2^6)=101 ∧ walk 5 (7+2^5)=101 ∧
      (∀ i≤6, 0<i → 15+2^6<walk i (15+2^6)) ∧ ShiftLoss 15 6 := by
  refine ⟨by decide,by decide,by decide,39,by decide,5,by decide,by decide⟩

theorem late_shift (p : ShiftLoss x k) (b : 3*k≤n) : ShiftLoss x n :=
  p.loss.late b

theorem first_at_27 (n : Nat) : ShiftLoss 27 n ↔ 59≤n := by
  constructor
  · intro p
    exact Nat.le_of_not_gt fun b => no_loss_prefix last_win27.1 (by omega : n≤58) p.loss
  intro b
  have l : walk 59 (27+2^n)<27+2^n := by
    obtain ⟨k,j⟩ := Nat.exists_eq_add_of_le b
    rw [j,Nat.pow_add,(walk_lift ..).1,show walk 59 27=23 by decide +kernel,
      show oddCount 59 27=37 by decide +kernel]
    have := Nat.two_pow_pos k
    omega
  exact ⟨_,l,n-59,by omega,by
    unfold walk;rw [← orbit_add,Nat.add_sub_of_le b]⟩

/-!
## Exercise 25.2

**Statement.** Why does the defeat of 79 at time six
tell us nothing by itself about whether the trajectory
from 15 eventually repeats?

<details class="proof" markdown="1">
<summary>Solution</summary>

The component criterion asks for **some** representative
which wins at every depth. The example eliminates the
choice 15. It gives no information about whether other
representatives can win forever. A direct iteration
shows that 15 reaches one, independently of this test.

</details>

**Open question** Can one prove a failure somewhere for
every fixed positive $x$? A bound uniform in $x$ is impossible
because arbitrarily long initial runs of odd steps occur.
-/

/-!
## Presence can persist even when the count falls

The list `Multiplier.visitors` counts each smaller
visitor once and permits zero steps. A witness
automatically has positive source and positive
deadline. Its length is the count $V_{n,0}(x+2^n)$
of [207, §1](https://rstation.ai/problems/collatz/papers/207/v1).

The [same-deadline theorem](results.html#r-one-binary)
gives more than eventual persistence. Once the list
is nonempty it is nonempty at **every** later deadline.
The list can shrink. For $x=6$ the target changes from
$T^2(10)=8$ to $T^3(14)=17$. The three visitors
$3,5,8$ give way to just $7,11$.
-/

def visitors (x n : Nat) : List Nat :=
  (List.range (x+2^n)).filter fun v =>
    decide (∃ s≤n, walk s v=walk n (x+2^n))

theorem visitor_iff {v : Nat} :
    v ∈ visitors x n ↔ v<x+2^n ∧ ∃ s≤n, walk s v=walk n (x+2^n) := by
  simp only [visitors,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem shift_visitor (x n : Nat) : ShiftLoss x n ↔ ∃ v, v ∈ visitors x n := by
  simp only [ShiftLoss,visitor_iff]

theorem positive_visitor {v : Nat} (a : v ∈ visitors x n) : 0<v ∧ 0<n := by
  obtain ⟨b,s,l,e⟩ := visitor_iff.mp a
  constructor
  · apply Nat.pos_of_ne_zero
    intro z
    have h : walk s 0=0 := by
      clear l e
      induction s with
      | zero => rfl
      | succ s ih => exact ih
    have p := walk_pos (show 0<x+2^n from Nat.lt_of_lt_of_le
      (Nat.two_pow_pos _) (Nat.le_add_left ..)) n
    rw [z,h] at e
    omega
  apply Nat.pos_of_ne_zero
  intro z
  subst n
  rw [show s=0 by omega] at e
  exact Nat.ne_of_lt b e

theorem bounded_visitors :
    (∀ z, ∃ B, ∀ t, walk t z≤B) ↔
      ∀ x, 0<x → ∃ n, 0<n ∧ ∃ v, 0<v ∧ v ∈ visitors x n := by
  rw [bounded_one_copy]
  constructor
  · intro h x p
    obtain ⟨n,b⟩ := h x p
    obtain ⟨v,a⟩ := (shift_visitor ..).mp b
    exact ⟨n,(positive_visitor a).2,v,(positive_visitor a).1,a⟩
  intro h x p
  obtain ⟨n,_,v,_,a⟩ := h x p
  exact ⟨n,(shift_visitor ..).mpr ⟨v,a⟩⟩

theorem visitor_fall :
    visitors 6 2=[3,5,8] ∧ visitors 6 3=[7,11] := by
  decide +kernel

end Collatz.Multiplier
