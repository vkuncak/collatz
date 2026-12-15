import Collatz.VisitWindow

/-!
# Follow one escaping component

Two rows belong to the same component (`FirstRows.Meet`)
if their paths reach a common height, possibly at different
times. Escape (`Escapes`) means eventually exceeding every
fixed bound. It passes to every row of the component.

Suppose a row $x$ below our cutoff escapes. At each high
target on that path we now have a winning visit from
the interval $[m,5m/3]$. Could there be a different
temporary winner each time?

A loss persists. In any finite list of starts there is
a date after which only those that win forever
(`Multiplier.AlwaysWins`) can still win. Choose a height
on our path larger than *all* entries of those rows
up to that date. The winning visit must arrive later.
Its row belongs to the original component, and wins
forever. The proof supplies no way to know the date.
-/

namespace Collatz.Multiplier

open FirstRows

variable {m K x v t n L : Nat}

theorem Loss.later_date (h : Loss x t) (u : t≤n) : Loss x n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le u
  exact h.persist a

theorem winners_settle (K : Nat) :
    ∃ t, ∀ v<K, ¬Loss v t → AlwaysWins v := by
  induction K with
  | zero => exact ⟨0,fun _ l => by omega⟩
  | succ K ih =>
    obtain ⟨t,u⟩ := ih
    by_cases h : AlwaysWins K
    · refine ⟨t,fun v l a => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|e
      · rwa [e]
      exact u v e a
    obtain ⟨s,b⟩ := Classical.not_forall.mp h
    have a := Classical.byContradiction b
    refine ⟨t+s,fun v l g => ?_⟩
    by_cases e : v=K
    · subst v
      exact (g (a.later_date (by omega))).elim
    exact u v (by omega) (fun p => g (p.later_date (by omega)))

theorem large_winners (K : Nat) :
    ∃ B, ∀ v<K, ∀ s, B<walk s v → ¬Loss v s → AlwaysWins v := by
  obtain ⟨t,h⟩ := winners_settle K
  obtain ⟨B,b⟩ := finite_table T K t
  refine ⟨B,fun v l s a g => h v l (fun u => g (u.later_date ?_))⟩
  exact Nat.le_of_not_gt fun d => Nat.not_lt_of_ge (b v l s d) a

set_option exponentiation.threshold 512

theorem window_escape (b : 2^500≤m) (c : x<edge m) :
    Escapes T x ↔ ∃ v, Window m v ∧ Meet T x v ∧ AlwaysWins v := by
  constructor
  · intro esc
    obtain ⟨B,h⟩ := large_winners (5*m+1)
    obtain ⟨n,l⟩ := esc (B+edge m)
    have u : B+edge m<walk n x := l n (Nat.le_refl _)
    obtain ⟨v,s,w,_,e,p⟩ := window_visit b c (by omega : edge m≤walk n x)
    have a := w.2
    exact ⟨v,w,⟨n,s,e.symm⟩,h v (by omega) s (by omega) p⟩
  rintro ⟨v,w,g,u⟩
  exact g.escapes (u.escapes (Nat.lt_of_lt_of_le (Nat.two_pow_pos 500) (Nat.le_trans b w.1)))

/-!
# A certificate at just one bit length

In a given interval ask for one deadline $L$ by which
**every** row has lost (`Multiplier.WindowLoss`).
This is a finite, decidable condition. A single successful
test would rule out escape of **every** row below the
cutoff, including smaller bit lengths that the test never
mentions.

For a criterion for global boundedness one may choose
$m=2^k$. It is enough to pass this test at arbitrarily
large $k$ (`Multiplier.sparse_lengths`). Neither the date
$L$ nor a bound on the distance to the next successful
length is supplied. Using the test by enumeration at
$k=500$ would already be prohibitive.
-/

def WindowLoss (m L : Nat) :=
  ∀ v : Fin (5*m/3+1), m≤v.val → rejected v.val L

instance (m L : Nat) : Decidable (WindowLoss m L) := by
  unfold WindowLoss
  infer_instance

theorem window_loss_iff (m L : Nat) :
    WindowLoss m L ↔ ∀ v, Window m v → Loss v L := by
  constructor
  · intro h v w
    unfold Window at w
    exact (rejected_iff_loss ..).mp (h ⟨v,by omega⟩ w.1)
  intro h v l
  have := v.isLt
  exact (rejected_iff_loss ..).mpr (h v.val ⟨l,by omega⟩)

theorem window_bounded (b : 2^500≤m) (c : x<edge m) (h : WindowLoss m L) :
    ∃ B, ∀ t, walk t x≤B := by
  apply FallClock.repeat_bounded
  apply Classical.byContradiction
  intro f
  obtain ⟨v,w,_,p⟩ := (window_escape b c).mp ((escapes_iff_no_repeat T x).mpr f)
  exact p L ((window_loss_iff ..).mp h v w)

theorem all_lengths (g : ∀ x, ∃ B, ∀ t, walk t x≤B) (p : 0<m) :
    ∃ L, WindowLoss m L := by
  obtain ⟨t,b⟩ := winners_settle (5*m+1)
  refine ⟨t,(window_loss_iff ..).mpr (fun v w => ?_)⟩
  unfold Window at w
  apply Classical.byContradiction
  intro a
  obtain ⟨i,l⟩ := (word_criterion.mp g) v (by omega)
  exact (b v (by omega) a) i ((rejected_iff_loss ..).mp l)

theorem sparse_lengths :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
      ∀ K, ∃ k L, K≤k ∧ WindowLoss (2^k) L := by
  constructor
  · intro g K
    obtain ⟨L,h⟩ := all_lengths g (Nat.two_pow_pos K)
    exact ⟨K,L,Nat.le_refl _,h⟩
  intro f x
  obtain ⟨k,L,l,g⟩ := f (500+x)
  have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 500≤k)
  have u := Nat.lt_two_pow_self (n:=k)
  exact window_bounded p (by unfold edge;omega) g

/-!
## Exercise 34.1

**Statement.** At $m=2^{k+1}$, how large must a
successful deadline $L$ be, even before considering
any difficult rows?

<details class="proof" markdown="1">
<summary>Solution</summary>

The row $3\cdot2^k-1$ is inside the interval.
Its first $k$ steps are rises and it therefore wins
through step $k$ (`Multiplier.all_rises`).
Consequently $L\ge k+1$.

</details>
-/

theorem window_wait {k : Nat} (h : WindowLoss (2^(k+1)) L) : k<L := by
  have p := Nat.two_pow_pos k
  have w : Window (2^(k+1)) (2^k*3-1) := by
    rw [Window,Nat.pow_succ];omega
  have a : ¬rejected (2^k*3-1) k := by
    apply all_rises
    exact Coordinated.initial_count (z:=3) (by omega)
  exact Nat.lt_of_not_ge fun u => a (rejected_later
    ((rejected_iff_loss ..).mpr ((window_loss_iff ..).mp h _ w)) u)

end Collatz.Multiplier
