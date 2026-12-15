import Collatz.SteadyEstimate

/-!
# Let the deadline grow at a fixed height

For a fixed target $y$ the empty path gives an
estimate at most $y$. We can ignore sources above
$y$ for **both** contests. Eventually every source
at most $y$ that will ever reach $y$ has already
done so. Call the search complete at that date
(`Multiplier.CompleteAt`).

Why could a later visit from such a source do no
better? A return to the same height has multiplier
strictly below one (`Multiplier.cycle_multiplier`).
A winning visit must therefore be the first visit
from its own row. Once the search is complete, the
two source choices and the estimate stay fixed.
This conclusion concerns one height. For infinitely
many different heights we could need infinitely many
different waiting times.
-/

namespace Collatz.Multiplier

open FirstRows

variable {n t s v y b x : Nat}

def CompleteAt (y n : Nat) :=
  ∀ v, v≤y → Reaches T v y → ∃ s, s≤n ∧ walk s v=y

theorem complete_late (y : Nat) : ∃ N, ∀ n, N≤n → CompleteAt y n := by
  let P := fun (v : Fin (y+1)) n => Reaches T v.val y → ∃ s, s≤n ∧ walk s v.val=y
  have h (v) : ∃ N, ∀ n, N≤n → P v n := by
    by_cases g : Reaches T v.val y
    · obtain ⟨i,e⟩ := g
      exact ⟨i,fun _ l _ => ⟨i,l,e⟩⟩
    exact ⟨0,fun _ _ z => (g z).elim⟩
  obtain ⟨N,u⟩ := common_date P h
  exact ⟨N,fun n l v b => u n l ⟨v,by omega⟩⟩

theorem CompleteAt.row (c : CompleteAt y n) (l : n≤t) : leastInput t y=leastInput n y := by
  obtain ⟨s,h,e⟩ := (least_spec t y).1
  have b : leastInput t y≤y := input_le (Nat.zero_le t) (show walk 0 y=y from rfl)
  obtain ⟨i,m,u⟩ := c _ b ⟨s,e⟩
  obtain ⟨j,d,w⟩ := (least_spec n y).1
  exact Nat.le_antisymm (input_le (Nat.le_trans d l) w) (input_le m u)

theorem CompleteAt.first (c : CompleteAt y n) (p : Preferred t y v) (a : AtProfile t y v s) :
    s≤n := by
  apply Nat.le_of_not_gt
  intro h
  have m : profileStart t y≤y := by
    apply ExactVisit.upper _ (Nat.zero_le t) (show walk 0 y=y from rfl)
    rw [exact_iff]
    simp [oddCount,walk,orbit]
  obtain ⟨i,l,f⟩ := c v (Nat.le_trans a.le_start m) ⟨s,a.2.1⟩
  have := winner_once (p.survives a) (by omega : i≤s) (f.trans a.2.1.symm)
  omega

theorem CompleteAt.winner (c : CompleteAt y n) (l : n≤t) (p : Preferred n y b) :
    Preferred t y b ∧ profileStart t y=profileStart n y := by
  obtain ⟨v,q⟩ := preferred_exists t y
  obtain ⟨i,r⟩ := p.1
  obtain ⟨s,a⟩ := q.1
  have h := c.first q a
  have m := Nat.le_trans r.1 l
  have u := r.of_reverse h a.2.1 (a.comparison m r.2.1)
  have w := a.of_reverse m r.2.1 (r.comparison h a.2.1)
  have e := Nat.le_antisymm (p.2 v s u) (q.2 b i w)
  exact ⟨e.symm ▸ q,w.estimate.trans r.estimate.symm⟩

/-!
# At a repeated target all shifted errors agree

At two dates with the same target, after the first
search is complete the least source and the prediction
agree. This gives equality of the errors. The error
after shifting the target by a positive multiple of
$3^n$ is the prediction minus the preferred source.
The same comparison applies. The period used for the
shift is determined by each **deadline**, so the two
shifted targets themselves need not coincide.
-/

def shiftedAt (x n r : Nat) := excess n (walk n x+3^n*r)

def Alike (x n t : Nat) :=
  rowAt x n=rowAt x t ∧ estimateAt x n=estimateAt x t ∧
  (∀ v, Preferred n (walk n x) v ↔ Preferred t (walk t x) v) ∧
  ∀ r, shiftedAt x n r=shiftedAt x t r

theorem CompleteAt.alike (c : CompleteAt (walk n x) n) (l : n≤t)
    (h : walk n x=walk t x) : Alike x n t := by
  obtain ⟨b,p⟩ := preferred_exists n (walk n x)
  obtain ⟨q,u⟩ := c.winner l p
  unfold Alike rowAt estimateAt shiftedAt
  rw [← h]
  refine ⟨(c.row l).symm,u.symm,fun v => ?_,fun r => ?_⟩
  · constructor
    · intro w
      rwa [w.unique p]
    intro w
    rwa [w.unique q]
  cases r with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,excess,c.row l,u]
  | succ r => rw [(p.progression r).2,(q.progression r).2,u]

theorem Steady.alike {a D : Nat} (h : Steady x a b D) :
    ∃ N, ∀ n t, N≤n → N≤t → Alike x n t := by
  obtain ⟨N,f⟩ := h
  refine ⟨N,fun n t l g => ?_⟩
  have p := f n l
  have q := f t g
  refine ⟨p.row.trans q.row.symm,p.estimate.trans q.estimate.symm,fun v => ?_,fun r => ?_⟩
  · exact ⟨fun w => (w.unique p.win).symm ▸ q.win,fun w => (w.unique q.win).symm ▸ p.win⟩
  cases r with
  | zero =>
    simp only [shiftedAt,Nat.mul_zero,Nat.add_zero]
    exact p.errors.1.trans q.errors.1.symm
  | succ r => exact (p.errors.2 r).trans (q.errors.2 r).symm

theorem Alike.errors (u : Alike x n t) : errorAt x n=errorAt x t := by
  have := u.2.2.2 0
  simp only [shiftedAt,Nat.mul_zero,Nat.add_zero] at this
  exact this

theorem repeated_answers {i j : Nat} (l : i<j) (e : walk i x=walk j x) :
    ∃ N, ∀ n, N≤n → Alike x n (n+(j-i)) := by
  obtain ⟨B,g⟩ := FallClock.repeat_bounded (x:=x) ⟨i,j,l,e⟩
  obtain ⟨m,h⟩ := common_date (fun (v : Fin (B+1)) n => CompleteAt v.val n)
    (fun v => complete_late v.val)
  refine ⟨m+i,fun n a => ?_⟩
  have c : CompleteAt (walk n x) n :=
    h n (by omega) ⟨walk n x,Nat.lt_succ_of_le (g _)⟩
  apply c.alike (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i≤n by omega)
  rw [show i+d+(j-i)=j+d by omega]
  exact extend_visit e d

/-!
# Eventual periodicity with no convergence hypothesis

Combine the two cases of the proof. On a repeated
trajectory any period of its eventual loop works.
On an escaping trajectory we can take period one.
The same period and starting date work for **all**
shifts $y_n+r3^n$, even $r=0$ (`Multiplier.shiftedAt`).

We assert existence of such a date and period. A
finite string of repeating answers gives no guarantee
that the pattern will continue. The criterion for
a visit to one in [Chapter 36](results.html#r-exact-window)
requires *zero* error in a block of known length.
-/

def RepeatingAnswers (x : Nat) :=
  ∃ N P, 0<P ∧ ∀ n, N≤n → Alike x n (n+P)

theorem periodic_answers (x : Nat) : RepeatingAnswers x := by
  by_cases r : FallClock.Repeats x
  · obtain ⟨i,j,l,e⟩ := r
    obtain ⟨N,h⟩ := repeated_answers l e
    exact ⟨N,j-i,by omega,h⟩
  have esc := (escapes_iff_no_repeat T x).mpr r
  obtain ⟨a,b,D,u⟩ := steady_escape esc
  obtain ⟨N,h⟩ := u.alike
  exact ⟨N,1,by decide,fun n l => h n (n+1) l (by omega)⟩

theorem periodic_errors (x : Nat) :
    ∃ N P, 0<P ∧ ∀ n, N≤n → errorAt x n=errorAt x (n+P) ∧
      ∀ r, shiftedAt x n r=shiftedAt x (n+P) r := by
  obtain ⟨N,P,p,h⟩ := periodic_answers x
  exact ⟨N,P,p,fun n l => ⟨(h n l).errors,(h n l).2.2.2⟩⟩

theorem steady_one (x : Nat) : Reaches T x 1 ↔ Steady x 1 1 1 := by
  constructor
  · rintro ⟨t,u⟩
    refine ⟨t+1,fun n l => ?_⟩
    have small : walk n x=1 ∨ walk n x=2 := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show t≤n by omega)
      unfold walk
      rw [orbit_add,u]
      exact one_cycle d
    have w := least_positive n (show 0<walk n x by omega)
    have f : leastInput n (walk n x)≤1 := by
      rcases small with h|h
      · exact input_le (Nat.zero_le n) (show walk 0 1=walk n x from h.symm)
      exact input_le (show 1≤n by omega) (show walk 1 1=walk n x from h.symm)
    have c := small_exact n (by omega) small
    unfold excess at c
    obtain ⟨v,q⟩ := preferred_exists n (walk n x)
    obtain ⟨s,p⟩ := q.1
    have := p.le_start
    have := input_le p.1 p.2.1
    exact ⟨show leastInput n (walk n x)=1 by omega,(show v=1 by omega) ▸ q,
      show profileStart n (walk n x)=1 by omega⟩
  rintro ⟨N,h⟩
  have a := (h N (Nat.le_refl _)).row
  obtain ⟨s,_,e⟩ := (least_spec N (walk N x)).1
  unfold rowAt at a
  rw [a] at e
  rcases one_cycle s with u|u
  · exact ⟨N,e.symm.trans u⟩
  exact ⟨N+1,by rw [orbit_succ,show orbit T N x=2 from e.symm.trans u];rfl⟩

/-!
## Exercise 37.1

**Statement.** Suppose the inverse error takes
two different values infinitely often along a
trajectory from a positive number. What would
this tell us about that trajectory?

<details class="proof" markdown="1">
<summary>Solution</summary>

An escape would give a constant from some date on.
The trajectory must therefore repeat. It cannot
reach one because that would give eventual zero
error. It must enter a nontrivial cycle.

</details>

**Open question** On a hypothetical nontrivial cycle
could the error be a positive constant at every
sufficiently late date? The count in Chapter 36
limits zeroes but does not force different positive
values.
-/

end Collatz.Multiplier
