import Collatz.PartialPeriod

/-!
# Can the prediction stay wrong forever?

It is tempting to think the prediction will eventually
catch up with the actual table. At $N=28$ it misses
**54 consecutive discoveries forever**. The witness
is the path from 27. We can prove it without following
any sufficiently long inverse tree.

First work with any deterministic map. If just one visit
in the whole table reaches $y$, follow its row back to
the start. Every earlier value on that row must also have
just one visit. A second visit would supply a second visit
to $y$ after the same number of extra steps.
-/

namespace Collatz.Multiplier

open FirstRows

variable {N x n i t : Nat} {f : Nat → Nat}

def Sole (f : Nat → Nat) (N t x : Nat) :=
  x<N ∧ ∀ v j, v<N → orbit f j v=orbit f t x → v=x ∧ j=t

theorem Sole.prefix (h : Sole f N t x) (l : i≤t) : Sole f N i x := by
  refine ⟨h.1,?_⟩
  intro v j p e
  have q := h.2 v (j+(t-i)) p (by rw [orbit_add,e,← orbit_add,Nat.add_sub_of_le l])
  omega

theorem Sole.first (h : Sole f N t x) : First f N t x := by
  refine ⟨h.1,?_⟩
  intro j _ v p e
  have := h.2 v j p e
  omega

theorem closed_forever {S : Nat → Prop} (c : ∀ y, S y → S (f y)) (h : S x) (i : Nat) :
    S (orbit f i x) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [orbit_succ];exact c _ ih

theorem sole_before_entry {S : Nat → Prop} (c : ∀ y, S y → S (f y))
    (small : ∀ y, y<x → S y) (out : ¬S (orbit f t x))
    (hit : S (orbit f (t+1) x)) : Sole f (x+1) t x := by
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro v j p e
  have a : v=x := by
    apply Classical.byContradiction
    intro b
    exact out (e ▸ closed_forever c (small v (by omega)) j)
  subst v
  refine ⟨rfl,Nat.le_antisymm ?_ ?_⟩
  · apply Nat.le_of_not_gt
    intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [orbit_add] at e
    exact out (e ▸ closed_forever c hit k)
  apply Nat.le_of_not_gt
  intro h
  have g := congrArg f e
  rw [← orbit_succ f,← orbit_succ f] at g
  have b : S (orbit f (j+1) x) := g.symm ▸ hit
  have r : j+1≤t := h
  obtain ⟨k,l⟩ := Nat.exists_eq_add_of_le r
  apply out
  rw [l,orbit_add]
  exact closed_forever c b k

/-!
## When the additive correction is too large

At some step $i$ the inequality
$2^i T^i(x)\ge N3^{h_i}$ may start to hold
(`Multiplier.Over`). From then on each extra step
preserves it. If the endpoint occurs at just one visit,
this rules out a positive prediction at **any** deadline.
-/

def Over (N i x : Nat) := N*3^oddCount i x≤2^i*walk i x

theorem Over.later (a : Over N i x) (l : i≤t) : Over N t x := by
  induction l with
  | refl => exact a
  | @step n _ ih =>
    rw [Over,InverseTime.last_count,Nat.pow_add,← Nat.mul_assoc,Nat.pow_succ,Nat.mul_assoc (2^n),
      show walk (n+1) x=T (walk n x) from orbit_succ ..]
    apply Nat.le_trans (Nat.mul_le_mul_right _ ih)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    unfold T
    split <;> rename_i h
    · rw [h];simp;omega
    rw [show walk n x%2=1 by omega,Nat.pow_one]
    omega

theorem Sole.missed (h : Sole T N t x) (a : Over N i x) (l : i≤t) (n : Nat) :
    ¬Predicted N n (walk t x) := by
  intro b
  obtain ⟨v,j,p,_,e,q⟩ := prediction_iff.mp b
  obtain ⟨rfl,rfl⟩ := h.2 v j p e
  exact Nat.not_lt_of_ge (a.later l) q

/-!
## The path from 27

The starts below $27$ are trapped in a set of 35
values. The path from $27$ is outside this set at step
58, where it reaches $46$, and enters at step 59,
where it reaches $23$. A deterministic path cannot
repeat a value before first entering a closed set.
This gives uniqueness at every time from zero through 58.

We know from the example in the preceding section that
step five is already over the bound. Thus the 54 heights
from step five through step 58 are distinct first
appearances and the profile test never includes any of
them. The list also contains the shortcut peak $4616$.
-/

def trap27 := List.range 27 ++ [29,32,35,38,40,44,53,80]

theorem trap27_closed (y : Nat) (h : y ∈ trap27) : T y ∈ trap27 := by
  have a : ∀ z ∈ trap27, T z ∈ trap27 := by decide +kernel
  exact a y h

theorem last_alone : Sole T 28 58 27 := by
  refine sole_before_entry trap27_closed ?_ ?_ ?_
  · intro y h
    exact List.mem_append_left _ (List.mem_range.mpr h)
  · decide +kernel
  decide +kernel

theorem permanent_misses (a : 5≤i) (b : i≤58) :
    First T 28 i 27 ∧ ∀ n, ¬Predicted 28 n (walk i 27) := by
  have q := last_alone.prefix b
  exact ⟨q.first,q.missed (i:=5) (by unfold Over;decide +kernel) a⟩

theorem missed_peak :
    walk 45 27=4616 ∧ ∀ n, ¬Predicted 28 n 4616 := by
  have e : walk 45 27=4616 := by decide +kernel
  exact ⟨e,e ▸ (permanent_misses (i:=45) (by decide) (by decide)).2⟩

theorem trap27_bound {y : Nat} (a : y ∈ trap27) : y≤80 := by
  have h : ∀ z ∈ trap27, z≤80 := by decide +kernel
  exact h _ a

theorem peak28 (a : x<28) (n : Nat) : walk n x≤4616 ∧
    (walk n x=4616 ↔ x=27 ∧ n=45) := by
  have e := missed_peak.1
  have u : walk n x=4616 ↔ x=27 ∧ n=45 := by
    refine ⟨fun k => (last_alone.prefix (by decide : 45≤58)).2 _ _ a (k.trans e.symm),?_⟩
    rintro ⟨rfl,rfl⟩
    exact e
  refine ⟨?_,u⟩
  by_cases h : x<27
  · have b : x ∈ trap27 := List.mem_append_left _ (List.mem_range.mpr h)
    exact Nat.le_trans (trap27_bound (closed_forever trap27_closed b n)) (by decide)
  have : x=27 := by omega
  subst x
  by_cases l : n<59
  · have s : ∀ i : Fin 59, walk i.val 27≤4616 := by decide +kernel
    exact s ⟨n,l⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [walk,orbit_add]
  have b : walk 59 27 ∈ trap27 := by decide +kernel
  exact Nat.le_trans (trap27_bound (closed_forever trap27_closed b j)) (by decide)

end Collatz.Multiplier
