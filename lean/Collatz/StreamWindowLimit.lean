import Collatz.StreamPlateau

/-!
# Stabilizing any finite table

For fixed $d,k$ there are finitely many cells, each eventually
constant. Maximize the first hitting times of the starts that
do reach 1. This gives a single date after which the table is
correct on *all* cells. We have no effective bound here. The
argument uses the unknown set of eventual successes.

There are also just finitely many pairs of rows at a fixed
depth $d$. For each pair that differs in the limit, pick a
single high integer witnessing the difference. Take enough
high bits $K$ for all of them. For every $k\ge K$, the
partition of rows at that high precision eventually agrees
with the full partition for the union (`Basin.stable_rows`).
The date can depend on $k$.
-/

namespace Collatz.Basin

def Same (S : Question) (d k x y : Nat) :=
  ∀ q, q<2^k → (S (x+2^d*q) ↔ S (y+2^d*q))

def Small (S : Question) (d k w : Nat) :=
  ∃ xs : List Nat, xs.length≤w ∧
    ∀ x, x<2^d → ∃ y∈xs, y<2^d ∧ Same S d k x y

variable {S : Question} {d k x y n : Nat}

theorem uniform (l : Nat) {P : Nat → Nat → Prop}
    (event : ∀ i, ∃ N, ∀ n, N≤n → P i n) :
    ∃ N, ∀ n, N≤n → ∀ i, i<l → P i n := by
  induction l with
  | zero => exact ⟨0,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ l ih =>
    obtain ⟨a,p⟩ := ih
    obtain ⟨b,e⟩ := event l
    refine ⟨a+b,fun n h i lt => ?_⟩
    by_cases k : i=l
    · exact k.symm ▸ e n (by omega)
    exact p n (by omega) i (by omega)

theorem settles (l : Nat) : ∃ N, ∀ n, N≤n → ∀ i, i<l → (Within n i ↔ reaches i) := by
  apply uniform
  intro i
  by_cases k : reaches i
  · obtain ⟨t,e⟩ := k
    exact ⟨t,fun n h => ⟨fun _ => ⟨t,e⟩,fun _ => ⟨t,h,e⟩⟩⟩
  · exact ⟨0,fun _ _ => ⟨fun ⟨t,_,e⟩ => ⟨t,e⟩,fun h => False.elim (k h)⟩⟩

theorem finite_test (S : Question) (d x y : Nat) :
    ∃ K, ∀ k, K≤k → (Same S d k x y ↔ sectionAt S 2 d x=sectionAt S 2 d y) := by
  by_cases e : sectionAt S 2 d x=sectionAt S 2 d y
  · refine ⟨0,fun k _ => ⟨fun _ => e,fun _ q _ => ?_⟩⟩
    exact Iff.of_eq (congrFun e q)
  have witness : ∃ q, ¬(sectionAt S 2 d x q ↔ sectionAt S 2 d y q) := by
    apply Classical.byContradiction
    intro no
    exact e (funext fun i => propext (Classical.byContradiction fun h => no ⟨i,h⟩))
  obtain ⟨q,ne⟩ := witness
  exact ⟨q,fun k h => ⟨fun p =>
    False.elim (ne (p q (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self))),
    fun w => False.elim (e w)⟩⟩

theorem preserves (d k : Nat) :
    ∃ N, ∀ n, N≤n → ∀ x, x<2^d → ∀ y, y<2^d →
      (Same (Within n) d k x y ↔ Same reaches d k x y) := by
  obtain ⟨N,u⟩ := settles (2^(d+k))
  refine ⟨N,fun n a x hx y hy => ?_⟩
  unfold Same
  exact forall_congr' fun q => forall_congr' fun h =>
    iff_congr (u n a _ (Pairs.extend hx h)) (u n a _ (Pairs.extend hy h))

theorem stable_rows (d : Nat) :
    ∃ K, ∀ k, K≤k → ∃ N, ∀ n, N≤n → ∀ x, x<2^d → ∀ y, y<2^d →
      (Same (Within n) d k x y ↔ sectionAt reaches 2 d x=sectionAt reaches 2 d y) := by
  obtain ⟨K,s⟩ := uniform (2^d) (fun x => uniform (2^d) (finite_test reaches d x))
  refine ⟨K,fun k h => ?_⟩
  obtain ⟨N,p⟩ := preserves d k
  exact ⟨N,fun n a x hx y hy => (p n a x hx y hy).trans (s k h x hx y hy)⟩

end Collatz.Basin
