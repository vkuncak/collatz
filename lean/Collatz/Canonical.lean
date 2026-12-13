import Collatz.Record

/-!
# Canonical predecessors of positive record outputs

A canonical source is the least one for its next record. To recognize
the path structure, remove factors of four from $3n-1$. Each such
factor accounts for an initial pair 01 of balance zero. Replacing the
remaining balanced beginning by a shorter history can preserve the
record output even though the source changes.

Write 3n−1 = 4^s u, with 4 not dividing u. Every path starts with
s copies of 01. Odd u then gives the record immediately. Otherwise
the next two steps are even. On a successful path the first return
to balance after them takes place at a smaller section value and
leaves the final record unchanged.
-/

namespace Collatz.Record

private theorem advance {x t : Nat} (hx : x%9 = 8) (lt : t < gap x)
    (live : walk (t+1) x ≠ 1) (low : excess (t+1) x ≤ 0) : t+1 < gap x := by
  by_cases eq : gap x = t+1
  · have h := hit hx
    unfold landing at h
    rw [eq] at h
    omega
  omega

private theorem pair_loop {x t s u : Nat} (hx : x%9 = 8) (lt : t < gap x)
    (bal : excess t x = 0) (hu : 0 < u) (e : walk t x = 2 + 3*(4^s*u)) :
    walk (t+2*s) x = 2 + 3*(3^s*u) ∧ excess (t+2*s) x = 0 ∧ t+2*s < gap x := by
  induction s generalizing t u with
  | zero => simpa using And.intro e (And.intro bal lt)
  | succ s ih =>
    rw [Nat.pow_succ', Nat.mul_assoc 4] at e
    have hp : 0 < 4^s*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have eq1 : walk (t+1) x = 1 + 6*(4^s*u) := by
      rw [show walk (t+1) x = T (walk t x) from orbit_succ T t x, e,T]
      split <;> omega
    have b1 : excess (t+1) x = -1 := by rw [excess_succ,bal,e]; omega
    have lt1 := advance hx lt (by omega) (by omega)
    have eq2 : walk (t+2) x = 2 + 3*(4^s*(3*u)) := by
      rw [show walk (t+2) x = T (walk (t+1) x) from orbit_succ T (t+1) x, eq1,T,
          Nat.mul_left_comm (4^s) 3]
      split <;> omega
    have b2 : excess (t+2) x = 0 := by rw [excess_succ,b1,eq1]; omega
    have lt2 : t+2 < gap x := advance hx lt1 (by rw [eq2,Nat.mul_left_comm (4^s) 3]; omega) (Int.le_of_eq b2)
    rw [show t+2*(s+1) = (t+2)+2*s by omega, Nat.pow_succ, Nat.mul_assoc]
    exact ih lt2 b2 (by omega) eq2

theorem alternating {n s u : Nat} (e : 3*n-1 = 4^s*u) (hu : 0 < u) :
    walk (2*s) (Nine.point n) = 2 + 3*(3^s*u) ∧
    excess (2*s) (Nine.point n) = 0 ∧ 2*s < gap (Nine.point n) := by
  have hp : 0 < 4^s*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have start := Nine.point_eq (n := n) (by omega)
  have hx : Nine.point n%9 = 8 := by omega
  have base : walk 0 (Nine.point n) = 2 + 3*(4^s*u) := by change Nine.point n = _; omega
  simpa only [Nat.zero_add] using pair_loop hx (spec hx).1 rfl hu base

private theorem odd_product (s : Nat) {u : Nat} (h : u%2 = 1) : (3^s*u)%2 = 1 := by
  induction s with
  | zero => simpa using h
  | succ s ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

/-- Each prescribed pair has parity digits 0 then 1 in chronological order. -/
theorem pair_bits {n s u i : Nat} (e : 3*n-1 = 4^s*u) (hu : 0 < u) (lt : i < s) :
    walk (2*i) (Nine.point n)%2 = 0 ∧ walk (2*i+1) (Nine.point n)%2 = 1 := by
  let q := 4^(s-(i+1))*u
  have hq : 0 < q := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have eq : 3*n-1 = 4^i*(4*q) := by
    unfold q
    rw [← Nat.mul_assoc 4, ← Nat.pow_succ', ← Nat.mul_assoc, ← Nat.pow_add,
      show i+(s-(i+1)+1) = s by omega, e]
  have h := (alternating eq (by omega)).1
  rw [Nat.mul_left_comm (3^i) 4] at h
  rw [show walk (2*i+1) (Nine.point n) = T (walk (2*i) (Nine.point n)) from orbit_succ T _ _,h,T]
  split <;> omega

theorem final_bit {n s u : Nat} (e : 3*n-1 = 4^s*u) (hu : u%2 = 1) :
    walk (2*s) (Nine.point n)%2 = 1 := by
  have := odd_product s hu
  rw [(alternating e (by omega)).1]
  omega

/-- The record word is s pairs 01 followed by a final odd step. -/
theorem canonical {n s u : Nat} (e : 3*n-1 = 4^s*u) (hu : u%2 = 1) :
    gap (Nine.point n) = 2*s+1 ∧ 2*step n = 3^s*u+1 := by
  obtain ⟨a,b,c⟩ := alternating e (by omega)
  have odd := odd_product s hu
  have h : excess (2*s+1) (Nine.point n) = 1 := by rw [excess_succ,b,a]; omega
  have eq : gap (Nine.point n) = 2*s+1 := Nat.le_antisymm (gap_le (.inr h)) c
  refine ⟨eq,?_⟩
  rw [step,landing,eq,Nine.index,
      show walk (2*s+1) (Nine.point n) = T (walk (2*s) (Nine.point n)) from orbit_succ T _ _,a,T]
  split <;> omega

-- Until the first recovery from a deficit of two, a deficit of one
-- must have been entered by an odd step. The final recovery then
-- takes a second odd step and reaches 8 modulo 9.
private theorem crossing {x a b : Nat} (ha : excess a x = -2) (le : a ≤ b) :
    ((∀ i, a ≤ i → i ≤ b → excess i x < 0) ∧ (excess b x = -1 → walk b x%3 = 2)) ∨
    ∃ t, a < t ∧ t ≤ b ∧ excess t x = 0 ∧ walk t x%9 = 8 ∧
      ∀ i, a ≤ i → i < t → excess i x < 0 := by
  induction le with
  | refl =>
    left
    refine ⟨?_,by omega⟩
    intro i hi hj
    rw [show i = a by omega,ha]
    decide
  | @step b le ih =>
    rcases ih with ⟨neg,mod3⟩ | ⟨t,lt,ht,u⟩
    · have hb := neg b le (Nat.le_refl _)
      have e := excess_succ b x
      have ht : walk (b+1) x = T (walk b x) := orbit_succ T b x
      by_cases he : excess (b+1) x = 0
      · right
        refine ⟨b+1,Nat.lt_succ_of_le le, Nat.le_refl _,he,?_,fun i hi hj => neg i hi (by omega)⟩
        rw [ht,T]
        split <;> omega
      · left
        refine ⟨?_,?_⟩
        · intro i hi hj
          by_cases h : i = b+1
          · rw [h]; omega
          exact neg i hi (by omega)
        · intro heq; change excess (b+1) x = -1 at heq; rw [ht,T]; split <;> omega
    · exact .inr ⟨t,lt,by omega,u⟩

theorem restart {x t : Nat} (hx : x%9 = 8) (lt : t < gap x)
    (bal : excess t x = 0) (hs : walk t x%9 = 8) :
    gap x = t + gap (walk t x) ∧ landing x = landing (walk t x) := by
  have transport (i : Nat) :
      (walk (t+i) x = 1 ∨ excess (t+i) x = 1) ↔
      (walk i (walk t x) = 1 ∨ excess i (walk t x) = 1) := by
    rw [excess_add,bal,Int.zero_add,show walk (t+i) x = walk i (walk t x) from orbit_add T _ _ _]
  have h := (transport (gap x-t)).mp (by rw [Nat.add_sub_of_le (by omega)]; exact hit hx)
  have a := gap_le h
  have b := gap_le ((transport _).mpr (hit hs))
  have eq : gap x = t + gap (walk t x) := by omega
  refine ⟨eq,?_⟩
  unfold landing walk
  rw [eq,orbit_add]

theorem balanced_drop {x t : Nat} (hx : x%9 = 8) (pos : 0 < t) (lt : t < gap x)
    (bal : excess t x = 0) : walk t x < x := by
  obtain ⟨k,rfl⟩ : ∃ k, t = 2*k := ⟨oddCount t x, by unfold excess at bal; omega⟩
  have b := contraction_even hx lt
  have d : 9^k < 10^k := Nat.pow_lt_pow_left (by decide) (by omega)
  have strict := Nat.lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_right d (by omega))
  exact Nat.lt_of_not_ge (fun ge => (Nat.not_le.mpr strict)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ ge)))

private theorem two_mod_four {u : Nat} (hu : u%4 = 2) (s : Nat) :
    (3^s*u)%4 = 2 := by
  induction s with
  | zero => simpa using hu
  | succ s ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

private theorem deficit {n s u : Nat} (e : 3*n-1 = 4^s*u) (hu : u%4 = 2) :
    2*s+2 < gap (Nine.point n) ∧ excess (2*s+2) (Nine.point n) = -2 := by
  let x := Nine.point n
  have hp : 0 < 4^s*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hx : x%9 = 8 := by have := Nine.point_eq (n := n) (by omega); unfold x; omega
  obtain ⟨eq,bal,lt⟩ := alternating e (by omega)
  let a := 2*s
  have h4 := two_mod_four hu s
  have h : walk a x%4 = 0 ∧ 8 ≤ walk a x := by unfold a x; omega
  have one : walk (a+1) x = walk a x/2 := by rw [show walk (a+1) x = T (walk a x) from orbit_succ T _ _, T, ite_eq_left (by omega)]
  have two : walk (a+2) x = walk (a+1) x/2 := by rw [show walk (a+2) x = T (walk (a+1) x) from orbit_succ T _ _, T, ite_eq_left (by omega)]
  change excess a x = 0 at bal
  have e1 : excess (a+1) x = -1 := by rw [excess_succ,bal]; omega
  have e2 : excess (a+2) x = -2 := by rw [excess_succ,e1]; omega
  have t1 : a+1 < gap x := advance hx lt (by omega) (by omega)
  have t2 : a+2 < gap x := advance hx t1 (by rw [two]; omega) (by rw [e2]; decide)
  exact ⟨t2,e2⟩

/-- A positive noncanonical record first returns to balance at a strictly
smaller section point after the two compulsory halvings. -/
theorem reset {n s u : Nat} (e : 3*n-1 = 4^s*u) (hu : u%4 = 2) (h : 0 < step n) :
    ∃ p t, 0 < p ∧ p < n ∧ 2*s+2 < t ∧ t < gap (Nine.point n) ∧
      excess t (Nine.point n) = 0 ∧ walk t (Nine.point n) = Nine.point p ∧
      step p = step n ∧ ∀ i, 2*s+2 ≤ i → i < t → excess i (Nine.point n) < 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun eq => by rw [eq,step_zero] at h; omega)
  have start := Nine.point_eq hn
  have hx : Nine.point n%9 = 8 := by omega
  have he := (spec hx).2.2.1 (by rw [← point_step]; have := Nine.point_eq h; omega)
  obtain ⟨lt,defic⟩ := deficit e hu
  rcases crossing defic (Nat.le_of_lt lt) with neg | ⟨t,ht,le,b,r,minimal⟩
  · have := neg.1 _ (Nat.le_of_lt lt) (Nat.le_refl _)
    omega
  have hlt : t < gap (Nine.point n) := Nat.lt_of_le_of_ne le (fun heq => by rw [heq] at b; omega)
  have drop := balanced_drop hx (by omega) hlt b
  let p := Nine.index (walk t (Nine.point n))
  have hv : walk t (Nine.point n) = Nine.point p := (Nine.point_index (.inr r)).symm
  refine ⟨p,t,by unfold p Nine.index; omega,by unfold p Nine.index; omega,ht,hlt,b,hv,?_,minimal⟩
  rw [step, ← hv, ← (restart hx hlt b r).2]
  rfl

theorem factor_four {z : Nat} (p : 0 < z) :
    ∃ s u, z = 4^s*u ∧ (u%2 = 1 ∨ u%4 = 2) := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases d : z%4 = 0
    · obtain ⟨s,u,e,h⟩ := ih (z/4) (by omega) (by omega)
      refine ⟨s+1,u,?_,h⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← e]
      omega
    exact ⟨0,z,by simp,by omega⟩

/-- The canonical source is on the same finite shortcut path. The prefix
to it has zero balance and the last 2s+1 shortcut steps give its record. -/
theorem canonical_suffix {n : Nat} (h : 0 < step n) :
    ∃ k s u t, 0 < k ∧ k ≤ n ∧ 3*k-1 = 4^s*u ∧ u%2 = 1 ∧ step k = step n ∧
      gap (Nine.point n) = t + (2*s+1) ∧ excess t (Nine.point n) = 0 ∧
      walk t (Nine.point n) = Nine.point k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,step_zero] at h; omega)
    obtain ⟨s,u,e,odd | extra⟩ := factor_four (z := 3*n-1) (by omega)
    · exact ⟨n,s,u,0,hn,Nat.le_refl _,e,odd,rfl,by rw [Nat.zero_add,(canonical e odd).1],rfl,rfl⟩
    obtain ⟨p,t,hp,lt,_,le,b,v,same,_⟩ := reset e extra h
    obtain ⟨k,j,w,i,hk,bound,eq,hw,succ,clock,bal,pos⟩ := ih p lt (same.symm ▸ h)
    have start := Nine.point_eq hn
    have small := Nine.point_eq hp
    have time := (restart (x := Nine.point n) (by omega) le b (by rw [v]; omega)).1
    refine ⟨k,j,w,t+i,hk, Nat.le_trans bound (Nat.le_of_lt lt), eq,hw,succ.trans same,?_,?_,?_⟩
    · rw [time,v,clock,Nat.add_assoc]
    · rw [excess_add,b,v,bal]; rfl
    · rw [show walk (t+i) (Nine.point n) = walk i (walk t (Nine.point n)) from orbit_add T _ _ _,v,pos]

/-- Every positive output has a canonical predecessor no larger than
the supplied source. -/
theorem predecessor {n : Nat} (h : 0 < step n) :
    ∃ k s u, 0 < k ∧ k ≤ n ∧ 3*k-1 = 4^s*u ∧ u%2 = 1 ∧ step k = step n := by
  obtain ⟨k,s,u,_,p,le,e,odd,same,_⟩ := canonical_suffix h
  exact ⟨k,s,u,p,le,e,odd,same⟩

end Collatz.Record
