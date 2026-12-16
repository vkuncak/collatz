import Collatz.StreamPrice

/-!
# Computing the increments

Let $H(t)$ be the largest $h$ with $3^h<2^t$ for $t>0$.
When we increase $t$ by one, $H$ can increase by at most
one. Keep the previous fraction $q/p$ until $H(t)/t$ is
strictly larger. Comparing the two cross products suffices.
This is a construction at circuit generation time. No large
powers remain in the circuit.
-/

namespace Collatz.Survival

def top : Nat → Nat
  | 0 => 0
  | t+1 => if 3^(top t+1)<2^(t+1) then top t+1 else top t

def price : Nat → Nat × Nat
  | 0 => (1,0)
  | t+1 =>
    let (p,q) := price t
    if q*(t+1)<p*top (t+1) then (t+1,top (t+1)) else (p,q)

def lastBit (k : Nat) := (3^top k).log2+1

variable {k p q i h : Nat}

theorem top_spec (pos : 0<k) : 3^top k<2^k ∧ 2^k≤3^(top k+1) := by
  cases k with
  | zero => omega
  | succ k =>
    clear pos
    induction k with
    | zero => decide
    | succ k ih =>
      rw [top]
      split
      · next up =>
        exact ⟨up,by rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 3 (top (k+1)+1)];omega⟩
      · next no =>
        exact ⟨Nat.lt_trans ih.1 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),
          Nat.le_of_not_gt no⟩

theorem lastBit_spec (pos : 0<k) : Date k (top k) (lastBit k) := by
  have nz : 3^top k≠0 := Nat.ne_zero_of_lt (Nat.pow_pos (by decide))
  exact ⟨(top_spec pos).1,(top_spec pos).2,Nat.log2_self_le nz,
    (Nat.log2_lt nz).mp (Nat.lt_succ_self _)⟩

theorem top_le (low : 3^h<2^k) : h≤top k := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (smaller low)
  exact Nat.le_of_not_gt fun gt => Nat.not_lt_of_ge
    (Nat.le_trans (top_spec pos).2 (Nat.pow_le_pow_right (by decide) gt)) low

theorem Optimum.better (best : Optimum k p q)
    (up : q*(k+1)<p*top (k+1)) (l : i≤k) (low : 3^h<2^i) :
    (k+1)*h<top (k+1)*i := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (smaller low)
  have z := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right (k+1) (best.largest _ _ l low))
    (show q*i*(k+1)<p*top (k+1)*i by
      rw [Nat.mul_right_comm q]
      exact Nat.mul_lt_mul_of_pos_right up pos)
  rw [Nat.mul_right_comm p h, Nat.mul_assoc,Nat.mul_assoc p (top _)] at z
  exact Nat.lt_of_mul_lt_mul_left z

theorem optimum (pos : 0<k) : Optimum k (price k).1 (price k).2 := by
  cases k with
  | zero => omega
  | succ k =>
    clear pos
    induction k with
    | zero =>
      change Optimum 1 1 0
      refine ⟨by decide,by decide,by decide,?_,?_⟩
      · intro i h l z; have := smaller z; omega
      · intro i h _ z _; have := smaller z; omega
    | succ k ih =>
      generalize e : price (k+1)=w at ih
      obtain ⟨p,q⟩ := w
      change Optimum (k+1) p q at ih
      rw [price,e]
      simp only
      split
      · next up =>
        refine ⟨Nat.succ_pos _,Nat.le_refl _,(top_spec (Nat.succ_pos _)).1,?_,?_⟩
        · intro i h l z
          rcases Nat.lt_or_eq_of_le l with le|rfl
          · exact Nat.le_of_lt (ih.better up (by omega) z)
          · rw [Nat.mul_comm]
            exact Nat.mul_le_mul_right _ (top_le z)
        · intro i h l z eq
          rcases Nat.lt_or_eq_of_le l with le|eq'
          · exact False.elim (Nat.ne_of_lt (ih.better up (by omega) z) eq)
          · omega
      · next no =>
        refine ⟨ih.pos,Nat.le_succ_of_le ih.time,ih.low,?_,?_⟩
        · intro i h l z
          rcases Nat.lt_or_eq_of_le l with le|eq
          · exact ih.largest _ _ (by omega) z
          · rw [eq] at z ⊢
            exact Nat.le_trans (Nat.mul_le_mul_left _ (top_le z)) (Nat.le_of_not_gt no)
        · intro i h l z eq
          rcases Nat.lt_or_eq_of_le l with le|eq'
          · exact ih.first _ _ (by omega) z eq
          · have := ih.time
            omega

end Collatz.Survival
