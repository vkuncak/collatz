import Collatz.Sparse.Recurrence
import Collatz.Sparse.Time

/-!
# Waiting time for the nested and adaptive sets

Allow extra time to accumulate the odd steps needed by the backwards test. A
joint stop (`Sparse.JointStop`) is 1 or a member of $S$ whose index passes
both the requested depth $d$ and its adaptive test. For every $d\ge3$ and
positive start $x$ the delay to such a stop, counting from the **next**
shortcut step, is positive and at most

$$
60000000d+43000000000(\lfloor\log_2 x\rfloor+2)+1
$$

(`Sparse.joint_return`). The large coefficients come from uniform estimates.
The guarantee concerns waiting time and permits the new value to exceed $x$.
-/

namespace Collatz.Sparse

private theorem log_walk {x : Nat} (hx : 0 < x) (t : Nat) :
    (walk t x).log2 ≤ x.log2 + t := by
  have le : oddCount t x ≤ t := by
    clear hx
    induction t generalizing x with
    | zero => simp [oddCount]
    | succ t ih =>
      have := ih (x:=T x)
      rw [oddCount]
      omega
  have u : walk t x < 2^(x.log2+t+1) := by
    rw [show x.log2+t+1 = t+(x.log2+1) by omega,Nat.pow_add]
    exact Nat.lt_of_le_of_lt (walk_le_twos x t) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) le))
      (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide))))
  have lo := Nat.log2_self_le (Nat.ne_of_gt (walk_pos hx t))
  by_cases e : x.log2+t+1 ≤ (walk t x).log2
  · have := Nat.pow_le_pow_right (show 0 < 2 by decide) e
    omega
  · omega

/-- Terminal value or a genuine visit to both the fixed and adaptive sets. -/
def JointStop (d z : Nat) : Prop :=
  z = 1 ∨ (InS z ∧ Ad d (z/27) ∧ Adaptive (z/27))

private theorem after_first {y : Nat} (hy : InSix y) (d : Nat) (hd : 3 ≤ d) :
    ∃ t, t ≤ 60000000*d + 219000000*(y.log2+1) ∧ JointStop d (walk t y) := by
  have py : 0 < y := by unfold InSix at hy; omega
  let m := 317*(d+3*(y.log2+1))
  let a := 974*m+194638*(y.log2+1)
  obtain ⟨b,hb,hit⟩ := six_soon (walk_pos py a)
  have bits := log_walk py a
  unfold timeConst at hb
  have budget : a+b+105*16384 ≤ 60000000*d + 219000000*(y.log2+1) := by
    unfold a m at *
    omega
  rw [← show walk (a+b) y = walk b (walk a y) from orbit_add T a b y] at hit
  have basic := Nat.le_trans (Nat.le_add_right (a+b) (105*16384)) budget
  rcases hit with one | six
  · exact ⟨a+b,basic,Or.inl one⟩
  rcases score_or_hit py m (a+b) (Nat.le_add_right a b) with high | ⟨t,ht,e⟩
  · obtain ⟨t,ht,r,le⟩ := record_in_prefix six
    exact ⟨t,Nat.le_trans ht basic,Or.inr (joint_record hy r d hd (Int.le_trans high le))⟩
  · exact ⟨t,Nat.le_trans ht budget,Or.inl e⟩

/-- Uniform in d and x. The bound is linear in depth plus input bit length. -/
theorem joint_soon {x : Nat} (hx : 0 < x) (d : Nat) (hd : 3 ≤ d) :
    ∃ t, t ≤ 60000000*d + 43000000000*(x.log2+1) ∧ JointStop d (walk t x) := by
  obtain ⟨s,hs,h⟩ := six_soon hx
  unfold timeConst at hs
  rcases h with one | six
  · exact ⟨s,by omega,.inl one⟩
  obtain ⟨t,ht,e⟩ := after_first six d hd
  have b := log_walk hx s
  refine ⟨s+t,by omega,?_⟩
  rwa [walk,orbit_add]

/-- Strictly positive return. Starting one step later costs at most
one extra bit of input size. -/
theorem joint_return {x : Nat} (hx : 0 < x) (d : Nat) (hd : 3 ≤ d) :
    ∃ t, 0 < t ∧ t ≤ 60000000*d + 43000000000*(x.log2+2) + 1 ∧
      JointStop d (walk t x) := by
  obtain ⟨t,ht,e⟩ := joint_soon (T_pos hx) d hd
  have b : (T x).log2 ≤ x.log2 + 1 := log_walk hx 1
  exact ⟨t+1,by omega,by omega,e⟩

/-- The adaptive search alone needs only linearly many shortcut steps
in the bit length, even without assuming nonconvergence. -/
theorem adaptive_soon {x : Nat} (hx : 0 < x) :
    ∃ t, 0 < t ∧ t ≤ 87000000000*(x.log2+1) ∧
      (walk t x = 1 ∨ (InS (walk t x) ∧ Adaptive (walk t x / 27))) := by
  obtain ⟨t,ht,b,e⟩ := joint_return hx 3 (by decide)
  refine ⟨t,ht,Nat.le_trans b ?_,?_⟩
  · clear b e ht hx
    generalize x.log2 = k
    omega
  exact e.imp_right (fun h => ⟨h.1,h.2.2⟩)

end Collatz.Sparse
