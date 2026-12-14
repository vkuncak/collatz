module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Ring

/-!
# A finite recurrence and its interpolation polynomial

After e forward differences an extra step may have the effect
of replacing a count by another count. If this replacement
stabilizes after L steps then the next difference eventually
vanishes. We also record the resulting interpolation formula.
-/

@[expose] public section

namespace CollatzAnalysis.Collisions

open Finset
noncomputable section

def diff (e : ℕ) (f : ℕ → ℚ) := (fwdDiff 1)^[e] f

theorem diff_zero (f : ℕ → ℚ) : diff 0 f=f := rfl

theorem diff_step (e : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    diff (e+1) f n=diff e f (n+1)-diff e f n := by
  rw [diff,Function.iterate_succ_apply']
  rfl

theorem shift_add {f g h : ℕ → ℚ} (p : ∀ n, f (n+1)=g (n+1)+h n) (e n : ℕ) :
    diff e f (n+1)=diff e g (n+1)+diff e h n := by
  induction e generalizing n with
  | zero => exact p n
  | succ e ih =>
    rw [diff_step,diff_step,diff_step,ih n,ih (n+1)]
    ring

theorem propagate (e N L : ℕ) (f : ℕ → ℕ → ℚ)
    (stable : f (L+1)=f L)
    (shift : ∀ k n, N≤n → diff e (f k) (n+1) = diff e (f (k+1)) n)
    {n : ℕ} (p : N+L ≤ n) : diff (e+1) (f 0) n = 0 := by
  have steps (l k r : ℕ) (hr : N≤r) :
      diff e (f k) (r+l) = diff e (f (k+l)) r := by
    induction l generalizing k with
    | zero => rfl
    | succ l ih =>
      rw [← Nat.add_assoc,shift k (r+l) (by omega),ih,show k+1+l=k+(l+1) by omega]
  obtain ⟨r,hr,rfl⟩ : ∃ r, N≤r ∧ n=r+L := ⟨n-L,by omega,by omega⟩
  rw [diff_step,show r+L+1=r+1+L by omega,steps L 0 _ (by omega),steps L 0 _ hr,
    Nat.zero_add,shift L r hr,stable,sub_self]

theorem higher_zero {f : ℕ → ℚ} {d N : ℕ}
    (p : ∀ n, N≤n → diff (d+1) f n=0)
    {k n : ℕ} (hk : d<k) (hn : N≤n) : diff k f n=0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases e : k=d
    · subst k; exact p n hn
    rw [diff_step,ih (by omega) (by omega),ih (by omega) hn,sub_zero]

theorem interpolate {f : ℕ → ℚ} {d N : ℕ}
    (p : ∀ n, N≤n → diff (d+1) f n=0) (x : ℕ) :
    f (N+x) = ∑ i ∈ range (d+1), (x.choose i:ℚ)*diff i f N := by
  have r := shift_eq_sum_fwdDiff_iter (1:ℕ) f x N
  simp only [nsmul_eq_mul,mul_one,Nat.cast_id] at r
  change f (N+x)=∑ i ∈ range (x+1), (x.choose i:ℚ)*diff i f N at r
  rw [r]
  rcases le_total x d with le|le
  · apply sum_subset (range_mono (Nat.succ_le_succ le))
    intro i _ h
    rw [mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (by omega : x < i),Nat.cast_zero,zero_mul]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ le))
    intro i _ h
    rw [mem_range] at h
    rw [higher_zero p (by omega : d < i) (le_refl N),mul_zero]

def formula (d N : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (d+1), descPochhammer ℚ i *
    Polynomial.C (diff i f N / i.factorial)

theorem formula_degree (d N : ℕ) (f : ℕ → ℚ) :
    (formula d N f).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply (Polynomial.natDegree_mul_C_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem formula_eval {f : ℕ → ℚ} {d N : ℕ}
    (p : ∀ n, N≤n → diff (d+1) f n=0) (x : ℕ) :
    (formula d N f).eval (x:ℚ) = f (N+x) := by
  rw [interpolate p x,formula,Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_choose_eq_descPochhammer_div]
  ring

end

end CollatzAnalysis.Collisions
