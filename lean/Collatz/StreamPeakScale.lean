import Collatz.StreamPeakBound

/-!
# Applying the same test at a second scale

Let $C\ge2$ be an integer. If every positive integer of at
most $n$ bits has a coefficient contraction by $Cn$, we may
put $L=Ck$. It suffices to repeat the test on the much smaller
numbers $3r<Ck$. Taking $m=\lfloor k/(2C)\rfloor$ is more
than enough once $k\ge16C^2$. Then $Ck<2^m$ and $J=Cm\le k/2$.

This coarse explicit cutoff lets us formalize the consequence
without a separate library for asymptotics. For any particular
band the two direct tests can be much sharper.
-/

namespace Collatz.Overshoot

open WordGrowth Coverage WordComparison

def ByBits (C : Nat) := ∀ n x, 0<x → x<2^n → Contracts (C*n) x

variable {C m k d L t : Nat}

theorem cubic (high : 16≤m) : m^3≤2^m := by
  induction high with
  | refl => decide
  | @step n h ih =>
    change 16≤n at h
    have t := Nat.pow_le_pow_left (show 4*n.succ≤5*n by omega) 3
    rw [Nat.mul_pow,Nat.mul_pow] at t
    rw [Nat.pow_succ 2 n]
    omega

theorem scales (two : 2≤C) (large : 16*C^2≤k) :
    ∃ m, 0<m ∧ C*k<2^m ∧ 2*(C*m)≤k := by
  let m := k/(2*C)
  have pos : 0<2*C := by omega
  have lo : 8*C≤m := by
    rw [show m=k/(2*C) from rfl,Nat.le_div_iff_mul_le pos]
    rw [Nat.mul_mul_mul_comm]
    simpa only [Nat.pow_two] using large
  have hi : 2*(C*m)≤k := by
    rw [← Nat.mul_assoc,Nat.mul_comm]
    exact Nat.div_mul_le_self k _
  refine ⟨m,by omega,?_,hi⟩
  have bound : k<m*m := by
    calc
      k < 2*C*(m+1) := Nat.lt_mul_div_succ k pos
      _ ≤ 2*C*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*C*2)*m := (Nat.mul_assoc ..).symm
      _ ≤ m*m := Nat.mul_le_mul_right _ (by omega)
  have p : 0<C := by omega
  calc
    C*k < C*(m*m) := Nat.mul_lt_mul_of_pos_left bound p
    _ ≤ m*(m*m) := Nat.mul_le_mul_right _ (by omega)
    _ = m^3 := by rw [Nat.pow_succ',Nat.pow_two]
    _ ≤ 2^m := cubic (by omega)

theorem tests (byBits : ByBits C) (two : 2≤C) (large : 16*C^2≤k) :
    ∃ J, J<k ∧ C*k+J≤3*2^(k-J) ∧ Small (C*k) J ∧ Band k (C*k) := by
  obtain ⟨m,p,x,l⟩ := scales two large
  have cm := Nat.le_mul_of_pos_left m (show 0<C by omega)
  have cmp := Nat.pow_le_pow_right (by decide : 0<2) (show m≤k-C*m by omega)
  have ck := Nat.le_mul_of_pos_left k (show 0<C by omega)
  refine ⟨C*m,by omega,by omega,?_,?_⟩
  · intro r fit
    rcases Nat.eq_zero_or_pos r with rfl|pos
    · exact ⟨1,by omega,by decide⟩
    exact byBits m r pos (by omega)
  · intro a fit
    exact byBits k a (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) fit.1) fit.2

theorem linear (byBits : ByBits C) (two : 2≤C) (large : 16*C^2≤k) :
    Final k (C*k-1) := by
  have := Nat.pow_le_pow_left two 2
  have := Nat.mul_le_mul_right k two
  obtain ⟨J,short,room,small,all⟩ := tests byBits two large
  exact final (by omega) (by omega) short room small all

/-!
# Returning to the growth bound

The largest value at any time is now bounded by the elementary
growth envelope at the last possible record time. Thus for a
fixed $C$, the all-time peak is bounded by a fixed power of the
starting size. Only the implication is proved. The existence
of the separator remains open.
-/

theorem envelope (hk : 0<k) (le : t≤d) :
    2^d*(M k t+1)≤3^d*2^k := by
  obtain ⟨x,size,e⟩ := (maximum hk t).1
  rw [e]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^t),Nat.mul_assoc,
    Nat.mul_comm (3^t),Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    (Nat.le_trans (PeakTail.envelope x t) (Nat.mul_le_mul_left _ size.2))

theorem height (hk : 0<k) (bound : Final k d) (t : Nat) :
    2^d*(M k t+1)≤3^d*2^k := by
  have hit := (running_spec hk (t+d)).2 t (by omega)
  rw [bound _ (by omega)] at hit
  obtain ⟨i,le,peak⟩ := (running_spec hk d).1
  rw [peak] at hit
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hit)) (envelope hk le)

theorem grammar_height (g : Separation.HasGrammar) :
    ∃ C, 2≤C ∧ ∀ k, 16*C^2≤k → Final k (C*k-1) ∧
      ∀ t, 2^(C*k-1)*(M k t+1)≤3^(C*k-1)*2^k := by
  obtain ⟨b,early⟩ := Separation.grammar_iff.mp g
  have byBits : ByBits (b+2) := by
    intro n x p l
    obtain ⟨i,le,e⟩ := early n x p l
    exact ⟨i,Nat.le_trans le (Nat.mul_le_mul_right n (by omega)),e⟩
  refine ⟨b+2,by omega,?_⟩
  intro k large
  have val := linear byBits (by omega) large
  have := Nat.pow_le_pow_left (show 2≤b+2 by omega) 2
  exact ⟨val,height (by omega) val⟩

end Collatz.Overshoot
