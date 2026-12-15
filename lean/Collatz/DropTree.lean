import Collatz.DropBlocks

/-!
# Why no starting row can disappear

At a node with $k$ splits left, let $f$ be the remaining
time budget for jumps. The invariant (`DropScan.TailSafe`)
has two alternatives. Either we find a drop within $k+f$
and certify strict height bounds from step $k$ until that
drop, or the detailed scan has certified the full row.
A drop before step $k$ makes the first requirement on
heights empty.

To put the two children together we need the actual
Collatz step on each half of the progression (`Prefix.push`).
The argument follows the split of $m$ into $2q$ or $2q+1$.
At the root (`DropScan.check_sound`) we supply the early
height bound and the time budget $k+bw\le D$, where $b$
is the permitted number of jumps of length $w$.
-/

namespace Collatz.DropScan

variable {p : Target} {x d y s k l w b c r f : Nat}

def TailSafe (p : Target) (x y k f : Nat) : Prop :=
  Until x y (k+f) (fun i z => k ≤ i → z < p.high) ∨ Safe p x

theorem split_step (h : TailSafe p x (T y) k f) :
    TailSafe p x y (k+1) f := by
  rcases h with h | h
  · left
    rw [show k+1+f = 1+(k+f) by omega]
    apply prepend (w:=1)
    · intro i l g; omega
    obtain ⟨j,a,u,g⟩ := h
    exact ⟨j,a,u,fun i l m => g i l (by omega)⟩
  · exact Or.inr h

theorem batch_sound (ok : batch p (make w p.high) b x d y s c = true)
    (m : Nat) (lt : m < c) :
    TailSafe p (x+d*m) (y+s*m) 0 (b*w) := by
  induction c with
  | zero => omega
  | succ c ih =>
    rw [batch,Bool.and_eq_true,Bool.or_eq_true] at ok
    by_cases same : m = c
    · subst m
      rcases ok.1 with h | h
      · left
        rw [Nat.zero_add]
        obtain ⟨j,a,u,g⟩ := hops_sound h
        exact ⟨j,a,u,fun i l _ => g i l⟩
      · right
        unfold Safe
        simpa only [Nat.zero_add] using detailed_sound h
    exact ih ok.2 (by omega)

theorem split_sound (ok : splitRows p (make w p.high) b c k x d y s = true)
    (m : Nat) (lt : m < 2^k*c) :
    TailSafe p (x+d*m) (y+s*m) k (b*w) := by
  induction k generalizing x d y s m with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at lt
    rw [splitRows] at ok
    exact batch_sound ok m lt
  | succ k ih =>
    rw [splitRows,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
        Bool.and_eq_true] at ok
    rcases ok with ⟨h,l⟩ | ⟨even,odd⟩
    · exact Or.inl (done (Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right _ l)))
    rw [Nat.pow_succ',Nat.mul_assoc] at lt
    have q : m/2 < 2^k*c := by omega
    apply split_step
    rcases (show m%2=0 ∨ m%2=1 by omega) with h | h
    · have e (a b : Nat) : a + b*m = a + 2*b*(m/2) := by
        conv => lhs; rw [show m = 2*(m/2) by omega,Nat.mul_left_comm b 2,
          ← Nat.mul_assoc 2 b]
      rw [e x d,e y s,Prefix.push]
      exact ih even _ q
    · have e (a b : Nat) : a+b*m = a+b+2*b*(m/2) := by
        conv => lhs; rw [show m = 1+2*(m/2) by omega,Nat.mul_add,Nat.mul_one,
          Nat.mul_left_comm b 2,← Nat.mul_assoc 2 b]
        omega
      rw [e x d,e y s,Prefix.push]
      exact ih odd _ q

theorem check_sound (ok : check p k l w b = true) (time : k+b*w ≤ p.limit)
    (height : 3^k*(2^(k+l)+1) ≤ 2^k*p.high) (hx : 1 < x) (size : x ≤ 2^(k+l)) :
    Safe p x := by
  have g := split_sound ok (x-2) (by rw [← Nat.pow_add];omega)
  rw [show 2+1*(x-2)=x by omega] at g
  rcases g with ⟨j,a,u,h⟩ | h
  · refine ⟨j,Nat.le_trans a time,u,fun i l => Or.inl ?_⟩
    by_cases e : k ≤ i
    · exact h i l e
    exact block_guard
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ size)) height) (by omega)
  · exact h

end Collatz.DropScan
