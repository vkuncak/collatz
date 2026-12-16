import Collatz.StreamTicket

/-!
# Issuing the certificate at the first loss

Suppose no earlier prefix has lost its ordinary comparison.
Then the [prefix cost](Chapter25.html) bounds the additive
error at this date by $d/3$ in units of the original start.
Any rival with at least our multiplier therefore has
$v\le x+d/3$. If its multiplier is strictly larger, the
saving $P-D$ on just one copy exceeds that amount by the
margin theorem. In the tie case it already starts lower.

If an earlier prefix lost, use its certificate and follow
the common path for one more step. Both increments double.
This gives a certificate at the requested date itself, even
if an earlier instruction would already suffice.
-/

namespace Collatz.Credit

open Multiplier

variable {s d c v x r : Nat}

theorem base_cost (prior : ∀ i<d, ¬Loss x i) (e : walk s v=walk d x)
    (w : Wins v s x d) : 3*v≤3*x+d := by
  have cmp : 3^oddCount d x*2^s≤3^oddCount s v*2^d := by unfold Wins Prefer at w;omega
  have l := TwoSided.backward s v
  rw [e] at l
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=oddCount d x)) (Nat.two_pow_pos s))
  calc
    _ ≤ 3^oddCount s v*2^d*(3*v) := Nat.mul_le_mul_right _ cmp
    _ = 3*2^d*(3^oddCount s v*v) := by ac_rfl
    _ ≤ 3*2^d*(2^s*walk d x) := Nat.mul_le_mul_left _ l
    _ = 2^s*(3*(2^d*walk d x)) := by ac_rfl
    _ ≤ 2^s*(3^oddCount d x*(3*x+oddCount d x)) := Nat.mul_le_mul_left _ (prefix_cost prior)
    _ = 3^oddCount d x*2^s*(3*x+oddCount d x) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by have := WordGrowth.split_count d x;omega)

theorem Ticket.next (t : Ticket d c r x s v) : Ticket (d+1) c r x (s+1) v := by
  obtain ⟨l,p,e,w,a⟩ := t
  have i := extend_order p w a (show 0<2 by decide)
  refine ⟨by omega,?_,?_,w.extend e 1,?_⟩
  · rw [oddCount_add,oddCount_add,e]
    omega
  · simp only [walk,orbit_add] at e ⊢
    rw [e]
  have h : shift (d+1) r x (s+1) v=shift d r x s v*2 := by
    rw [shift,shift,oddCount_add,oddCount_add,e,Nat.pow_succ]
    rw [show oddCount d x+oddCount 1 (walk d x)+r-(oddCount s v+oddCount 1 (walk d x))=
      oddCount d x+r-oddCount s v by omega]
    ac_rfl
  rw [h,show stride (d+1) r=stride d r*2 from by
    rw [stride,stride,Nat.pow_succ];ac_rfl]
  exact i

theorem issue (gap : PowerGap.Separation) (l : Matched c r) (a : byTime d c x) :
    ∃ s v, Ticket d c r x s v := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases p : ∀ i<d, ¬Loss x i
    · obtain ⟨v,s,b,q,e,w⟩ := (time_cap l d x).mp a
      refine ⟨s,v,b,q,e,w,?_⟩
      rcases (increment_order q).mp w with f|f
      · have := base_cost p e w
        have k := margin gap f
        change d<3*(stride d r-shift d r x s v) at k
        omega
      omega
    cases d with
    | zero => exact False.elim (p fun _ h => False.elim (Nat.not_lt_zero _ h))
    | succ d =>
      have f : Loss x d := Classical.byContradiction fun win =>
        p fun i b => no_loss_prefix win (by omega)
      obtain ⟨v,s,b,_,e,w⟩ := f
      obtain ⟨i,u,t⟩ := ih d (Nat.lt_succ_self d) ⟨v,s,by omega,e,w⟩
      exact ⟨_,_,t.next⟩

end Collatz.Credit
