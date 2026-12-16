import Collatz.StreamLastDate

/-!
# Why one more bit cannot be discarded

Suppose the $d$-bit prefix has survived with $h$ rises,
but $3^h<2^k$. Then $d<s$. Let $n=s-d-1$.
We can arrange exactly $H-h$ rises first and then falls,
ending one step before $s$. Every comparison so far passes.
The last parity decides the answer. With a fall, $H$ rises
are too few at time $s$. With a rise, $H+1$ suffice all the
way through $k$.

Adding an odd multiple of $2^n$ to the current integer
flips this last parity alone. Hence such a shift cannot
preserve all answers. As in [Chapter 70](Chapter70.html),
any period other than a multiple of $2^{n+1}$ could be
doubled until it gave just such a shift.
-/

namespace Collatz.Survival

variable {d h k H s n z t : Nat}

def Period (r d h t : Nat) := ∀ z, Safe r d h z ↔ Safe r d h (z+t)

theorem double (p : Period n d h t) (j : Nat) : Period n d h (2^j*t) := by
  induction j with
  | zero => simpa using p
  | succ j ih =>
    intro x
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.two_mul,← Nat.add_assoc]
    exact (ih x).trans (ih _)

theorem before (a : Date k H s) (ok : Good d h) (wait : ¬Good k h) :
    h≤H ∧ d<s := by
  have u : h≤H := Nat.le_of_not_gt fun gt =>
    wait (Nat.le_trans a.high (Nat.pow_le_pow_right (by decide) gt))
  exact ⟨u,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt ok (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) u) a.stop))⟩

theorem prepare (a : Date k H (d+n+1)) (ok : Good d h) (wait : ¬Good k h) :
    ∃ z, Safe n d h z ∧ h+oddCount n z=H := by
  have l := (before a ok wait).1
  have enough : H-h≤n := by
    apply Nat.le_of_not_gt
    intro bad
    have b := Nat.pow_le_pow_right (by decide : 0<3) (show h+(n+1)≤H by omega)
    have next := Nat.mul_le_mul ok (Nat.pow_le_pow_left (by decide : 2≤3) (n+1))
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.add_assoc] at next
    exact Nat.not_lt_of_ge (Nat.le_trans next b) a.stop
  obtain ⟨z,_,_,f⟩ := DropScan.extend 0 0 n (H-h) 0
  simp only [Nat.zero_add,oddCount] at f
  refine ⟨z,?_,by rw [f _ (Nat.le_refl _),Nat.min_eq_right enough];omega⟩
  intro i le
  rw [f _ le]
  rcases Nat.le_total i (H-h) with u|u
  · rw [Nat.min_eq_left u]
    unfold Good
    rw [Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul ok (Nat.pow_le_pow_left (by decide) _)
  rw [Nat.min_eq_right u,Nat.add_sub_of_le l]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a.start

theorem last (a : Date k H (d+n+1)) (pass : Safe n d h z)
    (ready : h+oddCount n z=H) : Safe (n+1) d h z ↔ walk n z%2=1 := by
  have d' := a.dates
  have hit : Good (d+(n+1)) (h+oddCount (n+1) z) ↔ walk n z%2=1 := by
    rw [oddCount_add,show oddCount 1 (walk n z)=walk n z%2 from rfl,← Nat.add_assoc h,ready,
      ← Nat.add_assoc d]
    rcases Nat.mod_two_eq_zero_or_one (walk n z) with e|e
    · simp [e,Good,Nat.not_le_of_gt a.stop]
    · have hi := Nat.le_trans (Nat.pow_le_pow_right (by decide) d'.2.1) a.high
      simp [e,Good,hi]
  constructor
  · exact fun yes => hit.mp (yes _ (Nat.le_refl _))
  · intro bit i l
    rcases Nat.lt_or_eq_of_le l with u|rfl
    · exact pass _ (by omega)
    exact hit.mpr bit

theorem flip (a : Date k H (d+n+1)) (ok : Good d h) (wait : ¬Good k h)
    {v : Nat} (odd : v%2=1) : ¬Period (n+1) d h (2^n*v) := by
  obtain ⟨x,p,e⟩ := prepare a ok wait
  have q : Safe n d h (x+2^n*v) := (low (x:=x) (by rw [Nat.add_mul_mod_self_left])).mp p
  have f : h+oddCount n (x+2^n*v)=H := by rwa [(walk_lift n x v).2]
  have bit : (3^oddCount n x*v)%2=1 := by rw [Nat.mul_mod,WordGrowth.odd_three_pow,odd]
  intro same
  have iff := same x
  rw [last a p e,last a q f,(walk_lift n x v).1] at iff
  omega

theorem minimal (a : Date k H s) (ok : Good d h) (wait : ¬Good k h)
    (p : Period (s-d) d h t) : 2^(s-d) ∣ t := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (before a ok wait).2
  rw [show s=d+n+1 by omega] at a
  rw [show s-d=n+1 by omega] at p ⊢
  apply Classical.byContradiction
  intro no
  obtain ⟨j,v,odd,w⟩ := Bands.near_half no
  have u := double p j
  rw [w] at u
  exact flip a ok wait odd u

end Collatz.Survival
