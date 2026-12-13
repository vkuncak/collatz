import Collatz.OddSource

/-!
# The image of the one-class replacement

Restrict the source to $128m+83$. A target $f$ occurs exactly when
$f\not\equiv1\bmod3$ (`ClassImage.image_iff`). In that case the parameter $m$
is unique. The inverse (`ClassImage.inverse`) recovers $m$ after applying $F$,
proving uniqueness, and applying $F$ to the reconstructed source recovers $f$,
proving existence in the stated range.

## Exercise 6.1

**Statement.** Which of 6 and 7 has a preimage in this progression?
Does the excluded value have any odd preimage at all?

<details class="proof" markdown="1">
<summary>Solution</summary>

Six leaves remainder 0 and has a unique source in this progression.
Seven leaves remainder 1, so it has none there. The odd right inverse
still supplies an odd source for 7 somewhere else.

</details>

On indices 128m+83 the first-return map has an arithmetic inverse.
For t = 4f+3, strip factors of 3, replacing each by a factor of 2.
If the result is 1 modulo 3, remove one of the new factors of 2.
For a target in the image this recovers 3m+2.
-/

namespace Collatz.ClassImage

private def strip (t : Nat) : Nat :=
  if 0 < t ∧ t % 3 = 0 then strip (2*(t/3)) else t
termination_by t
decreasing_by omega

/-- Recover the parameter m of the source index 128m+83. -/
def inverse (f : Nat) : Nat :=
  let r := strip (4*f+3)
  (if r%3 = 2 then r else r/2) / 3

private theorem unit {p : Nat} (h : p%3 ≠ 0) : strip p = p := by
  rw [strip]
  split <;> omega

private theorem twice (p : Nat) : strip (2*p) = 2*strip p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rw [strip.eq_def (2*p), strip.eq_def p]
    split
    · rename_i h
      rw [ite_eq_left (by omega), show 2*p/3 = 2*(p/3) by omega]
      exact ih (2*(p/3)) (by omega)
    · rw [ite_eq_right (by omega)]

private theorem triple {p : Nat} (h : 0 < p) : strip (3*p) = 2*strip p := by
  rw [strip, ite_eq_left (by omega), show 3*p/3 = p by omega, twice]

-- Shift a point in residue 26 by one, then divide by 27.
private def code (p : Nat) : Nat := 4*(entry (27*p-1)/27)+3

private theorem transfer {p : Nat} (h : 0 < p) : code (2*p) = code (3*p) := by
  have ht : T (27*(2*p)-1) = 27*(3*p)-1 := by unfold T; split <;> omega
  unfold code
  rw [entry_step (x := 27*(2*p)-1) (by omega) (by unfold InS; omega), ht]

private theorem exit {p : Nat} (h : p%2 = 1) : code p = p ∨ code p = 3*p := by
  let n := 27*p-1
  have t : T n = n/2 := by unfold n T; split <;> omega
  have stop : InS (T (n/2)) := by unfold n InS T; split <;> omega
  change 4*(entry n/27)+3 = _ ∨ 4*(entry n/27)+3 = _
  rw [entry_step (x := n) (by unfold n; omega) (by unfold InS n; omega), t,
      entry_step (x := n/2) (by unfold n; omega) (by unfold InS n; omega), entry_inS stop]
  unfold n T
  split <;> omega

private theorem strip_spec {t : Nat} (h : 0 < t) :
    (strip t)%3 ≠ 0 ∧ code (strip t) = code t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [strip]
    split
    · obtain ⟨a,b⟩ := ih (2*(t/3)) (by omega) (by omega)
      exact ⟨a, b.trans ((transfer (p := t/3) (by omega)).trans
        (congrArg code (by omega)))⟩
    · exact ⟨by omega,rfl⟩

private theorem forward (p : Nat) (h : 0 < p) :
    (code p%3 = 0 ∨ code p = p) ∧
    (strip (code p) = strip p ∨ strip (code p) = 2*strip p) := by
  by_cases odd : p%2 = 1
  · rcases exit odd with he | he
    · rw [he]; exact ⟨.inr rfl, .inl rfl⟩
    · rw [he, triple h]; exact ⟨.inl (by omega), .inr rfl⟩
  · have hp : 0 < p/2 := by omega
    have hc : code p = code (3*(p/2)) :=
      (congrArg code (show p = 2*(p/2) by omega)).trans (transfer hp)
    have hs : strip (3*(p/2)) = strip p := by
      rw [triple hp, ← twice, show 2*(p/2) = p by omega]
    obtain ⟨a,b⟩ := forward (3*(p/2)) (by omega)
    rw [hs] at b
    rw [hc]
    exact ⟨.inl (by omega), b⟩
termination_by rank (27*p-1)
decreasing_by
  rw [show 27*(3*(p/2))-1 = T (27*p-1) by unfold T; split <;> omega]
  exact rank_drop (by omega) (by omega) (by unfold InS; omega)

private theorem formula (m : Nat) :
    code (3*m+2) = 4*indexStep (128*m+83)+3 := by
  let v := 27*(3*m+2)-1
  have e : point (128*m+83) = OddSource.short v := by
    unfold point OddSource.short v
    omega
  have h := (OddSource.short_spec (v := v) (by unfold v; omega)).2.2.2
  rw [indexStep, e, h]
  rfl

theorem left (m : Nat) : inverse (indexStep (128*m+83)) = m := by
  have h := (forward (3*m+2) (by omega)).2
  rw [unit (p := 3*m+2) (by omega)] at h
  unfold inverse
  rw [← formula]
  dsimp only
  split <;> omega

theorem avoids (m : Nat) : indexStep (128*m+83) % 3 ≠ 1 := by
  have h := (forward (3*m+2) (by omega)).1
  rw [formula] at h
  omega

theorem right {f : Nat} (hf : f%3 ≠ 1) : indexStep (128*inverse f+83) = f := by
  let t := 4*f+3
  have ht : t = 4*f+3 := rfl
  have mod4 (u : Nat) : code u%4 = 3 := by unfold code; omega
  have hc : code (3*inverse f+2) = t := by
    obtain ⟨hu,he⟩ := strip_spec (t := t) (by omega)
    change code (3*((if strip t%3 = 2 then strip t else strip t/2)/3)+2) = t
    split
    · rw [show 3*(strip t/3)+2 = strip t by omega, he]
      have := mod4 t
      have := exit (p := t) (by omega)
      omega
    · rename_i hr
      have hd : t%3 = 0 := by
        by_cases hd : t%3 = 0
        · exact hd
        rw [unit hd] at hr
        omega
      let p := t/3
      have hp : t = 3*p := by unfold p; omega
      have hs : strip t = 2*strip p := by rw [hp, triple (by omega)]
      have ep := (strip_spec (t := p) (by omega)).2
      rw [show 3*(strip t/2/3)+2 = strip p by omega, ep]
      have := mod4 p
      have := exit (p := p) (by omega)
      omega
  rw [formula] at hc
  omega

theorem injective {a b : Nat} (h : indexStep (128*a+83) = indexStep (128*b+83)) :
    a = b := by
  simpa only [left] using congrArg inverse h

theorem image_iff (f : Nat) : (∃ m, indexStep (128*m+83) = f) ↔ f%3 ≠ 1 := by
  constructor
  · rintro ⟨m,rfl⟩
    exact avoids m
  · exact fun hf => ⟨inverse f,right hf⟩

end Collatz.ClassImage
