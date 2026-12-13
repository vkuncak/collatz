import Collatz.Basic

/-!
# The signed orbit before a merger

Immediately before two distinct inputs merge they take different branches. If
the even input is $a$ and the odd one is $b$, equality of outputs gives
$a=3b+1$. Suppose that before this split, the paths from $A$ and $B$ shared
$L+1$ parity bits (`Premerge.Merger`).

One can describe all such pairs using a negative auxiliary start $q$ and a
positive integer $r$. They have $A=q+3\cdot2^L r$ and $B=q+2^L r$. The signed
shortcut walk (`Premerge.signedWalk`) from $q$ reaches $-1$ at time $L$, and
$3^h r\equiv3\bmod4$ for its odd count $h$ through those steps. Conversely
these conditions suffice (`Premerge.classification`). The negative number
describes a relation between two positive paths.
-/

namespace Collatz.Premerge

/-- Apply the shortcut to an integer of either sign. The odd numerator is always even. -/
def signedStep (z : Int) : Int := if z%2 = 0 then z/2 else (3*z+1)/2

/-- Take exactly the indicated number of steps on the signed auxiliary orbit. -/
def signedWalk : Nat → Int → Int
  | 0, z => z
  | i+1, z => signedStep (signedWalk i z)

/-- The signed difference $3B-A$. Immediately before two branches meet, with $A$
even and $B$ odd, this is $-1$. -/
def defect (a b : Nat) : Int := 3*(b : Int) - a

/-- The positive trajectories from $A$ and $B$ take the same branches for their first $t$ steps. -/
def Common (t A B : Nat) : Prop :=
  ∀ i, i < t → walk i A % 2 = walk i B % 2

/-- The signed orbit from $q$ agrees in its first $t$ parities with the positive orbit from $B$. -/
def Matches (t : Nat) (q : Int) (B : Nat) : Prop :=
  ∀ i, i < t → signedWalk i q % 2 = (walk i B : Int) % 2

/-- The common bits occupy positions 0 through L, inclusive. -/
structure Merger (A B L : Nat) : Prop where
  common : Common (L+1) A B
  even : walk (L+1) A % 2 = 0
  odd : walk (L+1) B % 2 = 1
  meet : walk (L+2) A = walk (L+2) B

private theorem next (i x : Nat) : walk (i+1) x = T (walk i x) :=
  orbit_succ T i x

/-- Having another common bit is exactly what forces the signed
parity at the current position. -/
private theorem transition {a b : Nat} {q : Int} (eq : defect a b = 2*q) :
    a%2 = b%2 ∧ (T a%2 = T b%2 ↔ q%2 = (b : Int)%2) ∧
    (q%2 = (b : Int)%2 → defect (T a) (T b) = 2*signedStep q) := by
  unfold defect at *
  unfold T signedStep
  by_cases ev : b%2 = 0
  · rw [ite_eq_left ev,ite_eq_left (show a%2 = 0 by omega)]
    split <;> omega
  · rw [ite_eq_right ev,ite_eq_right (show a%2 ≠ 0 by omega)]
    split <;> omega

/-- Either a common physical prefix or a matching signed prefix determines
the evolution of the difference. -/
theorem track {A B L : Nat} {q : Int} (start : defect A B = 2*q)
    (bits : Common (L+1) A B ∨ Matches L q B) :
    Common (L+1) A B ∧ Matches L q B ∧
    ∀ i, i ≤ L → defect (walk i A) (walk i B) = 2*signedWalk i q := by
  have agree (i : Nat) (lt : i < L) (eq : defect (walk i A) (walk i B) = 2*signedWalk i q) :
      signedWalk i q % 2 = (walk i B : Int) % 2 := by
    rcases bits with c | m
    · apply (transition eq).2.1.mp
      have := c (i+1) (Nat.succ_lt_succ lt)
      rw [next,next] at this
      exact this
    · exact m i lt
  have state (i : Nat) (le : i ≤ L) : defect (walk i A) (walk i B) = 2*signedWalk i q := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have e := ih (by omega)
      rw [next,next,signedWalk]
      exact (transition e).2.2 (agree i le e)
  exact ⟨fun i hi => (transition (state i (by omega))).1,
    fun i hi => agree i hi (state i (by omega)),state⟩

private theorem differing (a b : Nat) :
    (a%2 = 0 ∧ b%2 = 1 ∧ T a = T b) ↔ a = 3*b+1 ∧ b%2 = 1 := by
  unfold T
  split <;> split <;> omega

theorem merger_iff (A B L : Nat) :
    Merger A B L ↔ Common (L+1) A B ∧
      walk (L+1) A = 3*walk (L+1) B+1 ∧ walk (L+1) B%2 = 1 := by
  rw [← differing,← next,← next]
  exact ⟨fun h => ⟨h.common,h.even,h.odd,h.meet⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

private theorem last_bit {a b : Nat} (eq : a%2 = b%2) :
    (T a = 3*T b+1 ∧ T b%2 = 1) ↔ defect a b = -2 ∧ b%4 = 2 := by
  unfold T defect
  split <;> split <;> omega

/-- Exact signed criterion in both directions. -/
theorem signed_iff {A B L : Nat} {q : Int} (start : defect A B = 2*q) :
    Merger A B L ↔ Matches L q B ∧ signedWalk L q = -1 ∧ walk L B%4 = 2 := by
  rw [merger_iff,next,next]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨_,m,d⟩ := track start (.inl c)
    obtain ⟨e,b⟩ := (last_bit (c L (Nat.lt_succ_self _))).mp h
    rw [d L (Nat.le_refl _)] at e
    exact ⟨m,by omega,b⟩
  · rintro ⟨m,last,b⟩
    obtain ⟨c,_,d⟩ := track start (.inr m)
    exact ⟨c,(last_bit (c L (Nat.lt_succ_self _))).mpr
      ⟨by rw [d L (Nat.le_refl _),last]; decide,b⟩⟩

private theorem negative {q : Int} {L : Nat} (h : signedWalk L q < 0)
    (i : Nat) (hi : i ≤ L) : signedWalk i q < 0 := by
  induction hi with
  | refl => exact h
  | step _ ih =>
    apply ih
    rw [signedWalk,signedStep] at h
    split at h <;> omega

theorem Merger.exact_half {A B L : Nat} (h : Merger A B L) :
    defect A B = 2*(defect A B/2) := by
  have e : A%2 = B%2 := h.common 0 (Nat.succ_pos _)
  unfold defect
  omega

/-- Before the last common bit, the signed orbit is genuine and stays
strictly negative. In particular A is strictly greater than 3B. -/
theorem Merger.signed {A B L : Nat} (h : Merger A B L) :
    let q := defect A B/2
    Matches L q B ∧ signedWalk L q = -1 ∧ 3*B < A ∧
    ∀ i, i ≤ L → defect (walk i A) (walk i B) = 2*signedWalk i q ∧ signedWalk i q < 0 := by
  obtain ⟨m,e,_⟩ := (signed_iff h.exact_half).mp h
  have d := (track h.exact_half (.inl h.common)).2.2
  have neg := negative (show signedWalk L (defect A B/2) < 0 by omega)
  have start : defect A B/2 < 0 := neg 0 (Nat.zero_le _)
  exact ⟨m,e,by unfold defect at start; omega,fun i hi => ⟨d i hi,neg i hi⟩⟩

/-- The forced final even bit differs from the bit of −1. The true
signed orbit would stay at −1 while the unhalved defect goes to −1. -/
theorem Merger.last {A B L : Nat} (h : Merger A B L) :
    walk L A%2 = 0 ∧ walk L B%4 = 2 ∧
    defect (walk L A) (walk L B) = -2 ∧ defect (walk (L+1) A) (walk (L+1) B) = -1 ∧
    signedWalk L (defect A B/2)%2 = 1 ∧ signedWalk (L+1) (defect A B/2) = -1 := by
  obtain ⟨_,e,b⟩ := (signed_iff h.exact_half).mp h
  have c := h.common L (Nat.lt_succ_self _)
  have d := (h.signed.2.2.2 L (Nat.le_refl _)).1
  have final := ((merger_iff A B L).mp h).2.1
  rw [signedWalk,e]
  unfold defect at *
  exact ⟨by omega,b,by omega,by omega,by decide,by decide⟩

/-- Odd steps in the first L genuine steps of the signed orbit. -/
def signedOdds (q : Int) : Nat → Nat
  | 0 => 0
  | i+1 => signedOdds q i + (signedWalk i q % 2).toNat

private theorem lift_step {b : Nat} {q r : Int} (eq : (b : Int) = q+2*r) :
    (T b : Int) = signedStep q + 3^((q%2).toNat)*r := by
  by_cases ev : q%2 = 0
  · rw [T,ite_eq_left (by omega),signedStep,ite_eq_left ev,ev]
    simp
    omega
  · rw [T,ite_eq_right (by omega),signedStep,ite_eq_right ev,show q%2 = 1 by omega]
    simp
    omega

/-- A binary lift of a signed start gives the same parity word and
an exact displacement at the end. -/
theorem lift {L B : Nat} {q r : Int} (eq : (B : Int) = q + 2^L*r) :
    Matches L q B ∧ (walk L B : Int) = signedWalk L q + 3^(signedOdds q L)*r := by
  induction L generalizing r with
  | zero =>
    refine ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim,?_⟩
    simpa [walk,orbit,signedWalk,signedOdds] using eq
  | succ L ih =>
    rw [Int.pow_succ,Int.mul_assoc] at eq
    obtain ⟨m,e⟩ := ih eq
    rw [Int.mul_left_comm _ 2] at e
    constructor
    · intro i lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with same | early
      · subst i
        omega
      · exact m i early
    · rw [next,signedWalk,signedOdds,Int.pow_add,Int.mul_assoc,
          Int.mul_left_comm ((3 : Int)^(signedOdds q L))]
      exact lift_step e

private theorem odd_power (o : Nat) : (3 : Int)^o % 2 = 1 := by
  induction o with
  | zero => rfl
  | succ o ih => rw [Int.pow_succ,Int.mul_emod,ih]; decide

/-- Matching bits also force the full binary congruence. -/
theorem Matches.lift {L B : Nat} {q : Int} (m : Matches L q B) :
    ∃ r : Int, (B : Int) = q + 2^L*r := by
  induction L with
  | zero => exact ⟨B-q,by simp; omega⟩
  | succ L ih =>
    obtain ⟨r,e⟩ := ih (fun i hi => m i (by omega))
    have h := (Premerge.lift e).2
    have last := m L (Nat.lt_succ_self _)
    have even : (3^(signedOdds q L)*r)%2 = 0 := by omega
    rw [Int.mul_emod,odd_power] at even
    refine ⟨r/2,?_⟩
    rw [Int.pow_succ,Int.mul_assoc,show 2*(r/2) = r by omega]
    exact e

/-- All pairs are given by a negative signed start q reaching −1 at
time L and a positive lift r in one residue class modulo four. -/
theorem classification (A B L : Nat) :
    Merger A B L ↔ ∃ q r : Int, q < 0 ∧ 0 < r ∧ signedWalk L q = -1 ∧
      (3^(signedOdds q L)*r)%4 = 3 ∧
      (A : Int) = q + 3*(2^L*r) ∧ (B : Int) = q + 2^L*r := by
  constructor
  · intro h
    let q := defect A B/2
    have start : defect A B = 2*q := h.exact_half
    obtain ⟨m,last,mod4⟩ := (signed_iff start).mp h
    obtain ⟨r,e⟩ := m.lift
    have image := (lift e).2
    have neg : q < 0 := (h.signed.2.2.2 0 (Nat.zero_le _)).2
    have pos : 0 < r := by
      apply Int.lt_of_not_ge
      intro bad
      have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.pow_nonneg (n := 2) (m := L) (by decide)) bad
      omega
    unfold defect at start
    exact ⟨q,r,neg,pos,last,by omega,by omega,e⟩
  · rintro ⟨q,r,_,_,last,mod4,a,b⟩
    have start : defect A B = 2*q := by unfold defect; omega
    obtain ⟨m,image⟩ := lift b
    exact (signed_iff start).mpr ⟨m,last,by omega⟩

end Collatz.Premerge
