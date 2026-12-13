import CollatzAnalysis.Supply

/-!
# Covering the lengths up to an arbitrary cutoff

A single period can be as long as the lower endpoint of the
current band. We first charge the complete periods of each band.
Then geometric growth absorbs all earlier bands, including those
below the threshold of the counting theorem.
-/

namespace CollatzAnalysis

open Finset
open scoped Classical

/-- Natural density one, using integer tests for the complementary fraction. -/
def Typical (p : ℕ → Prop) : Prop :=
  ∀ R : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → R * (failures p 0 X).card ≤ X

/-- Group the bit length $k$ by its binary logarithm divided by the scale parameter $c$. -/
def level (c k : ℕ) := k.log2/c

theorem band_iff {c k n : ℕ} (pos : 0<c) (hk : k ≠ 0) :
    level c k = n ↔ 2^(c*n) ≤ k ∧ k < 2^(c*(n+1)) := by
  rw [← Nat.le_log2 hk,← Nat.log2_lt hk,mul_comm c n,mul_comm c (n+1),
    ← Nat.le_div_iff_mul_le pos,← Nat.div_lt_iff_lt_mul pos]
  unfold level
  omega

theorem high_level {c k n : ℕ} (pos : 0<c) (h : 2^(c*n) ≤ k) :
    n ≤ level c k := by
  have hk := (Nat.two_pow_pos _).trans_le h
  rwa [level,Nat.le_div_iff_mul_le pos,mul_comm,Nat.le_log2 (by omega)]

theorem combine_failures (p : ℕ → Prop) (a b c : ℕ) :
    (failures p a c).card ≤ (failures p a b).card+(failures p b c).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨lo,up,f⟩ := fail_iff.mp hi
  rcases lt_or_ge i b with h|h
  · exact mem_union_left _ (fail_iff.mpr ⟨lo,h,f⟩)
  · exact mem_union_right _ (fail_iff.mpr ⟨h,up,f⟩)

theorem failures_le {p p' : ℕ → Prop} {X Y : ℕ} (le : X ≤ Y)
    (step : ∀ i<X, p i → p' i) :
    (failures p' 0 X).card ≤ (failures p 0 Y).card := by
  apply card_le_card
  intro i hi
  obtain ⟨lo,up,f⟩ := fail_iff.mp hi
  exact fail_iff.mpr ⟨lo,up.trans_le le,fun h => f (step i up h)⟩

theorem Typical.mono {p p' : ℕ → Prop} (h : Typical p) (step : ∀ i, p i → p' i) :
    Typical p' := by
  intro R
  obtain ⟨X₀,ok⟩ := h R
  exact ⟨X₀,fun X hx => (Nat.mul_le_mul_left R (failures_le le_rfl
    (fun i _ => step i))).trans (ok X hx)⟩

/-- The exponent used to measure multiplicity and the fraction of exceptions at level $n$. -/
def saving (g n : ℕ) := g*n+n/16

/-- In each full interval of the specified length inside a large level, bound the
fraction of failures by $2^{\mathrm{slack}-\mathrm{saving}}$. -/
def OnPeriods (c g : ℕ) (p : ℕ → Prop) (slack : ℕ) : Prop :=
  ∀ n : ℕ, 960 ≤ n → ∀ C : ℕ, 2^(c*n) ≤ C → C+2^(c*n) ≤ 2^(c*(n+1)) →
    2^(saving g n) * (failures p C (C+2^(c*n))).card ≤ 2^slack*2^(c*n)

/-- A period at level n divides the width of the whole band. -/
theorem band_failures {c g slack n : ℕ} {p : ℕ → Prop} (law : OnPeriods c g p slack)
    (lo : 960 ≤ n) :
    2^(saving g n) * (failures p (2^(c*n)) (2^(c*(n+1)))).card ≤
      2^slack*2^(c*(n+1)) := by
  let F := 2^(c*n)
  have pieces (j : ℕ) (endpt : F+j*F ≤ 2^(c*(n+1))) :
      2^(saving g n)*(failures p F (F+j*F)).card ≤ 2^slack*(j*F) := by
    induction j with
    | zero => simp [failures]
    | succ j ih =>
      rw [Nat.succ_mul,← add_assoc] at endpt
      have prev := ih ((Nat.le_add_right _ _).trans endpt)
      have part := law n lo (F+j*F) (Nat.le_add_right _ _) endpt
      rw [Nat.succ_mul,← add_assoc]
      refine (Nat.mul_le_mul_left _ (combine_failures p F (F+j*F) _)).trans ?_
      rw [mul_add,mul_add]
      exact Nat.add_le_add prev part
  have eq : F+(2^c-1)*F=2^(c*(n+1)) := by
    rw [mul_add c,pow_add,mul_one,mul_comm (2^(c*n))]
    rw [add_comm,← Nat.succ_mul]
    exact congrArg (fun j => j*F) (Nat.sub_add_cancel (Nat.two_pow_pos c))
  have h := pieces (2^c-1) eq.le
  rw [eq] at h
  exact h.trans (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans eq.le))

/-- A constant allowing for the initial small levels and for rounding when
combining bounds over whole periods. -/
def reserve (g slack : ℕ) := saving g 960 + g + slack + 2

theorem budget_step {c g slack n U V : ℕ} (room : g+2≤c)
    (old : 2^(saving g n)*U ≤ 2^(reserve g slack)*2^(c*n))
    (new : 2^(saving g n)*V ≤ 2^slack*2^(c*(n+1))) :
    2^(saving g (n+1))*(U+V) ≤ 2^(reserve g slack)*2^(c*(n+1)) := by
  have more : saving g (n+1) ≤ g+1+saving g n := by
    unfold saving
    rw [mul_add,mul_one]
    omega
  have h := Nat.pow_le_pow_right (by decide : 0<2) more
  have rate : 2*2^(g+1) ≤ 2^c := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) room
  have cost : 2*2^(g+1)*2^slack ≤ 2^(reserve g slack) := by
    rw [← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold reserve; omega)
  have h₁ : 2*2^(saving g (n+1))*U ≤ 2^(reserve g slack)*2^(c*(n+1)) := by
    calc
      _ ≤ 2*2^(g+1+saving g n)*U := by gcongr
      _ = (2*2^(g+1))*(2^(saving g n)*U) := by rw [pow_add]; ring
      _ ≤ 2^c*(2^(reserve g slack)*2^(c*n)) := Nat.mul_le_mul rate old
      _ = _ := by rw [mul_add c,mul_one,pow_add]; ring
  have h₂ : 2*2^(saving g (n+1))*V ≤ 2^(reserve g slack)*2^(c*(n+1)) := by
    calc
      _ ≤ 2*2^(g+1+saving g n)*V := by gcongr
      _ = (2*2^(g+1))*(2^(saving g n)*V) := by rw [pow_add]; ring
      _ ≤ (2*2^(g+1))*(2^slack*2^(c*(n+1))) := Nat.mul_le_mul_left _ new
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ cost
  rw [mul_assoc 2] at h₁ h₂
  rw [mul_add]
  omega

theorem initial_failures {c g slack n : ℕ} {p : ℕ → Prop}
    (law : OnPeriods c g p slack) (room : g+2≤c) (lo : 960≤n) :
    2^(saving g n)*(failures p 0 (2^(c*n))).card ≤ 2^(reserve g slack)*2^(c*n) := by
  induction n, lo using Nat.le_induction with
  | base =>
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by unfold reserve; omega))
    exact (card_filter_le _ _).trans (by simp)
  | succ n h ih =>
    exact (Nat.mul_le_mul_left _ (combine_failures p 0 (2^(c*n)) _)).trans
      (budget_step room ih (band_failures law h))

/-- The cutoff may be in the middle of any period. -/
theorem density_cutoff {c g slack X : ℕ} {p : ℕ → Prop} (law : OnPeriods c g p slack)
    (room : g+2≤c) (lo : 2^(c*960) ≤ X) :
    2^(saving g (level c X))*(failures p 0 X).card ≤ 2^(reserve g slack+c)*X := by
  have pos : 0<c := by omega
  have nz : X ≠ 0 := ((Nat.two_pow_pos _).trans_le lo).ne'
  let n := level c X
  have big : 960 ≤ n := high_level pos lo
  obtain ⟨lhs,rhs⟩ := (band_iff (n:=n) pos nz).mp rfl
  have inc : saving g n ≤ saving g (n+1) := by
    unfold saving
    rw [mul_add,mul_one]
    omega
  have less := failures_le (p:=p) (p':=p) rhs.le (fun _ _ h => h)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) inc) less).trans
    ((initial_failures law room (Nat.le.step big)).trans ?_)
  rw [Nat.mul_succ,pow_add 2 (c*n),pow_add 2 (reserve g slack)]
  calc
    _ = 2^(reserve g slack)*2^c*2^(c*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lhs

theorem OnPeriods.typical {c g slack : ℕ} {p : ℕ → Prop} (law : OnPeriods c g p slack)
    (room : g+2≤c) : Typical p := by
  intro R
  let A := reserve g slack+c
  let n := 960+16*(R+A)
  refine ⟨2^(c*n),?_⟩
  intro X lo
  have l : 960 ≤ n := by unfold n; omega
  have x : 2^(c*960) ≤ X :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c l)).trans lo
  have high := high_level (show 0<c by omega) lo
  have saving' : A+R ≤ saving g (level c X) := by unfold saving; unfold n at high; omega
  have enough : 2^A*R ≤ 2^(saving g (level c X)) := by
    apply le_trans (Nat.mul_le_mul_left (2^A) Nat.lt_two_pow_self.le)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) saving'
  apply le_of_mul_le_mul_left _ (Nat.two_pow_pos A)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ enough).trans (density_cutoff law room x)

/-- The level selected by $k$ is large enough and admits the required number of
starts with the chosen counts and spacing. -/
def AtScale (q c b s g k : ℕ) : Prop :=
  let n := level c k
  960 ≤ n ∧ Rich q (s*n) (b*n) (saving g n) (c*n) k

theorem Periods.on_periods {q c b s g : ℕ} (law : Periods q c b s g) (pos : 0<c) :
    OnPeriods c g (AtScale q c b s g) 11 := by
  intro n lo C low high
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans
    (law n lo C (Nat.lt_two_pow_self.trans_le low))
  intro k hk
  obtain ⟨l,u,h⟩ := fail_iff.mp hk
  have zero := (Nat.two_pow_pos _).trans_le (low.trans l)
  have eq := (band_iff (n:=n) pos zero.ne').mpr ⟨low.trans l,u.trans_le high⟩
  refine fail_iff.mpr ⟨l,u,?_⟩
  intro hit
  apply h
  unfold AtScale
  rw [eq]
  exact ⟨lo,hit⟩

theorem Periods.typical {q c b s g : ℕ} (law : Periods q c b s g)
    (room : g+2≤c) : Typical (AtScale q c b s g) :=
  (law.on_periods (by omega)).typical room

theorem typical_same : Typical (AtScale 4 20 1 3 2) := same_time.typical (by decide)
theorem typical_four : Typical (AtScale 4 21 1 4 1) := four_rises.typical (by decide)
theorem typical_two : Typical (AtScale 2 20 1 5 0) := two_rises.typical (by decide)
theorem typical_any : Typical (AtScale 0 54 4 18 0) := arbitrary_falls.typical (by decide)

/-- This integer form implies that exceptions up to X number
O(X^(1-(16g+1)/(16c))). The threshold and constant depend only
on the parameters. -/
def PowerSaving (c g : ℕ) (p : ℕ → Prop) : Prop :=
  ∃ A X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (failures p 0 X).card^(16*c) ≤ A*X^(16*c-(16*g+1))

theorem OnPeriods.power {c g slack : ℕ} {p : ℕ → Prop} (law : OnPeriods c g p slack)
    (room : g+2≤c) : PowerSaving c g p := by
  let r := 16*c
  let d := 16*g+1
  let K := 2^(c*(d+16))
  let A := 2^(reserve g slack+c)
  refine ⟨K*A^r,2^(c*960),?_⟩
  intro X lo
  have positive := (Nat.two_pow_pos _).trans_le lo
  let n := level c X
  let F := (failures p 0 X).card
  let B := 2^(saving g n)
  have upper := ((band_iff (n:=n) (c:=c) (by omega) positive.ne').mp rfl).2
  have compare : X^d ≤ K*B^r := by
    apply le_trans (Nat.pow_le_pow_left upper.le d)
    unfold K B
    rw [← pow_mul,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.mul_le_mul_left c (show n ≤ 16*(n/16)+16 by omega)
    unfold saving r d
    linarith only [h]
  have h : B^r*F^r ≤ A^r*X^r := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (density_cutoff law room lo) _
  have de : d+(r-d)=r := Nat.add_sub_of_le (by unfold d r; omega)
  apply le_of_mul_le_mul_left _ (show 0<X^d by positivity)
  calc
    _ ≤ (K*B^r)*F^r := Nat.mul_le_mul_right _ compare
    _ = K*(B^r*F^r) := mul_assoc _ _ _
    _ ≤ K*(A^r*X^r) := Nat.mul_le_mul_left _ h
    _ = X^d*(K*A^r*X^(r-d)) := by
      rw [show X^r=X^d*X^(r-d) by rw [← pow_add,de]]
      ring

theorem Periods.power {q c b s g : ℕ} (law : Periods q c b s g)
    (room : g+2≤c) : PowerSaving c g (AtScale q c b s g) :=
  (law.on_periods (by omega)).power room

end CollatzAnalysis
