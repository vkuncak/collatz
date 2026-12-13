module

public import CollatzAnalysis.Bucket

/-!
# A finite second moment with exact integer counts

Test one event per candidate. All have probability 1/B and the
joint probability for two distinct events is at most 1/B².
The number of seeds with fewer than half the expected hits is
at most a fraction 4B/N of all seeds, for N candidates.
-/

@[expose] public section

namespace CollatzAnalysis

open Finset

section Count

variable {α β : Type} (f : α → β → Prop) [∀ i s, Decidable (f i s)]

/-- Count members of the finite set passing the test for this parameter. -/
def hits (S : Finset α) (s : β) : ℕ :=
  (S.filter (fun i => f i s)).card

/-- The parameters with fewer than the required number of hits. -/
def poor (S : Finset α) (Ω : Finset β) (B : ℕ) :=
  Ω.filter fun s => 2*B*hits f S s < S.card

private def centered (B : ℕ) (i : α) (s : β) : ℤ :=
  B*(if f i s then 1 else 0 : ℤ)-1

private theorem centered_sum (B : ℕ) (S : Finset α) (s : β) :
    ∑ i ∈ S, centered f B i s = (B:ℤ)*hits f S s-S.card := by
  simp only [centered,hits,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one]

private theorem covariance (B : ℕ) (Ω : Finset β) (i j : α)
    (mi : B*(Ω.filter (f i)).card = Ω.card)
    (mj : B*(Ω.filter (f j)).card = Ω.card) :
    ∑ s ∈ Ω, centered f B i s * centered f B j s =
      (B:ℤ)^2 * (Ω.filter (fun s => f i s ∧ f j s)).card - Ω.card := by
  have eq (s : β) : centered f B i s * centered f B j s =
      (B:ℤ)^2 * (if f i s ∧ f j s then 1 else 0 : ℤ)
      - B*(if f i s then 1 else 0 : ℤ) - B*(if f j s then 1 else 0 : ℤ) + 1 := by
    unfold centered
    by_cases a : f i s <;> by_cases b : f j s <;> simp [a,b] <;> ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,
    sum_const,nsmul_eq_mul,mul_one]
  rw [← Nat.cast_mul,← Nat.cast_mul,mi,mj]
  ring

theorem variance_bound [DecidableEq α] (S : Finset α) (Ω : Finset β) (B : ℕ)
    (one : ∀ i ∈ S, B*(Ω.filter (f i)).card = Ω.card)
    (two : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      B^2*(Ω.filter (fun s => f i s ∧ f j s)).card ≤ Ω.card) :
    ∑ s ∈ Ω, ((B:ℤ)*hits f S s-S.card)^2 ≤ (S.card:ℤ)*B*Ω.card := by
  have pair (i : α) (mi : i ∈ S) (j : α) (mj : j ∈ S) :
      ∑ s ∈ Ω, centered f B i s * centered f B j s ≤
        if i=j then (B:ℤ)*Ω.card else 0 := by
    rw [covariance f B Ω i j (one i mi) (one j mj)]
    by_cases h : i=j
    · subst j
      simp only [ite_true,and_self]
      have eq : (B:ℤ)*(Ω.filter (f i)).card = Ω.card := by exact_mod_cast one i mi
      rw [sq,mul_assoc,eq]
      exact sub_le_self _ (by positivity)
    · rw [ite_eq_right h]
      exact sub_nonpos.mpr (by exact_mod_cast two i mi j mj h)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ s ∈ Ω, centered f B i s * centered f B j s := by
      simp only [← centered_sum,sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, if i=j then (B:ℤ)*Ω.card else 0 :=
      sum_le_sum (fun i mi => sum_le_sum (fun j mj => pair i mi j mj))
    _ = _ := by
      have inner (i : α) (mi : i ∈ S) :
          (∑ j ∈ S, if i=j then (B:ℤ)*Ω.card else 0) = B*(Ω.card:ℤ) := by simp [mi]
      rw [sum_congr rfl inner,sum_const,nsmul_eq_mul,mul_assoc]

theorem poor_bound [DecidableEq α] (S : Finset α) (Ω : Finset β) (B : ℕ)
    (one : ∀ i ∈ S, B*(Ω.filter (f i)).card = Ω.card)
    (two : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      B^2*(Ω.filter (fun s => f i s ∧ f j s)).card ≤ Ω.card) :
    S.card * (poor f S Ω B).card ≤ 4*B*Ω.card := by
  by_cases empty : S.card = 0
  · simp only [empty,zero_mul,Nat.zero_le]
  let U := poor f S Ω B
  have per (s : β) (mem : s ∈ U) :
      (S.card:ℤ)^2 ≤ 4*((B:ℤ)*hits f S s-S.card)^2 := by
    have h : 2*(B:ℤ)*hits f S s < S.card := by
      exact_mod_cast (show 2*B*hits f S s < S.card from (mem_filter.mp mem).2)
    have cmp : (S.card:ℤ) ≤ 2*(S.card-B*(hits f S s:ℤ)) := by linarith
    have sq := pow_le_pow_left₀ (by positivity) cmp 2
    linarith only [sq]
  have bound : (S.card:ℤ)*(S.card*U.card) ≤ S.card*(4*(B:ℤ)*Ω.card) := by
    calc
      _ = ∑ _s ∈ U, (S.card:ℤ)^2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ s ∈ U, 4*((B:ℤ)*hits f S s-S.card)^2 := sum_le_sum per
      _ ≤ ∑ s ∈ Ω, 4*((B:ℤ)*hits f S s-S.card)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ S.card*(4*(B:ℤ)*Ω.card) := by
        rw [← mul_sum]
        linarith only [variance_bound f S Ω B one two]
  have pos : 0 < (S.card:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero empty
  exact_mod_cast (le_of_mul_le_mul_left bound pos)

end Count

theorem few_poor_seeds {L P : ℕ} (p : 2 ≤ P)
    (S : Finset ℕ) (valid : ∀ R ∈ S, R < 2^(L+P)) :
    let Q := 2^(L+P)
    S.card * (poor (event Q (2^L)) S (seeds Q) (2^P)).card ≤ 4*2^P*((seeds Q).card) := by
  let Q := 2^(L+P)
  have id : 2^L*2^P = Q := (pow_add _ _ _).symm
  have half : 2*(Q/2) = Q := Nat.mul_div_cancel' (Nat.pow_dvd_pow 2
    (show 1 ≤ L+P by omega))
  have room : 4*2^L ≤ Q := by
    rw [mul_comm,← id]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) p)
  apply poor_bound
  · intro i _
    rw [event_card room,seeds_card,mul_left_comm  (2^P),mul_comm (2^P),id]
  intro i mi j mj ne
  have pair := pair_card (Nat.le_add_right L P) ne (valid _ mi) (valid _ mj)
  rw [seeds_card]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = (2^P)^2*(2*((seeds Q).filter (fun s =>
      event Q (2^L) i s ∧ event Q (2^L) j s)).card) := mul_left_comm _ _ _
    _ ≤ (2^P)^2*(2^L*2^L) := Nat.mul_le_mul_left _ pair
    _ = 2*(Q/2*Q) := by
      rw [← mul_assoc 2 (Q/2) Q,half,← id]; ring

end CollatzAnalysis
