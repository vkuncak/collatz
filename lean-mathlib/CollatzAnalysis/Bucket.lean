module

public import CollatzAnalysis.Reals

/-!
# Counting hits under an odd multiplier and an additive shift

Use the seeds (i,b) for the affine function R ↦ (2i+1)R+b
modulo Q, with 0 ≤ i < Q/2 and 0 ≤ b < Q. One desired bin is
[3D,4D). For two distinct inputs the joint hit probability is
at most the product of the two individual hit probabilities.
We will get rid of b again for the actual application.
-/

@[expose] public section

namespace CollatzAnalysis

open Finset

/-- The pair of integers specifying the odd multiplier and translation of a residue calculation. -/
abbrev Seed := ℕ × ℕ

/-- The finite set of choices of an odd multiplier below the even modulus $Q$,
together with a shift modulo $Q$. -/
def seeds (Q : ℕ) := range (Q/2) ×ˢ range Q

/-- Multiply $R$ by the chosen odd number, add the translation, then reduce modulo $Q$. -/
def hashed (Q R : ℕ) (s : Seed) := ((2*s.1+1)*R + s.2) % Q

/-- The chosen interval from $3D$ inclusive to $4D$ exclusive. -/
def inBin (D z : ℕ) : Prop := 3*D ≤ z ∧ z < 4*D

instance (D z : ℕ) : Decidable (inBin D z) := by unfold inBin; infer_instance

/-- The residue obtained from $R$ with this seed falls in the chosen interval. -/
def event (Q D R : ℕ) (s : Seed) : Prop := inBin D (hashed Q R s)

instance (Q D R : ℕ) (s : Seed) : Decidable (event Q D R s) := by unfold event; infer_instance

theorem seeds_mem {Q : ℕ} {s : Seed} :
    s ∈ seeds Q ↔ s.1 < Q/2 ∧ s.2 < Q := by simp [seeds]

theorem seeds_card (Q : ℕ) : (seeds Q).card = Q/2*Q := by simp [seeds]

private theorem bin_unique {D x y : ℕ} (a : inBin D x) (b : inBin D y)
    (h : x ≡ y [MOD D]) : x = y := by
  unfold inBin at *
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le a.1
  obtain ⟨s,es⟩ := Nat.exists_eq_add_of_le b.1
  rw [er,es] at h
  have := (Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt (by omega) (by omega)
  omega

private theorem hash_injective {Q R : ℕ} {s t : Seed}
    (a : s ∈ seeds Q) (b : t ∈ seeds Q)
    (i : s.1 = t.1) (h : hashed Q R s = hashed Q R t) : s = t := by
  unfold hashed at h
  rw [i] at h
  have z : s.2 ≡ t.2 [MOD Q] := Nat.ModEq.add_left_cancel' _ h
  exact Prod.ext i (z.eq_of_lt_of_lt (seeds_mem.mp a).2 (seeds_mem.mp b).2)

theorem event_card {Q D : ℕ} (room : 4*D ≤ Q) (R : ℕ) :
    ((seeds Q).filter (event Q D R)).card = Q/2*D := by
  have eq : ((seeds Q).filter (event Q D R)).card =
      (range (Q/2) ×ˢ Ico (3*D) (4*D)).card := by
    apply card_bij (fun s _ => (s.1,hashed Q R s))
    · intro s hs
      obtain ⟨a,h⟩ := mem_filter.mp hs
      exact mem_product.mpr ⟨mem_range.mpr (seeds_mem.mp a).1,mem_Ico.mpr h⟩
    · intro s hs t ht eq
      exact hash_injective (mem_filter.mp hs).1 (mem_filter.mp ht).1
        (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
    · rintro ⟨i,y⟩ ht
      obtain ⟨hi,hy⟩ := mem_product.mp ht
      have it : i < Q/2 := mem_range.mp hi
      have yy : inBin D y := mem_Ico.mp hy
      have p : 0 < Q := by omega
      have low := Nat.mod_lt ((2*i+1)*R) p
      let b := (y + Q - (2*i+1)*R % Q) % Q
      have ok : hashed Q R (i,b) = y := by
        change ((2*i+1)*R + (y + Q - (2*i+1)*R % Q) % Q) % Q = y
        rw [Nat.add_mod_mod,← Nat.mod_add_mod ((2*i+1)*R),Nat.add_sub_of_le (by omega),
          Nat.add_mod_right,Nat.mod_eq_of_lt (by unfold inBin at yy; omega)]
      refine ⟨(i,b),mem_filter.mpr ⟨seeds_mem.mpr ⟨it,Nat.mod_lt _ p⟩,?_⟩,Prod.ext rfl ok⟩
      unfold event
      rwa [ok]
  rw [eq,card_product,card_range,Nat.card_Ico,show 4*D - 3*D=D by omega]

private theorem hash_diff {Q R S d : ℕ} (eq : S=R+d) (s : Seed) :
    hashed Q S s ≡ hashed Q R s + (2*s.1+1)*d [MOD Q] := by
  change (_%Q)%Q = (_%Q+_)%Q
  rw [Nat.mod_mod,Nat.mod_add_mod,eq,mul_add]
  exact congrArg (· % Q) (by ring)

private theorem no_pair {Q D H R S d : ℕ} (q : Q=2^H) (dvd : D ∣ Q)
    (lt : R < S) (low : S < Q) (eq : S=R+d) (mult : D ∣ d)
    {s : Seed} (a : event Q D R s) (b : event Q D S s) : False := by
  have h := hash_diff (Q:=Q) eq s
  have hd : (2*s.1+1)*d ≡ 0 [MOD D] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right mult _)
  have same := bin_unique b a ((h.of_dvd dvd).trans (by simpa using hd.add_left (hashed Q R s)))
  have cop : Nat.Coprime Q (2*s.1+1) := by
    rw [q]; exact (Nat.coprime_two_left.mpr ⟨s.1,rfl⟩).pow_left _
  rw [same] at h
  have hdq : (2*s.1+1)*d ≡ 0 [MOD Q] := Nat.ModEq.add_left_cancel' (hashed Q R s)
    (by rw [add_zero]; exact h.symm)
  have := Nat.le_of_dvd (show 0 < d by omega) (cop.dvd_of_dvd_mul_left
    (Nat.modEq_zero_iff_dvd.mp hdq))
  omega

private theorem multiplier {Q D q M A d r i j : ℕ}
    (de : 2*d=q*r) (den : D=q*M) (big : Q=q*A) (p : 0 < q)
    (cop : Nat.Coprime A r)
    (modi : i%M=j%M) (divi : i/A=j/A) :
    (2*i+1)*d ≡ (2*j+1)*d [MOD D] ∧
    ((2*i+1)*d ≡ (2*j+1)*d [MOD Q] → i=j) := by
  have lin (a : ℕ) : (2*a+1)*d = q*(r*a)+d := by
    rw [← mul_assoc,← de]
    ring
  rw [lin,lin,den,big]
  refine ⟨((Nat.ModEq.mul_left r modi).mul_left' q).add_right d,?_⟩
  intro h
  have rem : i ≡ j [MOD A] := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.mul_left_cancel' p.ne' (Nat.ModEq.add_right_cancel' d h))
  calc
    i = i%A+A*(i/A) := (Nat.mod_add_div i A).symm
    _ = j%A+A*(j/A) := by rw [divi,show i%A=j%A from rem]
    _ = j := Nat.mod_add_div _ _

private theorem code_inj {Q D q M A R S d r : ℕ} (dv : D ∣ Q) (eq : S=R+d)
    (de : 2*d=q*r) (den : D=q*M) (big : Q=q*A) (p : 0 < q)
    (cop : Nat.Coprime A r) {s t : Seed}
    (sa : s ∈ seeds Q) (ta : t ∈ seeds Q)
    (sb : event Q D S s) (tb : event Q D S t)
    (same : hashed Q R s = hashed Q R t)
    (di : s.1/A=t.1/A) (mo : s.1%M=t.1%M) : s=t := by
  obtain ⟨con,back⟩ := multiplier de den big p cop mo di
  have hs := hash_diff (Q:=Q) eq s
  have ht := hash_diff (Q:=Q) eq t
  rw [same] at hs
  have out := bin_unique sb tb ((hs.of_dvd dv).trans
    ((con.add_left _).trans (ht.of_dvd dv).symm))
  rw [out] at hs
  exact hash_injective sa ta (back (Nat.ModEq.add_left_cancel' _ (hs.symm.trans ht))) same

/-- For a joint hit, put d=S−R. If D divides d, the bin is too
short for two distinct values at that spacing. Otherwise remove
the powers of two from 2d, writing it as q*r with r odd. The
triple (first output, i/(Q/q), i mod (D/q)) determines the seed. -/
theorem ordered_pair {L H R S : ℕ} (le : L ≤ H) (lt : R < S) (low : S < 2^H) :
    2*((seeds (2^H)).filter (fun s => event (2^H) (2^L) R s ∧
      event (2^H) (2^L) S s)).card ≤ 2^L*2^L := by
  let Q := 2^H
  let D := 2^L
  have dvd : D ∣ Q := Nat.pow_dvd_pow _ le
  let d := S-R
  have eq : S=R+d := by unfold d; omega
  by_cases mult : D ∣ d
  · have none : (seeds Q).filter (fun s => event Q D R s ∧ event Q D S s) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s h
      obtain ⟨_,a,b⟩ := mem_filter.mp h
      exact no_pair rfl dvd lt low eq mult a b
    rw [none,card_empty,mul_zero]
    exact Nat.zero_le _
  obtain ⟨v,r,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (show d≠0 by omega)
  have vlt : v<L := lt_of_not_ge fun h => mult (fac.symm ▸
    (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) r))
  let q := 2^(v+1)
  let A := 2^(H-(v+1))
  let M := 2^(L-(v+1))
  have de : 2*d=q*r := by rw [fac]; unfold q; rw [pow_succ']; ring
  have den : D=q*M := by unfold D q M; rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have big : Q=q*A := by unfold Q q A; rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have p : 0 < q := by unfold q; positivity
  have cop : Nat.Coprime A r := (Nat.coprime_two_left.mpr odd).pow_left _
  have half : q = 2*2^v := pow_succ' _ _
  let target := Ico (3*D) (4*D) ×ˢ (range (2^v) ×ˢ range M)
  let both := (seeds Q).filter (fun s => event Q D R s ∧ event Q D S s)
  have card : both.card ≤ target.card := by
    apply card_le_card_of_injOn (fun s => (hashed Q R s,s.1/A,s.1%M))
    · intro s hs
      obtain ⟨mem,a,_⟩ := mem_filter.mp hs
      refine mem_product.mpr ⟨mem_Ico.mpr a,mem_product.mpr ⟨mem_range.mpr ?_,
        mem_range.mpr (Nat.mod_lt _ (by unfold M; positivity))⟩⟩
      have bound := (seeds_mem.mp mem).1
      rw [big,half,mul_assoc] at bound
      exact (Nat.div_lt_iff_lt_mul (show 0 < A by unfold A; positivity)).mpr (by omega)
    · intro s hs t ht h
      obtain ⟨sm,_,sa⟩ := mem_filter.mp hs
      obtain ⟨tm,_,ta⟩ := mem_filter.mp ht
      obtain ⟨same,h⟩ := Prod.mk.inj h
      exact code_inj dvd eq de den big p cop sm tm sa ta same (Prod.mk.inj h).1 (Prod.mk.inj h).2
  unfold target at card
  rw [card_product,card_product,Nat.card_Ico,card_range,card_range,
    show 4*D-3*D=D by omega] at card
  refine (Nat.mul_le_mul_left 2 card).trans ?_
  change 2*(D*(2^v*M)) ≤ D*D
  rw [mul_left_comm,← mul_assoc 2,← half,← den]

theorem pair_card {L H R S : ℕ} (le : L ≤ H) (ne : R ≠ S)
    (lo : R < 2^H) (hi : S < 2^H) :
    2*((seeds (2^H)).filter (fun s => event (2^H) (2^L) R s ∧
      event (2^H) (2^L) S s)).card ≤ 2^L*2^L := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ordered_pair le lt hi
  simpa only [and_comm] using ordered_pair le lt lo

end CollatzAnalysis
