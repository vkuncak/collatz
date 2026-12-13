import Collatz.TwoRivals
import CollatzAnalysis.Spaced
import CollatzAnalysis.Binomial

/-!
# How much does cardinality buy?

There are two uses of the surplus d in the number of choices.
Increasing d gives more distinct starts at each successful length.
It also gives fewer exceptional lengths. We retain both conclusions.
-/

namespace CollatzAnalysis

open Finset Collatz Collatz.Spacing Collatz.WordGrowth
open scoped Classical

/-- The integers in $[a,b)$ at which the required property does not hold. -/
noncomputable def failures (p : ℕ → Prop) (a b : ℕ) :=
  (Ico a b).filter (fun i => ¬p i)

theorem fail_iff {p : ℕ → Prop} {a b i : ℕ} :
    i ∈ failures p a b ↔ a ≤ i ∧ i < b ∧ ¬p i := by
  simp only [failures,mem_filter,mem_Ico,and_assoc]

/-- Keep the period exponent r to recover the length k+s-r-2
of the initial climb. This lets the same witnesses pass the
inverse comparison, when there is enough room in both climbs. -/
def Rich (q s e d r k : ℕ) : Prop :=
  ∃ X : Finset ℕ, 2^(d-9) ≤ X.card ∧
    ∀ x ∈ X, bits k x ∧ falls (k+s) x=e ∧ Paid q (k+s) x ∧
      (2≤q → Records (k+s) x) ∧
      (26<x → 3*e+r+2≤k+s → 2*e≤s+3 → Padded.Least x (k+s))

private theorem enough {s d N X : ℕ} (surplus : 2^(s+d) ≤ 64*N)
    (nine : 9≤d) (hits : N ≤ 2*2^(s+2)*X) : 2^(d-9) ≤ X := by
  have h := surplus.trans (Nat.mul_le_mul_left 64 hits)
  have den : 64*(2*2^(s+2)*X) = 2^(s+9)*X := by
    rw [pow_add,pow_add]; ring
  rw [den,show s+d=(s+9)+(d-9) by omega,pow_add] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem shortage {s d r N X : ℕ} (surplus : 2^(s+d) ≤ 64*N)
    (loss : N*X ≤ 8*2^(s+2)*2^r) : 2^d*X ≤ 2^11*2^r := by
  have h := Nat.mul_le_mul_right X surplus
  rw [pow_add,mul_assoc,mul_assoc 64] at h
  have a := h.trans (Nat.mul_le_mul_left 64 loss)
  rw [show 64*(8*2^(s+2)*2^r) = 2^s*(2^11*2^r) by rw [pow_add]; ring] at a
  exact le_of_mul_le_mul_left a (by positivity)

/-- A complete period may begin at any admissible length C. -/
theorem supply {u q s r L e d C : ℕ} (one : 0<e) (low : 1≤L)
    (size : u+q*(e-1)=L) (span : L+s=r) (room : q≤s+1)
    (surplus : 2^(s+d) ≤ 64*u.choose (e-1)) (nine : 9≤d) (lo : L+2 ≤ C) :
    2^d * (failures (Rich q s e d r) C (C+2^r)).card ≤ 2^11*2^r := by
  have words := spaced_suffixes q u (e-1)
  rw [size] at words
  let W := spaced q u (e-1)
  have count : 2^(s+d) ≤ 64*W.card := by rwa [spaced_card]
  obtain ⟨bad,hb,good⟩ := many_starts (P:=s+2) low (by omega) words (C-L-2)
  rw [show L+(s+2)-2=r by omega] at hb good
  refine shortage count (le_trans (Nat.mul_le_mul_left W.card ?_) hb)
  apply card_le_card_of_injOn (fun k => k-L-2)
  · intro k hk
    obtain ⟨kl,ku,fail⟩ := fail_iff.mp hk
    by_contra notBad
    obtain ⟨X,num,ok⟩ := good (k-L-2) (by omega) (by omega) notBad
    apply fail
    refine ⟨X,enough count nine num,?_⟩
    intro x hx
    obtain ⟨band,total,w,hw,m⟩ := ok x hx
    obtain ⟨b,len,cnt⟩ := spaced_spec hw
    rw [size] at len cnt
    have paid := full (show q+1≤s+2 by omega) b len cnt m total
    rw [show k-L-2+L+2=k by omega] at band
    rw [show k-L-2+(L+(s+2))=k+s by omega] at paid total
    rw [Nat.sub_add_cancel one] at total
    refine ⟨band,total,paid,fun h => records ((Nat.two_pow_pos _).trans_le band.1) h paid,?_⟩
    intro big first second
    have tt : k-L-2+(L+(s+2))=k+s := by omega
    rw [← tt] at total ⊢
    have init : falls (k-L-2) x=0 := by
      have c := Coordinated.word_count ((Coordinated.word_iff _ _).mp m)
      obtain ⟨lp,rp,_⟩ := SharedPrefix.leading (show 0<s+2 by omega)
      rw [List.length_append,lp,len,add_comm (s+2),Coordinated.rises_append,rp] at c
      rw [falls_add] at total
      have := split_count (L+(s+2)) (walk (k-L-2) x)
      omega
    exact Padded.lead_least init big (by omega) (by omega) (by omega) m total
  · intro k hk j hj eq
    have a := (fail_iff.mp hk).1
    have b := (fail_iff.mp hj).1
    dsimp only at eq
    omega

/-- The five parameters specify the spacing, logarithmic scale,
fall count, extra time and multiplicity, respectively. -/
def Periods (q c b s g : ℕ) : Prop :=
  ∀ n : ℕ, 960 ≤ n → ∀ C : ℕ, c*n < C →
    2^(g*n+n/16) *
      (failures (Rich q (s*n) (b*n) (g*n+n/16) (c*n)) C (C+2^(c*n))).card ≤
      2^11*2^(c*n)

theorem periods {q c a b s g : ℕ} (pos : 0<a) (one : 0<b) (extra : 0<s)
    (modest : (a+1)*b ≤ 64) (test : Rate a b (s+g))
    (length : (a+1+q)*b+s=c) (space : q≤960) : Periods q c b s g := by
  intro n lo C large
  let u := (a+1)*(b*n)+q
  let L := (a+1+q)*(b*n)
  have bp : 0<b*n := Nat.mul_pos one (by omega)
  have sp : 960 ≤ s*n := Nat.le_trans lo (by simpa using Nat.mul_le_mul_right n extra)
  have eq : L+s*n=c*n := by unfold L; rw [← length]; ring
  have room : L+2 ≤ C := by omega
  have size : u+q*(b*n-1)=L := by
    unfold u L
    rw [add_mul (a+1) q,add_assoc,add_comm q,← Nat.mul_succ,show (b*n-1).succ=b*n by omega]
  have surplus := suffix_count pos one modest test lo (show (a+1)*(b*n) ≤ u by unfold u; omega)
  rw [add_mul,add_assoc] at surplus
  exact supply (u:=u) bp (by unfold L; exact Nat.mul_pos (by omega) bp) size eq
    (by omega) surplus (by omega) room

theorem same_time : Periods 4 20 1 3 2 :=
  periods (by decide) (by decide) (by decide) (by decide) rate13 rfl (by decide)

theorem four_rises : Periods 4 21 1 4 1 :=
  periods (by decide) (by decide) (by decide) (by decide) rate13 rfl (by decide)

theorem two_rises : Periods 2 20 1 5 0 :=
  periods (by decide) (by decide) (by decide) (by decide) rate13 rfl (by decide)

theorem arbitrary_falls : Periods 0 54 4 18 0 :=
  periods (by decide) (by decide) (by decide) (by decide) rate9 rfl (by decide)

end CollatzAnalysis
