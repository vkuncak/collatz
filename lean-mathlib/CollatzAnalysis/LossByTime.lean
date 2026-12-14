import CollatzAnalysis.SquarePrice
import CollatzAnalysis.CriticalDrift
import CollatzAnalysis.PrefixLimit

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Mixing Real

/-!
# The probability of a first loss

At a fixed length $n$, classify ballot words losing for
the first time by the arrival time $s$ of a live winner.
One word may be counted at several times. For words that
first violate the ballot condition, the final score is
negative. A single exponential tilt pays for that case.
-/

def defeated (s : ℕ) (w : Word) :=
  Multiplier.Fresh w ∧ Ballot w ∧ ∃ v, v.length=s ∧ Outruns v w (residue w)

theorem fresh_flag (u : Word) (b : Bool) :
    flag Multiplier.Fresh (u++[b])=flag Live u-flag Live (u++[b]) := by
  have a : Multiplier.Fresh (u++[b]) ↔ ¬Live (u++[b]) ∧ Live u :=
    ⟨fun h => ⟨h.1,h.earlier⟩,fun h => ⟨h.1,u,b,rfl,h.2⟩⟩
  by_cases q : Live (u++[b])
  · simp [flag,a,q,q.prefix]
  by_cases g : Live u <;> simp [flag,a,q,g]

theorem first_change {z : ℝ} (hz : 0<z) (n : ℕ) :
    wins z n-wins z (n+1)=mass z Multiplier.Fresh (n+1) := by
  rw [wins,wins,mass_mean hz,mass_mean hz,mass_mean hz,draw_split,draw_split hz n 1,
    ← Law.sub]
  apply Law.cong
  intro u _
  rw [← (draw hz 1).const (flag Live u),← Law.sub]
  apply Law.cong
  intro v l
  change v ∈ words 1 at l
  have a := mem_words.mp l
  rcases v with _|⟨b,_|⟨j,v⟩⟩
  · simp at a
  · exact (fresh_flag u b).symm
  simp at a

theorem first_cover {w : Word} (n : ℕ) (l : w.length=n) (e : Multiplier.Fresh w) :
    score w<0 ∨ ∃ s ∈ range (n+1), defeated s w := by
  by_cases a : score w<0
  · exact Or.inl a
  obtain ⟨v,g⟩ := winner_at e.1
  have c := g.1
  refine Or.inr ⟨_,mem_range.mpr (show v.length<n+1 by omega),e,?_,v,rfl,g⟩
  obtain ⟨u,b,rfl,h⟩ := e.2
  exact (snoc_ballot u b).mpr ⟨h.ballot,le_of_not_gt a⟩

theorem first_upper {z r : ℝ} (hz : 0<z) (hr : 0<r) (n : ℕ) :
    mass z Multiplier.Fresh n≤tilt z r ^ n + ∑ s ∈ range (n+1), mass z (defeated s) n := by
  simp_rw [mass_mean hz]
  rw [← factor_mean hz,← Law.sum,← Law.add]
  apply Law.mono
  intro w l
  have a (s : ℕ) : 0≤flag (defeated s) w := by unfold flag;split <;> norm_num
  have b := sum_nonneg (s:=range (n+1)) (fun s _ => a s)
  rw [flag]
  split
  · next h =>
      rcases first_cover n (mem_words.mp l) h with q|⟨s,g,y⟩
      · have v := one_le_exp_iff.mpr
          (mul_nonneg_of_nonpos_of_nonpos (by linarith : -r≤0) q.le)
        exact le_add_of_le_of_nonneg v b
      have t := single_le_sum (f:=fun i => flag (defeated i) w) (fun i _ => a i) g
      rw [flag,ite_eq_left y] at t
      exact le_add_of_nonneg_of_le (factor_pos ..).le t
  exact add_nonneg (factor_pos ..).le b

/-- With the winning arrival time fixed at s, the discarded
prefix length is forced by the additional saving g. -/
abbrev Ticket := Σ _ : ℕ, Word × Word × ℕ

def tickets (n s : ℕ) : Finset Ticket :=
  (range (n-s+1)).sigma fun g =>
    pool (front g) (n-s-g) ×ˢ (pool Live s ×ˢ range ((n+1)*2^g))

def slipOf : Ticket → Slip
  | ⟨g,p,v,j⟩ => ⟨g,p.length,p,v,j⟩

theorem have_ticket {n s : ℕ} (z : ℝ) (w : Word) (h : w ∈ pool (defeated s) n) :
    ∃ r ∈ tickets n s, records w (slipOf r) ∧ wt z w=fee z (slipOf r) := by
  obtain ⟨l,_,b,v,t,h⟩ := mem_pool.mp h
  have r : Root v (residue w) := by
    obtain ⟨_,_,_,_,_,_,a,_⟩ := h
    exact a.root
  have j : C w<(n+1)*3^ones w := by
    rw [← l]
    exact b.correction.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
  obtain ⟨p,u,g,rfl,k⟩ := given_split b h.2.2.1 r h.2.1 h.score
  refine ⟨⟨g,p,v,tag u⟩,?_,⟨u,rfl,k,rfl⟩,wt_split k⟩
  have d := (score_split k).1
  have a := k.tag_lt j
  obtain ⟨y,f,_,_,m,_⟩ := k
  rw [List.length_append] at l
  simp only [tickets,mem_sigma,mem_range,mem_product,mem_pool]
  exact ⟨by omega,⟨by omega,y,d⟩,⟨t,f⟩,a⟩

theorem paid_tickets (n s : ℕ) (z : ℝ) :
    (∑ r ∈ tickets n s, fee z (slipOf r)) =
      ∑ g ∈ range (n-s+1),
        (n+1:ℝ)*(2/(1+z))^g * mass z (front g) (n-s-g) * wins z s := by
  rw [tickets,sum_sigma]
  apply sum_congr rfl
  intro g _
  rw [sum_product,wins,mass,mass]
  conv => rhs; lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [slipOf,fee,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,div_pow,one_pow]
  ring

theorem large_saving {z r : ℝ} (hz : 0<z) (hr : 0≤r)
    (n s : ℕ) :
    mass z (defeated s) n≤(n+1:ℝ)^2 * (max (shrink z r) (tilt z r))^(n-s) := by
  have c : mass z (defeated s) n≤∑ u ∈ tickets n s, fee z (slipOf u) := by
    apply charging _ _ (wt z) (fun u => fee z (slipOf u)) (fun w u => records w (slipOf u))
      _ (have_ticket z) (fun a b => decode a b)
    rintro ⟨g,p,v,j⟩ _
    exact mul_nonneg (mul_nonneg (wt_nonneg hz p) (wt_nonneg hz v)) (by positivity)
  rw [paid_tickets] at c
  refine c.trans ?_
  let ρ := max (shrink z r) (tilt z r)
  have f := shrink_pos hz r
  have g := tilt_pos hz r
  have p : 0<ρ := f.trans_le (le_max_left ..)
  calc
    _ ≤ ∑ _i ∈ range (n-s+1), (n+1:ℝ)*ρ^(n-s) := by
      apply sum_le_sum
      intro j hj
      have l := Nat.le_of_lt_succ (mem_range.mp hj)
      have a := front_le hz hr (n-s-j) j
      have b : wins z s ≤ 1 := mass_le_one hz _ _
      have t := mass_nonneg hz (front j) (n-s-j)
      refine (mul_le_of_le_one_right (by positivity) b).trans ?_
      refine (mul_le_mul_of_nonneg_left a (by positivity)).trans ?_
      rw [mul_assoc,← mul_assoc (((2:ℝ)/(1+z))^j),← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ρ^j*ρ^(n-s-j) := mul_le_mul
          (pow_le_pow_left₀ f.le (le_max_left ..) j)
          (pow_le_pow_left₀ g.le (le_max_right ..) _) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add,Nat.add_sub_of_le l]
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,pow_two]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_right (Nat.sub_le n s) 1)) (by positivity)

end

end CollatzAnalysis.Survival
