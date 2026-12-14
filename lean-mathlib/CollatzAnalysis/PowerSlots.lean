import CollatzAnalysis.PowerWords

/-!
# Upper and lower comparisons in one column

At each length i a word w has exactly d slots when N = d·2^i.
All slots give the upper bound. In the other direction we keep
the upper half of the slots and the words obeying the credit rule.
Their endpoints are distinct, even across different rise counts.
-/

namespace CollatzAnalysis.Powers

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset
open scoped Classical

noncomputable def mass (p : ℝ) (S : Finset ℕ) := ∑ y ∈ S, (y:ℝ)^p

noncomputable def scale (p : ℝ) (N : ℕ) := (N:ℝ) * (N:ℝ)^p

noncomputable def total (p : ℝ) (N t : ℕ) := mass p (destinations N t)

theorem mass_mono {S U : Finset ℕ} (p : ℝ) (i : S ⊆ U) : mass p S ≤ mass p U :=
  sum_le_sum_of_subset_of_nonneg i fun _ _ _ => by positivity

theorem total_mono {N M i j : ℕ} (p : ℝ) (a : N≤M) (c : i≤j) :
    total p N i ≤ total p M j := by
  apply mass_mono
  intro y e
  rw [destinations,List.mem_toFinset,all_seen] at *
  obtain ⟨x,l,u,v,rfl⟩ := e
  exact ⟨x,l,u.trans_le a,v.trans c,rfl⟩

theorem scale_mul (p : ℝ) (a b : ℕ) : scale p (a*b) = scale p a * scale p b := by
  simp only [scale,Nat.cast_mul,Real.mul_rpow (by positivity : 0≤(a:ℝ)) (by positivity : 0≤(b:ℝ))]
  ring

theorem scale_step (p : ℝ) (d i : ℕ) :
    scale p (d*2^i) * factor p ^ i = scale p d * (1+(3:ℝ)^p)^i := by
  rw [scale_mul,mul_assoc]
  congr 1
  rw [scale,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ),
    Real.rpow_mul_natCast (by norm_num),← mul_pow,← mul_pow,factor,mul_div_cancel₀ _ (by positivity)]

theorem powered (p : ℝ) (d h : ℕ) :
    ((3^h*d:ℕ):ℝ)^p = (d:ℝ)^p*((3:ℝ)^p)^h := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num),mul_comm (h:ℝ),Real.rpow_mul_natCast (by norm_num),mul_comm]

def pack (i d : ℕ) := ((words i) ×ˢ range d).image fun a => endpoint a.1 a.2

theorem pack_mem {x i d : ℕ} (e : x<d*2^i) : orbit T i x ∈ pack i d := by
  obtain ⟨w,l,p⟩ := path_word x i
  obtain ⟨j,q,r⟩ := p.slot (show x<2^w.length*d by rwa [l,mul_comm])
  exact mem_image.mpr ⟨(w,j),mem_product.mpr ⟨mem_words.mpr l,mem_range.mpr q⟩,r.symm⟩

theorem pack_upper {p : ℝ} (hp : 0≤p) (d i : ℕ) :
    mass p (pack i d) ≤ scale p (d*2^i) * factor p ^ i := by
  rw [scale_step]
  unfold mass pack
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  calc
    _ ≤ ∑ a ∈ (words i) ×ˢ range d, ((3^ones a.1*d:ℕ):ℝ)^p := by
        apply sum_le_sum
        intro ⟨w,j⟩ e
        have h : j<d := mem_range.mp (mem_product.mp e).2
        apply Real.rpow_le_rpow (by positivity) _ hp
        exact_mod_cast (endpoint_bounds w j).2.le.trans (Nat.mul_le_mul_left _ h)
    _ = _ := by
        rw [sum_product]
        simp only [powered,sum_const,card_range,nsmul_eq_mul,← mul_sum,all_words,scale,mul_assoc]

def pick (b : ℕ) (a : Word × ℕ) := endpoint a.1 (b+a.2)

theorem picked {b j : ℕ} {w : Word} (h : j<b) :
    3^ones w*b ≤ pick b (w,j) ∧ pick b (w,j) < 3^ones w*(2*b) := by
  have f := endpoint_bounds w (b+j)
  exact ⟨(Nat.mul_le_mul_left _ (Nat.le_add_right b j)).trans f.1,
    f.2.trans_le (Nat.mul_le_mul_left _ (by omega))⟩

theorem ordered {a b h : ℕ} (e : a<h) : 3^a*(2*b) ≤ 3^h*b := by
  apply le_trans _ (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<3) e))
  rw [pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem distinct {b i : ℕ} :
    Set.InjOn (pick b) ↑(safe 0 i ×ˢ range b) := by
  rintro ⟨v,k⟩ e ⟨w,j⟩ f l
  obtain ⟨a,kb⟩ := mem_product.mp e
  obtain ⟨c,jb⟩ := mem_product.mp f
  obtain ⟨d,g⟩ := mem_filter.mp a
  obtain ⟨u,q⟩ := mem_filter.mp c
  have o : ones v=ones w := by
    have m := picked (w:=v) (mem_range.mp kb)
    have n := picked (w:=w) (mem_range.mp jb)
    dsimp only at m n
    rcases lt_trichotomy (ones v) (ones w) with h|h|h
    · have := ordered (b:=b) h
      omega
    · exact h
    have := ordered (b:=b) h
    omega
  obtain ⟨p,r⟩ := endpoint_unique g q ((mem_words.mp d).trans (mem_words.mp u).symm) o l
  exact Prod.ext p (Nat.add_left_cancel r)

theorem picked_lower {p : ℝ} (hp : 1≤p) (b i : ℕ) :
    scale p b * (1+3^p)^i / 5 ≤ total p (b*2^(i+1)) i := by
  have u : 3 ≤ (3:ℝ)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hp
  have sub : ((safe 0 i ×ˢ range b).image (pick b)) ⊆ destinations (b*2^(i+1)) i := by
    intro y e
    obtain ⟨⟨w,j⟩,m,rfl⟩ := mem_image.mp e
    have h := mem_words.mp (mem_filter.mp (mem_product.mp m).1).1
    have k : j<b := mem_range.mp (mem_product.mp m).2
    have z := endpoint_seen (w:=w) (t:=i) (b:=2*b) h.le (show b+j<2*b by omega)
    rw [h,show 2^i*(2*b)=b*2^(i+1) by ring] at z
    exact List.mem_toFinset.mpr z
  refine le_trans ?_ (mass_mono p sub)
  rw [mass,sum_image distinct]
  calc
    _ ≤ scale p b * ∑ w ∈ safe 0 i, (3^p)^ones w := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (safe_share u i) (by unfold scale; positivity)
    _ = ∑ a ∈ safe 0 i ×ˢ range b, ((3^ones a.1*b:ℕ):ℝ)^p := by
        rw [sum_product]
        simp only [powered,sum_const,card_range,nsmul_eq_mul,← mul_sum,scale,mul_assoc]
    _ ≤ _ := by
        apply sum_le_sum
        intro ⟨w,j⟩ e
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        exact_mod_cast (picked (w:=w) (mem_range.mp (mem_product.mp e).2)).1

end CollatzAnalysis.Powers
