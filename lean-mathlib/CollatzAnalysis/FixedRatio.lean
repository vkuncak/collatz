import CollatzAnalysis.ChangeCost

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# Freezing the earlier ratio

At a loss the ratio is set to one forever. Until then it
is the best strictly earlier multiplier divided by the
current one. Only improvements and first losses can affect
**any** test made solely on this ratio.
-/

def barrier (w : Word) : ℝ :=
  if Live w then (earlier w:ℝ)/3^ones w else 1

variable {z : ℝ} {w u v : Word}

theorem barrier_mem (w : Word) : barrier w ∈ Set.Icc (0:ℝ) 1 := by
  unfold barrier
  split
  · next h =>
      exact ⟨by positivity, le_of_lt ((div_lt_one (by positivity : (0:ℝ)<3^ones w)).mpr
        (by exact_mod_cast earlier_lt h))⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem below_one (w : Word) : barrier w<1 ↔ Live w := by
  rw [barrier]
  split
  · next h =>
      exact iff_of_true ((div_lt_one (by positivity : (0:ℝ)<3^ones w)).mpr
        (by exact_mod_cast earlier_lt h)) h
  simp_all

theorem barrier_le (u v : Word) : barrier u≤barrier (u++v) := by
  by_cases h : Live (u++v)
  · rw [barrier,barrier,ite_eq_left h,ite_eq_left h.prefix,ones_append,pow_add,mul_comm (3^ones u),
      ← div_div]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr
      ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast earlier_append h))
  rw [show barrier (u++v)=1 by simp [barrier,h]]
  exact (barrier_mem u).2

theorem barrier_changed (u : Word) (i : Bool) :
    Change (u++[i]) ↔ barrier u<barrier (u++[i]) := by
  by_cases h : Live (u++[i])
  · have e : barrier u<barrier (u++[i]) ↔
        earlier u*3^ones [i] < earlier (u++[i]) := by
      rw [barrier,barrier,ite_eq_left h,ite_eq_left h.prefix,ones_append,pow_add,mul_comm (3^ones u),
        ← div_div]
      rw [div_lt_div_iff_of_pos_right (by positivity),lt_div_iff₀ (by positivity)]
      exact_mod_cast Iff.rfl
    exact ⟨fun a => e.mpr (a.resolve_left (fun b => b.1 h)).last,
      fun a => .inr ⟨h,u,i,rfl,e.mp a⟩⟩
  rw [show barrier (u++[i])=1 by simp [barrier,h],below_one]
  exact ⟨fun a => (a.resolve_right (fun b => h b.1)).earlier,
    fun a => .inl ⟨h,u,i,rfl,a⟩⟩

def frozen (m : ℕ) (w : Word) := barrier w=barrier (w.take m)

theorem frozen_short {m : ℕ} (l : w.length≤m) : frozen m w := by
  rw [frozen,List.take_of_length_le l]

theorem frozen_closed (m : ℕ) : PrefixClosed (frozen m) := by
  intro u v h
  by_cases l : u.length≤m
  · exact frozen_short l
  have k := le_of_not_ge l
  rw [frozen,List.take_append_of_le_length k] at h
  refine le_antisymm ((barrier_le u v).trans_eq h) ?_
  have b := barrier_le (u.take m) (u.drop m)
  rwa [List.take_append_drop] at b

theorem frozen_drop (m : ℕ) (u : Word) (i : Bool) :
    flag (frozen m) u-flag (frozen m) (u++[i])≤flag Change (u++[i]) := by
  by_cases c : Change (u++[i])
  · simp only [flag,ite_eq_left c]
    split_ifs <;> norm_num
  have b := le_antisymm (barrier_le u [i]) (le_of_not_gt (mt (barrier_changed u i).mpr c))
  have a : frozen m u → frozen m (u++[i]) := by
    intro h
    by_cases l : m≤u.length
    · rw [frozen,List.take_append_of_le_length l,← b]
      exact h
    exact frozen_short (by simp;omega)
  have e := flag_prefix (frozen_closed m) u [i]
  by_cases k : frozen m u
  · simp [flag,c,k,a k]
  have r : ¬frozen m (u++[i]) := mt (frozen_closed m) k
  simp [flag,c,k,r]

theorem frozen_step (hz : 0<z) (m n : ℕ) :
    mass z (frozen m) n - mass z (frozen m) (n+1) ≤ mass z Change (n+1) := by
  simp_rw [mass_mean hz]
  rw [draw_split hz n 1,draw_split hz n 1,← Law.sub]
  apply Law.mono
  intro u _
  rw [← (draw hz 1).const (flag (frozen m) u),← Law.sub]
  apply Law.mono
  intro v l
  have a : v.length=1 := mem_words.mp l
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp a
  exact frozen_drop m u i

def cost (P : SavingRate z) (a : ℝ) (m : ℕ) := (9+exp P.r)/(1-a)^5*a^(m+1)

theorem frozen_error (P : SavingRate z) {a : ℝ} (ha : 0<a) (la : a<1)
    (c : P.b≤a^5) (m : ℕ) :
    1-share z (frozen m) ≤ cost P a m := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  have h : Tendsto (mass z (frozen m)) atTop (𝓝 (share z (frozen m))) :=
    probability_limit hz (frozen_closed m)
  have e : mass z (frozen m) m=1 := by
    rw [mass_mean hz,← (draw hz m).const 1]
    exact Law.cong _ fun _ l => ite_eq_left (frozen_short (mem_words.mp l).le)
  rw [← e]
  apply tail_sequence (k:=4) h (by positivity) P.positive ha la c _ m
  intro n
  exact (frozen_step hz m n).trans (by simpa using change_bound P (n+1))

theorem frozen_later (hz : 0<z) (m n : ℕ) :
    share z (frozen m)≤mass z (frozen m) n :=
  (probability_anti hz (frozen_closed m)).le_of_tendsto
    (probability_limit hz (frozen_closed m)) n

theorem freeze_rate {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    ∃ C a : ℝ, 0<C ∧ 0<a ∧ a<1 ∧ ∀ m : ℕ, 1-share z (frozen m)≤C*a^(m+1) := by
  obtain ⟨P⟩ := saving_rate hz d
  have f : ContinuousAt (fun t : ℝ => t^5) 1 := by fun_prop
  have g : ∀ᶠ x : ℝ in 𝓝[<] 1, x<1 := self_mem_nhdsWithin
  have l : P.b<(1:ℝ)^5 := by simpa using P.slow
  obtain ⟨a,la,h,k⟩ := (g.and (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds (by norm_num : (0:ℝ)<1)).and (f.eventually (lt_mem_nhds l))))).exists
  have t := sub_pos.mpr la
  exact ⟨_,a,show 0<(9+exp P.r)/(1-a)^5 by positivity,h,la,frozen_error P h la k.le⟩

theorem frozen_limit (hz : 0<z) (d : 0<drift z) :
    Tendsto (fun m => share z (frozen m)) atTop (𝓝 1) := by
  obtain ⟨C,a,_,h,l,b⟩ := freeze_rate hz d
  have f := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))
  have t := f.sub (((tendsto_pow_atTop_nhds_zero_of_lt_one h.le l).mul_const a).const_mul C)
  simp only [zero_mul,mul_zero,sub_zero,← pow_succ] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t f
    (fun n => sub_le_comm.mpr (b n)) (fun n => (frozen_later hz n n).trans (mass_le_one hz _ _))

end

end CollatzAnalysis.Survival
