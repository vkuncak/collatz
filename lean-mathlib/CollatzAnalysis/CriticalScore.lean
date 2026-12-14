import CollatzAnalysis.LossSeries

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# The score remaining at criticality

The survival probability tends to zero at critical bias.
Give a word still in play the extra weight $1+S_n$,
where $S_n$ is its log multiplier in bits. The extra
one covers the largest possible fall. At zero drift
the score has mean increment zero. Discarding a child
of a live word therefore removes a nonnegative amount,
including when it crosses the zero barrier.

The total left at time $n$ decreases. The main question
is whether a positive amount remains in the limit.
-/

def credit (P : Word → Prop) (w : Word) := flag P w*(1+score w)
def assets (z : ℝ) (P : Word → Prop) (n : ℕ) :=
  ∑ w ∈ pool P n, wt z w*(1+score w)
def capital (z : ℝ) := assets z Live
def reserve (z : ℝ) := ⨅ n, capital z n

variable {z : ℝ}

theorem assets_mean (hz : 0<z) (P : Word → Prop) (n : ℕ) :
    assets z P n=(draw hz n).mean (credit P) := by
  rw [assets,pool,sum_filter,Law.mean]
  apply sum_congr rfl
  intro w h
  change (if P w then wt z w*(1+score w) else 0) = (draw hz n).mass w*credit P w
  simp only [wt,draw,mem_words.mp h,credit,flag]
  split <;> ring

theorem credit_nonneg {P : Word → Prop} (h : ∀ w, P w → Ballot w) (w : Word) :
    0≤credit P w := by
  rw [credit,flag]
  split
  · next g => rw [one_mul];linarith [score_nonneg (h _ g)]
  rw [zero_mul]

theorem score_mean (hz : 0<z) (d : drift z=0) :
    (draw hz 1).mean score=0 := by
  rw [draw_step,draw_zero,draw_zero,score_fall,score_rise]
  rw [drift_eq hz] at d
  exact (show (-1+z*(kappa-1))/(1+z)=(z*(kappa-1)-1)/(1+z) by ring).trans d

theorem prefix_price {P : Word → Prop} (p : PrefixClosed P)
    (h : ∀ w, P w → Ballot w) (w : Word) (i : Bool) :
    credit P (w++[i])≤credit P w+flag P w*score [i] := by
  rw [credit,credit,score_append]
  by_cases a : P w
  · simp only [flag,a,ite_true,one_mul]
    split
    · linarith
    have b : -1≤score [i] := by cases i <;> simp; linarith [kappa_bounds.1]
    linarith [score_nonneg (h _ a)]
  have b : ¬P (w++[i]) := fun g => a (p g)
  simp [flag,b,a]

theorem credit_mean {P : Word → Prop} (hz : 0<z) (d : drift z=0)
    (p : PrefixClosed P) (h : ∀ w, P w → Ballot w) (w : Word) :
    (draw hz 1).mean (fun u => credit P (w++u))≤credit P w := by
  calc
    _ ≤ (draw hz 1).mean (fun u => credit P w+flag P w*score u) := by
      apply Law.mono
      intro u l
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (mem_words.mp l)
      exact prefix_price p h w i
    _ = _ := by rw [Law.add,Law.const,Law.lmul,score_mean hz d,mul_zero,add_zero]

theorem assets_anti {P : Word → Prop} (hz : 0<z) (d : drift z=0)
    (p : PrefixClosed P) (h : ∀ w, P w → Ballot w) : Antitone (assets z P) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [assets_mean hz,assets_mean hz,draw_split]
  exact Law.mono _ (fun w _ => credit_mean hz d p h w)

theorem capital_anti (hz : 0<z) (d : drift z=0) : Antitone (capital z) :=
  assets_anti hz d live_closed (fun _ g => g.ballot)

theorem capital_nonneg (hz : 0<z) (n : ℕ) : 0≤capital z n := by
  rw [capital,assets_mean hz]
  exact Law.ge _ (fun _ _ => credit_nonneg (fun _ g => g.ballot) _)

theorem capital_limit (hz : 0<z) (d : drift z=0) :
    Tendsto (capital z) atTop (𝓝 (reserve z)) := by
  apply tendsto_atTop_ciInf (capital_anti hz d)
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact capital_nonneg hz n

theorem ballot_closed : PrefixClosed Ballot := fun h => h.prefix

def positivePart (w : Word) := flag Ballot w*score w

theorem ballot_step (w : Word) (i : Bool) :
    positivePart w+flag Ballot w*score [i]≤positivePart (w++[i]) := by
  unfold positivePart
  rw [flag,flag,snoc_ballot,score_append]
  by_cases b : Ballot w
  · simp only [b,ite_true,true_and,one_mul]
    split <;> linarith
  simp [b]

theorem ballot_mono (hz : 0<z) (d : drift z=0) :
    Monotone (fun n => (draw hz n).mean positivePart) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [draw_split]
  apply Law.mono
  intro w _
  calc
    _ = (draw hz 1).mean (fun u => positivePart w+flag Ballot w*score u) := by
      rw [Law.add,Law.const,Law.lmul,score_mean hz d,mul_zero,add_zero]
    _ ≤ _ := by
      apply Law.mono
      intro u l
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (mem_words.mp l)
      exact ballot_step w i

theorem ballot_start (hz : 0<z) :
    (draw hz 1).mean positivePart=riseChance z*(kappa-1) := by
  have a : Ballot [] := by
    intro u v h
    have : u=[] := (List.append_eq_nil_iff.mp h.symm).1
    simp [this,ones]
  have t : Ballot [true] := (snoc_ballot [] true).mpr
    ⟨a,by simp;linarith [kappa_bounds.1]⟩
  have f : ¬Ballot [false] := fun h => by have := score_nonneg h;norm_num at this
  rw [draw_step,draw_zero,draw_zero]
  simp only [positivePart,flag,t,f,ite_false,ite_true,zero_mul,one_mul,zero_add,score_rise]
  rw [riseChance];ring

theorem ballot_assets (hz : 0<z) (d : drift z=0) (n : ℕ) :
    riseChance z*(kappa-1)≤assets z Ballot (1+n) := by
  rw [← ballot_start hz,assets_mean hz]
  refine (ballot_mono hz d (Nat.le_add_right 1 n)).trans ?_
  apply Law.mono
  intro w _
  unfold positivePart credit flag
  split <;> linarith

end

end CollatzAnalysis.Survival
