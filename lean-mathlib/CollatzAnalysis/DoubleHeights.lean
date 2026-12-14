import CollatzAnalysis.LastStepBound

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# The full histogram with two falls

Every height has at most two witnesses in this layer.
Thus the difference between the number of starts and
the number of heights counts exactly the double heights.
-/

theorem mult_sum (d h : ℕ) :
    ∑ y ∈ heights d h, mult d h y = (h+d).choose d := by
  have r : ∀ u ∈ lists d h, output d u ∈ heights d h :=
    fun _ e => mem_image_of_mem _ e
  simpa [mult,list_size] using sum_fiberwise_of_maps_to r (fun _ => (1:ℕ))

theorem two_mult (h y : ℕ) : mult 2 h y ≤ 2 := by
  by_contra! e
  obtain ⟨u,p,v,q,w,r,a,b,c⟩ := two_lt_card.mp e
  have same : ∀ u ∈ lists 2 h, ∀ v ∈ lists 2 h, output 2 u = output 2 v → pass u v 0 := by
    intro s hs t ht f
    obtain ⟨ls,x⟩ := mem_lists.mp hs
    obtain ⟨lt,z⟩ := mem_lists.mp ht
    exact (test_output x z (ls.trans lt.symm)).mpr f
  obtain ⟨hu,x⟩ := mem_filter.mp p
  obtain ⟨hv,z⟩ := mem_filter.mp q
  obtain ⟨hw,t⟩ := mem_filter.mp r
  obtain ⟨l,X⟩ := mem_lists.mp hu
  obtain ⟨m,Y⟩ := mem_lists.mp hv
  obtain ⟨n,Z⟩ := mem_lists.mp hw
  exact (triple_two X Y Z (l.trans m.symm) (m.trans n.symm)
    (same _ hu _ hv (x.trans z.symm)) (same _ hv _ hw (z.trans t.symm))
    (same _ hu _ hw (x.trans t.symm))).elim a (fun f => f.elim c b)

theorem two_loss (h : ℕ) : (heights 2 h).card + h = (h+2).choose 2 := by
  rw [through_three (b:=1) (by decide),ceiling,
    show h+2=(h+1)+1 by rfl,Nat.choose_succ_succ (h+1) 1,Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one]
  omega

theorem double_count (h : ℕ) : histogram 2 2 h = h := by
  have e : ∑ y ∈ heights 2 h, mult 2 h y =
      (heights 2 h).card + histogram 2 2 h := by
    calc
      _ = ∑ y ∈ heights 2 h, (1 + if mult 2 h y=2 then 1 else 0) := by
        apply sum_congr rfl
        intro y hy
        have := mult_pos hy
        have := two_mult h y
        split <;> omega
      _ = _ := by simp [sum_add_distrib,histogram]
  rw [mult_sum,← two_loss] at e
  exact (Nat.add_left_cancel e).symm

theorem single_count (h : ℕ) : histogram 2 1 h + 2*h = (h+2).choose 2 := by
  have e : histogram 2 1 h + histogram 2 2 h = (heights 2 h).card := by
    unfold histogram
    have g : ((heights 2 h).filter fun y => mult 2 h y=2) =
        ((heights 2 h).filter fun y => ¬ mult 2 h y=1) := by
      ext y
      simp only [mem_filter,and_congr_right_iff]
      intro hy
      have := mult_pos hy
      have := two_mult h y
      omega
    rw [g,card_filter_add_card_filter_not]
  rw [double_count] at e
  have := two_loss h
  omega

end

end CollatzAnalysis.Collisions
