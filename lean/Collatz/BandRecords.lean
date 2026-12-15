import Collatz.BandTrace

/-!
# The two starts that take longest

* **Strict drop.** From 2307338723196512327 the first
  smaller value is 1246121830103419427, at step 87.
* **Visit below $2^{61}$.** From 5140273982168969631
  the first such value is 2182390315691303666, at step 95.

The second record holder already drops below its
own start at time 2. It still takes 93 more steps
to leave the interval. The kernel checks each
witness and the absence of an earlier success
(`Band.drop_example`, `Band.exit_example`).
The large test only has to certify that **every
other input finishes earlier** for the respective
task (`Band.records`).
-/

namespace Collatz.Band

open Wrap

variable {x i t : Nat}

theorem no_early {h x n : Nat} (a : x<L) (c : below h x n=false) (b : i ≤ n) :
    h ≤ orbit (step 64) i x := by
  apply Nat.le_of_not_gt
  intro f
  have u := (below_iff h n a).mpr ⟨i,b,f⟩
  rw [c] at u
  contradiction

set_option maxRecDepth 4000 in
theorem drop_example :
    High lateDrop ∧ orbit (step 64) 87 lateDrop = 1246121830103419427 ∧
    ∀ i < 87, lateDrop ≤ orbit (step 64) i lateDrop := by
  refine ⟨by unfold High;decide,by decide +kernel,fun i h => ?_⟩
  exact no_early (n:=86) (by decide) (by decide +kernel) (by omega)

set_option maxRecDepth 4000 in
theorem exit_example :
    High lateExit ∧ orbit (step 64) 95 lateExit = 2182390315691303666 ∧
    ∀ i < 95, H ≤ orbit (step 64) i lateExit := by
  refine ⟨by unfold High;decide,by decide +kernel,fun i h => ?_⟩
  exact no_early (n:=94) (by decide) (by decide +kernel) (by omega)

theorem records (scan : run 25=true) (a : High x) :
    (x=lateDrop ∨ ∃ i ≤ 86, orbit (step 64) i x < x) ∧
    (x=lateExit ∨ ∃ i ≤ 94, orbit (step 64) i x < H) := by
  have h := verified scan a
  simpa only [both,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    below_iff x 86 a.2,below_iff H 94 a.2] using h

theorem upper_interval (scan : run 25=true) (a : High x) :
    (∃ i ≤ 87, orbit (step 64) i x < x) ∧
      (∃ i ≤ 95, orbit (step 64) i x < H) := by
  obtain ⟨d,b⟩ := records scan a
  constructor
  · rcases d with rfl|⟨i,h,v⟩
    · exact ⟨87,Nat.le_refl _,by rw [drop_example.2.1];decide⟩
    exact ⟨i,by omega,v⟩
  rcases b with rfl|⟨i,h,v⟩
  · exact ⟨95,Nat.le_refl _,by rw [exit_example.2.1];decide⟩
  exact ⟨i,by omega,v⟩

end Collatz.Band
