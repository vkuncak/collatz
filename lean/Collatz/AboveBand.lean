import Collatz.RecordTree
import Collatz.BinaryRoot

/-!
# Does testing the actual height give a smaller list?

The first prefix test only uses the multiplier. A stronger
test checks that the actual trajectory stays above the top of
the band at every positive time through the cut
(`BandRecord.Above`). This is still necessary to win a
subsequent record.

We can force any active word (`BandRecord.Growing`) of length
$d$ into an example passing this stronger test with $d+7$ bits
(`BandRecord.survivors_lower`). We begin near
the upper end of the new band and force five rises. There
is enough height in reserve to pay for two falls after our
prescribed word. No information about its longer continuation
is needed.
-/

namespace Collatz.BandRecord

open WordGrowth

/-- A row stays above the upper edge for its first $n$ outputs. -/
def Above (k n x : Nat) : Prop :=
  ∀ i ≤ n, 0 < i → 2^k ≤ walk i x

theorem Growing.stay {d x : Nat} (g : Growing d x) (i : Nat) (le : i ≤ d) :
    x ≤ walk i x := by
  by_cases h : i=0
  · subst i; exact Nat.le_refl _
  have a := Nat.mul_le_mul_right x (Nat.le_of_lt (g i le (by omega)))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a (TwoSided.backward i x)) (Nat.two_pow_pos i)

theorem Growing.lift {d z : Nat} (g : Growing d z) (m : Nat) : Growing d (z+2^d*m) := by
  intro i le pos
  have e := (walk_lift i z (2^(d-i)*m)).2
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le] at e
  rw [e]
  exact g i le pos

/-- The five rising inputs begin at $32q-1$, with $3\cdot2^d< q\le4\cdot2^d$. -/
def launch (d y : Nat) :=
  let q := 3*2^d+1+binaryRoot 243 (2^d-y+242) d
  32*q-1

theorem launch_spec {d y : Nat} (small : y < 2^d) :
    bits (d+7) (launch d y) ∧ Above (d+7) 5 (launch d y) ∧
    4*2^(d+7) ≤ walk 5 (launch d y) ∧ ∃ m, walk 5 (launch d y)=y+2^d*m := by
  let z := binaryRoot 243 (2^d-y+242) d
  have low : z < 2^d := binaryRoot_lt _ _ _
  obtain ⟨v,f⟩ := binaryRoot_dvd (A:=243) (by decide) (2^d-y+242) d
  change 243*z+(2^d-y+242)=2^d*v at f
  let q := 3*2^d+1+z
  have eq : launch d y+1=2^5*q := by dsimp only [launch,q,z]; omega
  have a : 2^(d+7)=2^d*128 := by rw [Nat.pow_add]
  have b : 2^(d+7-1)=2^d*64 := by rw [show d+7-1=d+6 by omega,Nat.pow_add]
  have rise := (PeakTail.climb (x:=launch d y) (r:=5) ⟨q,eq⟩).1
  have c := odd_run_shift eq
  have first : walk 1 (launch d y) + 1 = 3^1*(16*q) :=
    odd_run_shift (by omega)
  unfold q at eq c first
  refine ⟨⟨by omega,by omega⟩,?_,by omega,⟨728+v,?_⟩⟩
  · intro i le p
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases l : i=0
      · rw [l]; change 2^(d+7) ≤ walk 1 (launch d y); omega
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (rise i le))
  rw [Nat.mul_add,Nat.mul_comm (2^d) 728]
  omega

theorem launch_works {d y : Nat} (small : y < 2^d) (g : Growing d y) :
    bits (d+7) (launch d y) ∧ Above (d+7) (d+7) (launch d y) ∧
      walk 5 (launch d y) % 2^d = y := by
  obtain ⟨sx,early,high,m,e⟩ := launch_spec small
  have u : Growing d (walk 5 (launch d y)) := by rw [e]; exact g.lift _
  refine ⟨sx,?_,by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]⟩
  have mid (i : Nat) (le : i ≤ d) :
      4*2^(d+7) ≤ walk (5+i) (launch d y) := by
    rw [show walk (5+i) (launch d y) = walk i (walk 5 (launch d y)) from orbit_add _ _ _ _]
    exact Nat.le_trans high (u.stay _ le)
  intro i le pos
  by_cases a : i ≤ 5
  · exact early i a pos
  by_cases b : i ≤ 5+d
  · have c := mid (i-5) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at c
    omega
  let j := 5+d
  have step (t : Nat) : walk t (launch d y) ≤ 2*walk (t+1) (launch d y) := by
    rw [show walk (t+1) (launch d y)=T (walk t (launch d y)) from orbit_succ _ _ _, T]
    split <;> omega
  have m0 : 4*2^(d+7) ≤ walk j (launch d y) := mid d (Nat.le_refl _)
  have := step j
  have := step (j+1)
  rcases (show i=j+1 ∨ i=j+1+1 by unfold j; omega) with f|f <;> rw [f] <;> omega

instance (k n : Nat) : DecidablePred (Above k n) := fun x => by
  unfold Above
  infer_instance

/-- The active residues, with an empty word at length zero. -/
def active (d : Nat) :=
  (List.range' 0 (2^d)).filter (fun x => decide (Growing d x))

/-- Starts passing the actual height test, including the last step. -/
def survivors (k : Nat) :=
  (List.range' (2^(k-1)) (2^(k-1))).filter (fun x => decide (Above k k x))

theorem mem_survivors {k x : Nat} (hk : 0 < k) :
    x ∈ survivors k ↔ bits k x ∧ Above k k x := by
  have h : 2^k = 2^(k-1)+2^(k-1) := by
    conv => lhs; rw [show k=k-1+1 by omega,Nat.pow_succ,Nat.mul_two]
  rw [survivors,List.mem_filter,List.mem_range'_1,decide_eq_true_eq,bits,h]

theorem mem_active {d y : Nat} : y ∈ active d ↔ y < 2^d ∧ Growing d y := by
  simp [active,List.mem_range'_1]

theorem active_eq {d : Nat} (pd : 0 < d) : active d = tree d d := by
  rw [active,tree_eq]
  apply List.filter_congr
  intro y _
  simp only [late_possible pd (Nat.le_refl d)]

theorem survivors_lower (d : Nat) :
    (active d).length ≤ (survivors (d+7)).length := by
  let read (x : Nat) := walk 5 x % 2^d
  have sub : active d ⊆ (survivors (d+7)).map read := by
    intro y hy
    obtain ⟨small,g⟩ := mem_active.mp hy
    obtain ⟨b,h,e⟩ := launch_works small g
    exact List.mem_map.mpr ⟨launch d y,(mem_survivors (by omega)).mpr ⟨b,h⟩,e⟩
  have nd : (active d).Nodup := List.Pairwise.filter _ (List.nodup_range' 1)
  simpa using nd.length_le_of_subset sub

theorem survivors_upper {d : Nat} (pd : 0 < d) :
    (survivors (d+1)).length ≤ (active d).length := by
  have sub : survivors (d+1) ⊆ starts d d := by
    intro x hx
    obtain ⟨sx,h⟩ := (mem_survivors (by omega)).mp hx
    exact mem_starts.mpr ⟨sx,(late_possible pd (Nat.le_refl _)).mpr
      (growing_after sx (by omega) (fun i p t => h _ (by omega) p))⟩
  have nd : (survivors (d+1)).Nodup := List.Pairwise.filter _ (List.nodup_range' 1)
  rw [active_eq pd]
  simpa [starts] using nd.length_le_of_subset sub

end Collatz.BandRecord
