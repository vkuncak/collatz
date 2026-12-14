import Collatz.DyadicPair
import Collatz.PeakRecords

/-!
# How many rows could still win?

At step $k$ the best $k$-bit start has already reached $3^k-1$.
Fix an extra time allowance $r$. A start which sets a new
record by step $k+r$ must pass **two tests**.

1. At every positive time $i\le k$, its prefix multiplier
   $3^{h_i}/2^i$ exceeds one. Its value must be at least $2^k$,
   so the companion identity leaves no choice.
2. Each fall among the first $k$ steps divides the largest
   possible shifted height by three. Even $r$ perfect rises
   afterwards give back at most $(3/2)^r$. Thus the number
   $e$ of falls must satisfy $3^e<(3/2)^r$.

The two tests (`BandRecord.Growing`, `BandRecord.Room`) combine
in `BandRecord.Possible`. We can use a **shorter** prefix of length $d\le k$.
In particular $d=k-1$ already determines the start within its band.
Theorem `BandRecord.filtered_eq` keeps the baseline and takes
the highest value seen anywhere on the surviving rows. It needs
no assumption about how the rows continue afterwards.
-/

namespace Collatz.BandRecord

open WordGrowth WordComparison WordShape

/-- The multiplier is greater than one on every nonempty prefix. -/
def Growing (d x : Nat) : Prop :=
  ∀ i ≤ d, 0 < i → 2^i < 3^oddCount i x

/-- A strict inequality. Equality would only match the old record. -/
def Room (r e : Nat) : Prop := 3^e*2^r < 3^r

/-- Both tests, using only the first $d$ parity bits. -/
def Possible (d r x : Nat) : Prop := Growing d x ∧ Room r (falls d x)

theorem growing_after {k d x : Nat} (sx : bits k x) (le : d ≤ k)
    (high : ∀ i, 0 < i → i ≤ d → 2^k ≤ walk i x) : Growing d x := by
  intro i top pos
  have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (high i pos top)) (Nat.two_pow_pos i)
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h
    (ceiling_scaled sx.2 (Nat.le_trans top le)))

theorem Room.more {r e s b : Nat} (room : Room r e) (time : r ≤ s) (cost : b ≤ e) :
    Room s b := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le time
  unfold Room at *
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  have l := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^r)
      (Nat.pow_le_pow_right (by decide : 0 < 3) cost)) room
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos v))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem room_of_record {k r x : Nat} (sx : bits k x)
    (big : 3^k ≤ walk (k+r) x) : Room r (falls k x) := by
  have a := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le big) (Nat.two_pow_pos r)
  have h := PeakTail.envelope (walk k x) r
  rw [show walk r (walk k x)=walk (k+r) x from (orbit_add _ _ _ _).symm] at h
  have u := prefix_ceiling sx.2 (Nat.le_refl _)
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at u
  have b := Nat.lt_of_lt_of_le a (Nat.le_trans h (Nat.mul_le_mul_left _ u))
  have e : 3^k = 3^oddCount k x * 3^falls k x := by
    rw [← Nat.pow_add,split_count]
  rw [e,Nat.mul_comm _ (3^falls k x),← Nat.mul_assoc,Nat.mul_comm (2^_) (3^falls k x)] at b
  exact Nat.lt_of_mul_lt_mul_right b

theorem potential {d k r t x : Nat} (hk : 0 < k) (sx : bits k x) (le : d ≤ k)
    (late : k < t) (top : t ≤ k+r) (fresh : Fresh k t) (win : walk t x = M k t) :
    Possible d r x := by
  refine ⟨growing_after sx le (fun i pos ht =>
    outside hk fresh sx win i pos (by omega)),?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt late)
  have eq := before_cut hk (Nat.le_refl _)
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at eq
  have a := fresh _ late
  have b := room_of_record sx (r:=s) (by omega)
  apply b.more (by omega)
  have u := falls_add d (k-d) x
  rw [Nat.add_sub_of_le le] at u
  omega

instance (d : Nat) : DecidablePred (Growing d) := fun x => by
  unfold Growing
  infer_instance

instance (r e : Nat) : Decidable (Room r e) := by
  unfold Room
  infer_instance

instance (d r : Nat) : DecidablePred (Possible d r) := fun x => by
  unfold Possible
  infer_instance

/-- Inspect the surviving rows, retaining the best value at the cut as a floor. -/
def filtered (k d r : Nat) : Nat :=
  max (3^k-1) (bandMax k (fun x => if Possible d r x then height x (k+r) else 0))

theorem filtered_eq {d k : Nat} (hk : 0 < k) (le : d ≤ k) (r : Nat) :
    filtered k d r = runningMax k (k+r) := by
  have eq := before_cut hk (Nat.le_refl _)
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at eq
  obtain ⟨⟨x,sx,e⟩,all⟩ := band_spec hk
    (fun x => if Possible d r x then height x (k+r) else 0)
  unfold filtered
  refine Nat.le_antisymm (Nat.max_le.mpr ⟨?_,?_⟩) ?_
  · have h := (running_spec hk (k+r)).2 k (by omega)
    omega
  · rw [e]
    split
    · exact (band_spec hk (fun y => height y (k+r))).2 _ sx
    exact Nat.zero_le _
  obtain ⟨t,y,top,fresh,sy,win,h⟩ := record_spec hk (k+r)
  by_cases late : k < t
  · have good := potential hk sy le late top fresh win
    have a := all _ sy
    rw [ite_eq_left good] at a
    rw [← h,← win]
    exact Nat.le_trans (Nat.le_trans ((peak_spec y (k+r)).2.1 _ top) a) (Nat.le_max_right _ _)
  have early : M k t ≤ M k k := by
    have f := before_cut hk (show t ≤ k by omega)
    have u := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k-t)
    have v := Nat.mul_le_mul_left (3^t) u
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)] at v
    omega
  exact Nat.le_trans (by omega : runningMax k (k+r) ≤ 3^k-1) (Nat.le_max_left _ _)

end Collatz.BandRecord
