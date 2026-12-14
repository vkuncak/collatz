import Collatz.FirstBand
import Collatz.ArcCount

/-!
# How much height does a long table require?

A long list of distinct integers has a large maximum. The
shortcut forces more. Write $V(t)$ for the number of distinct
states seen through time $t$ from every start below $2^k$.
If the running band maximum $R(k,t)$ is below $32^m$, then
$$
 V(5m+t)-V(5m)\le 29^m+2\cdot27^m .
$$
This bound covers **all** surviving rows together.

Look back $5m$ steps from any of the new states on the left.
The old state is below $32^m$. With at most $3m$ rises we end
below $2\cdot27^m$. With more rises we have at most $29^m$
possible old states, by the same binary weights used in
`BandRecord.many_rises`. Each has only one future. We do not
need the later states to stay below the cutoff.
-/

namespace Collatz.FirstRows

open WordComparison BandRecord

/-- A convenient upper bound on the size of an image after $5m$ steps. -/
def capacity (m : Nat) := 29^m + 2*27^m

def cover (m : Nat) :=
  (((List.range' 0 (32^m)).filter
    (fun z => decide (3*m ≤ oddCount (5*m) z))).map (walk (5*m))) ++ List.range (2*27^m)

theorem cover_size (m : Nat) : (cover m).length ≤ capacity m := by
  rw [cover,List.length_append,List.length_map,List.length_range]
  exact Nat.add_le_add_right (many_rises _) _

theorem in_cover {x m : Nat} (small : x < 32^m) : walk (5*m) x ∈ cover m := by
  apply List.mem_append.mpr
  by_cases g : 3*m ≤ oddCount (5*m) x
  · exact .inl (List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa⟩,decide_eq_true g⟩,rfl⟩)
  exact .inr (List.mem_range.mpr (few_rises small (by omega)))

theorem volume_cap {k t m : Nat} (hk : 0 < k) (low : runningMax k t < 32^m) :
    volume T (2^k) (5*m+t) ≤ volume T (2^k) (5*m) + capacity m := by
  have sub : seen T (2^k) (5*m+t) ⊆ seen T (2^k) (5*m) ++ cover m := by
    intro y h
    obtain ⟨x,i,l,p,rfl⟩ := all_seen.mp h
    apply List.mem_append.mpr
    by_cases z : i ≤ 5*m
    · exact .inl (all_seen.mpr ⟨x,i,l,z,rfl⟩)
    have a : orbit T (i-5*m) x ∈ seen T (2^k) t :=
      all_seen.mpr ⟨x,i-5*m,l,by omega,rfl⟩
    have b := (maximum_iff hk t).mp (Nat.le_refl _) _ a
    have c := in_cover (Nat.lt_of_le_of_lt b low)
    unfold walk at c
    rw [← orbit_add,Nat.sub_add_cancel (by omega)] at c
    exact .inr c
  have u := (unique_seen _ _ _).length_le_of_subset sub
  rw [List.length_append] at u
  exact Nat.le_trans u (Nat.add_le_add_left (cover_size _) _)

theorem volume_growth (f : Nat → Nat) (N s n : Nat) :
    volume f N s + n*width f N (s+n) ≤ volume f N (s+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_left n (width_anti f N (by omega : s+n ≤ s+n+1))
    rw [← Nat.add_assoc,increment,Nat.succ_mul]
    omega

theorem width_cap {k t m : Nat} (hk : 0<k) (low : runningMax k t < 32^m) :
    t * width T (2^k) (5*m+t) ≤ capacity m := by
  have := volume_growth T (2^k) (5*m) t
  have := volume_cap hk low
  omega

/-!
## One low observation certifies boundedness

Suppose $t>29^m+2\cdot27^m$. The preceding result forces
width zero by time $t+5m$ whenever $R(k,t)<32^m$. Hence
all the starts eventually repeat. Conversely, if they
are all bounded, we can choose $m$ with $32^m$ larger
than every value they reach.

Equivalently, in an escaping band the running maximum
must be at least $32^m$ by step $29^m+2\cdot27^m+1$ for
**every** $m$. The bound improves in proportion to the
number of distinct escaping tails in the time inequality
(`FirstRows.Rate.forces_height`).
-/

theorem bounded_of_low {k t m : Nat} (hk : 0<k) (low : runningMax k t < 32^m)
    (long : capacity m < t) : FallClock.BoundedBand k := by
  have e : width T (2^k) (5*m+t) = 0 := by
    have a := width_cap hk low
    apply Classical.byContradiction
    intro h
    have b := Nat.le_mul_of_pos_right t (by omega : 0 < width T (2^k) (5*m+t))
    omega
  apply (band_rate k).mp
  refine ⟨5*m+t,fun j le => ?_⟩
  have := width_anti T (2^k) le
  omega

theorem low_iff {k : Nat} (hk : 0<k) :
    FallClock.BoundedBand k ↔ ∃ m, runningMax k (capacity m+1) < 32^m := by
  constructor
  · rintro ⟨B,h⟩
    have p := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=B))
      (Nat.pow_le_pow_left (by decide : 2 ≤ 32) _)
    obtain ⟨i,x,_,_,sx,w,e⟩ := record_spec hk (capacity B+1)
    exact ⟨B,by rw [← e,← w]; exact Nat.lt_of_le_of_lt (h _ sx _) p⟩
  rintro ⟨m,low⟩
  exact bounded_of_low hk low (Nat.lt_succ_self _)

theorem Rate.forces_height {k t m a : Nat} (hk : 0<k) (u : Rate T (2^k) a)
    (h : capacity m < t*a) : 32^m ≤ runningMax k t :=
  Nat.le_of_not_gt fun low => Nat.not_le_of_gt h
    (Nat.le_trans (Nat.mul_le_mul_left _ (u.lower _)) (width_cap hk low))

end Collatz.FirstRows
