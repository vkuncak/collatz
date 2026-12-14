import Collatz.ArcCount

/-!
# A total correction independent of the length

Let $x_i=T^i(x)$ for $0\le i\le t$ and $B=2^t x_t$. Replace
the first $i$ steps by their exact values and use only the
multipliers on the rest. After clearing denominators, this gives
a sequence from $3^h x$ up to $B$,
$$
     A_i=2^i\,3^{h_i}x_i ,
$$
where $h_i$ counts odd inputs from $i$ onwards. The difference
$c_i=A_{i+1}-A_i$ is zero at an even input. At an odd input,
$c_i=2^i 3^{h_i-1}$. In either case $x_i c_i\le B$.
So we can pay for the added ones with a sum of integer charges
(`BandRecord.charges`).

For any list of distinct inputs on this path beginning at size
$32^m$, group them by size. The group $[32^m,32^{m+1})$
contains at most $4\cdot29^{m+1}$ of them. Thus this group
costs at most $116(29/32)^m B$. Summing the geometric series
starting there gives
$$
           3\cdot32^m \sum_i c_i\le3712\cdot29^m B .
$$
All sums actually used in the proof are finite. We will apply
this at $m=100$, where the right side allows less than one tenth
of the endpoint. The estimate gets better as the floor rises.
-/

namespace Collatz.BandRecord

open WordGrowth FallClock

set_option exponentiation.threshold 512

private def value (t x i : Nat) :=
  2^i * (3^(oddCount (t-i) (walk i x)) * walk i x)

private theorem value_le {t x i : Nat} (le : i ≤ t) :
    value t x i ≤ 2^t * walk t x := by
  have h := Nat.mul_le_mul_left (2^i) (TwoSided.backward (t-i) (walk i x))
  rw [← Nat.mul_assoc (2^i) (2^(t-i)),← Nat.pow_add,
      show walk (t-i) (walk i x) = walk (i+(t-i)) x from (orbit_add _ _ _ _).symm,
      Nat.add_sub_of_le le] at h
  exact h

private theorem increase {t x i : Nat} (lt : i < t) :
    value t x (i+1) = value t x i +
      2^i * (3^oddCount (t-(i+1)) (walk (i+1) x) * (walk i x % 2)) := by
  let z := walk i x
  let r := oddCount (t-(i+1)) (walk (i+1) x)
  have u : oddCount (t-i) (walk i x) = z%2+r := by
    rw [show t-i=t-(i+1)+1 by omega, oddCount,
      show T (walk i x) = walk (i+1) x from (orbit_succ _ _ _).symm]
  have step : 2*walk (i+1) x = 3^(z%2)*z + z%2 := by
    rw [show walk (i+1) x = T z from orbit_succ _ _ _]
    rcases Nat.mod_two_eq_zero_or_one z with e|e <;> rw [e,T] <;> split <;> simp <;> omega
  unfold value
  rw [u,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm 2,step,
      Nat.pow_add,Nat.mul_add (3^r),Nat.mul_add (2^i)]
  ac_rfl

/-- Charge attached to the input at time $i$ after clearing $t$ denominators. -/
def charge (t x i : Nat) := value t x (i+1) - value t x i

theorem charge_le {t x i : Nat} (lt : i<t) :
    walk i x * charge t x i ≤ 2^t * walk t x := by
  have e := increase (x:=x) lt
  have h := value_le (x:=x) (i:=i+1) lt
  let z := walk i x
  let f := 2^i * 3^oddCount (t-(i+1)) (walk (i+1) x)
  have a : value t x (i+1) = f * (2*walk (i+1) x) := by
    unfold f value
    rw [Nat.pow_succ]
    ac_rfl
  rw [charge,e,Nat.add_sub_cancel_left,← Nat.mul_assoc (2^i), Nat.mul_left_comm]
  rw [a] at h
  refine Nat.le_trans (Nat.mul_le_mul_left f ?_) h
  rw [show walk (i+1) x = T z from orbit_succ _ _ _]
  change z*(z%2) ≤ 2*T z
  rcases Nat.mod_two_eq_zero_or_one z with p|p <;> rw [p,T] <;> split <;> simp <;> omega

theorem charges (t x : Nat) :
    3^oddCount t x*x + ((List.range t).map (charge t x)).sum = 2^t * walk t x := by
  have go (j : Nat) (le : j ≤ t) :
      value t x 0 + ((List.range j).map (charge t x)).sum = value t x j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
          ← Nat.add_assoc, ih (by omega),charge, increase (x:=x) (show j<t by omega)]
      omega
  simpa only [value, Nat.sub_zero, Nat.sub_self, Nat.pow_zero, Nat.one_mul,
    show walk 0 x = x by rfl, show oddCount 0 (walk t x)=0 by rfl] using go t (Nat.le_refl _)

private theorem sum_split (a : Nat → Nat) (p : Nat → Bool) (l : List Nat) :
    (l.map a).sum = ((l.filter p).map a).sum + ((l.filter (fun i => !p i)).map a).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : p i <;> simp only [List.map_cons,List.sum_cons,
      List.filter_cons,h,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,
      ite_false] <;> omega

private theorem pay {a : Nat → Nat} {U B : Nat}
    (L : List Nat) (each : ∀ i ∈ L, U * a i ≤ B) :
    U*(L.map a).sum ≤ L.length*B := by
  induction L with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons, Nat.mul_add, Nat.succ_mul,Nat.add_comm _ B]
    exact Nat.add_le_add (each _ (by simp)) (ih (fun j e => each _ (by simp [e])))

/-- Any charges with $x_i c_i\le B$ obey this bound. The list
can select a subset of the input times. -/
theorem geometric {t x B : Nat} (simple : Simple t x)
    (a : Nat → Nat) (each : ∀ i, i<t → walk i x * a i ≤ B)
    {m d : Nat} {L : List Nat} (nd : L.Nodup)
    (size : ∀ i ∈ L, i<t ∧ 32^m ≤ walk i x ∧ walk i x < 32^(m+d)) :
    3*(32^m * (L.map a).sum) ≤ 3712*(29^m * B) := by
  induction d generalizing m L with
  | zero =>
    cases L with
    | nil => simp
    | cons i l =>
      have := size i (by simp)
      simp only [Nat.add_zero] at this
      omega
  | succ d ih =>
    let p (i : Nat) := decide (walk i x < 32^(m+1))
    let l := L.filter p
    let r := L.filter (fun i => !p i)
    have nl : l.Nodup := List.Nodup.sublist List.filter_sublist nd
    have nr : r.Nodup := List.Nodup.sublist List.filter_sublist nd
    have cnt : l.length ≤ 4*29^(m+1) := by
      refine count_small simple nl ?_
      intro i hi
      obtain ⟨mem,h⟩ := List.mem_filter.mp hi
      exact ⟨(size i mem).1, of_decide_eq_true h⟩
    have left : 32^m * (l.map a).sum ≤ 4*29^(m+1)*B := by
      refine Nat.le_trans (pay l ?_) (Nat.mul_le_mul_right _ cnt)
      intro i hi
      obtain ⟨j,lo,_⟩ := size i (List.mem_filter.mp hi).1
      exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (each _ j)
    have right : 3*(32^(m+1) * (r.map a).sum) ≤ 3712*(29^(m+1) * B) := by
      refine ih nr ?_
      intro i hi
      obtain ⟨mem,h⟩ := List.mem_filter.mp hi
      obtain ⟨j,_,big⟩ := size i mem
      simp only [p,Bool.not_eq_true',decide_eq_false_iff_not] at h
      rw [show m+1+d=m+(d+1) by omega]
      exact ⟨j,by omega,big⟩
    rw [Nat.pow_succ',Nat.mul_assoc 4,Nat.mul_assoc 29] at left
    rw [Nat.pow_succ',Nat.pow_succ', Nat.mul_assoc 32,Nat.mul_assoc 29] at right
    rw [sum_split a p, Nat.mul_add]
    change 3*(32^m*(l.map a).sum+32^m*(r.map a).sum) ≤ _
    omega

/-!
## Removing the assumption in a whole range

Take $m=100$. For **every** $k\ge500$ the inputs after the
first step of a record path are at least $2^{500}=32^{100}$.
The earlier correction hypothesis (`BandRecord.ArcBound`)
now follows by a single integer comparison. There is no bound on
the number of falls, the time, or the target height.

For $71\le k<500$ the earlier written estimate uses a finer
count at smaller sizes. The theorem here needs no numerical
table from that argument. The value 500 is a convenient
place to apply the elementary geometric sum.
-/

private theorem below_sum {n : Nat} {L : List Nat} (h : n ∈ L) : n ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons i l ih =>
    rw [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with e|e
    · omega
    · have := ih e
      omega

theorem total_charge {m x t : Nat} (floor : ∀ i, i<t → 32^m ≤ walk i x)
    (sp : Simple t x) :
    3*(32^m * ((List.range t).map (charge t x)).sum) ≤
      3712*(29^m * (2^t * walk t x)) := by
  refine geometric sp (charge t x) (fun i hi => charge_le hi)
    (d:=((List.range t).map (fun i => walk i x)).sum) List.nodup_range ?_
  intro i mem
  have le := below_sum (List.mem_map.mpr ⟨i,mem,rfl⟩ :
    walk i x ∈ (List.range t).map (fun j => walk j x))
  exact ⟨List.mem_range.mp mem, floor i (List.mem_range.mp mem),
    Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.le_add_left _ m)) (Nat.lt_pow_self (by decide))⟩

theorem arc_at_500 : ArcBound (2^500) := by
  intro x t lo sp
  rw [show 2^500 = 32^100 by decide +kernel] at lo
  have e := total_charge (m:=100) lo sp
  have q := charges t x
  have enough : 10*(3712*29^100) ≤ 3*32^100 := by decide +kernel
  let B := 2^t * walk t x
  let C := ((List.range t).map (charge t x)).sum
  have ok : (3712*29^100)*(10*C) ≤ (3712*29^100)*B := by
    rw [Nat.mul_left_comm,← Nat.mul_assoc 10]
    refine Nat.le_trans (Nat.mul_le_mul_right _ enough) ?_
    rw [Nat.mul_assoc 3,Nat.mul_assoc 3712]
    exact e
  have p : 0<3712*29^100 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have h := Nat.le_of_mul_le_mul_left ok p
  unfold C B at h
  omega

theorem all_depths {k : Nat} (hk : 500 ≤ k) (b : Nat) :
    Aligned k b :=
  aligned_all (by omega) (Nat.pow_le_pow_right (by decide) hk) arc_at_500 b

theorem first_peak_any_depth {k b : Nat} (hk : 500 ≤ k)
    (high : ∀ j, j < b → peakMax k j < peakMax k b) :
    ∃ t, (t = latest k b ∨ t+1 = latest k b) ∧ M k t = peakMax k b ∧
      ∀ i, i < t → M k i < peakMax k b :=
  first_peak (by omega) (record_bound (by omega)
    (Nat.pow_le_pow_right (by decide) hk) arc_at_500) high

end Collatz.BandRecord
