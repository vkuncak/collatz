import Collatz.Sums
import Collatz.Rank
import Collatz.Threes

/-!
# Searching for a cheap representation

For a positive integer $x$, how few bits suffice with **at most** $d+1$
positive terms (`DigitCost.least`)? Start with one term. Strip **all** factors
of two and three. If the remaining cofactor is $c>1$, the least cost is the
bit length of $c-1$. For $c=1$ it is zero. This amounts to rounding $\log_2 c$
up.

To allow one more term, try every split $x=i+(x-i)$ with $0<i<x$ and pay for
$i$ as one term. Recurse only on the remainder. The algorithm finds a
representation at its reported cost (`DigitCost.attain`), and none of the
allowed representations has a smaller cost (`DigitCost.optimal`).
-/

namespace Collatz.DigitCost

open CollatzAnalysis

theorem twos_ge {x d : Nat} (hp : 0 < x) : d ≤ twos x ↔ 2^d ∣ x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ']
    by_cases h : x%2=0
    · have z : x = 2*(x/2) := by omega
      rw [twos,ite_eq_right (by omega),ite_eq_left h,Nat.succ_le_succ_iff,ih (by omega)]
      rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 2) (b:=2^d) (c:=x/2),← z]
    · rw [twos,ite_eq_right (by omega),ite_eq_right h]
      constructor
      · omega
      · intro dv
        exact (h (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans
          (Nat.dvd_mul_right 2 (2^d)) dv))).elim

/-- For positive $x$, the largest divisor of $x$ whose only prime factors are 2 and 3. -/
def smooth (x : Nat) := 2^twos x * 3^threes x

/-- Remove every factor of 2 and 3 from a positive input. -/
def rest (x : Nat) := x / smooth x

/-- The least nonnegative integer $b$ with $u\le2^b$. In particular, 1 costs no bits. -/
def bitCost (u : Nat) := if u ≤ 1 then 0 else (u-1).log2+1

/-- The bit cost of the cofactor left after removing the powers of 2 and 3. -/
def single (x : Nat) := bitCost (rest x)

/-- Record the two valuations, remaining cofactor and bit cost of an input as one term. -/
def strip (x : Nat) : Column := ⟨twos x,threes x,rest x,single x⟩

theorem stripped {x : Nat} (p : 0 < x) :
    smooth x * rest x = x ∧ 0 < rest x := by
  have cop : Nat.Coprime (2^twos x) (3^threes x) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have d : smooth x ∣ x := cop.mul_dvd_of_dvd_of_dvd
    ((twos_ge p).mp (Nat.le_refl _)) ((threes_ge p).mp (Nat.le_refl _))
  have h : smooth x * rest x = x := Nat.mul_div_cancel' d
  exact ⟨h,Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at h; omega)⟩

theorem bits_iff (u n : Nat) : bitCost u ≤ n ↔ u ≤ 2^n := by
  rw [bitCost]
  split
  · have := Nat.two_pow_pos n
    omega
  · exact (Nat.log2_lt (show u-1 ≠ 0 by omega)).trans (by omega)

theorem strip_valid {x : Nat} (p : 0 < x) : (strip x).valid ∧ (strip x).val = x :=
  ⟨⟨(stripped p).2,(bits_iff (rest x) (single x)).mp (Nat.le_refl _)⟩,(stripped p).1⟩

theorem value_pos {a : Column} (v : a.valid) : 0 < a.val :=
  Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0 < 3))) v.1

theorem single_le {a : Column} (v : a.valid) : single a.val ≤ a.cost := by
  have p := value_pos v
  have d : 2^a.two * 3^a.three ∣ a.val := Nat.dvd_mul_right _ _
  have lo := (twos_ge p).mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) d)
  have hi := (threes_ge p).mpr (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)
  have div : 2^a.two * 3^a.three ≤ smooth a.val := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) lo) (Nat.pow_le_pow_right (by decide) hi)
  have bound : rest a.val ≤ a.core := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.two_pow_pos a.two)
      (Nat.pow_pos (by decide : 0 < 3) (n:=a.three)))
    exact Nat.le_trans (Nat.mul_le_mul_right _ div) (Nat.le_of_eq (stripped p).1)
  exact (bits_iff _ _).mpr (Nat.le_trans bound v.2)

/-!
## Taking the minimum

The parameter $d$ in `least d x` counts extra terms. In other
words it allows **at most $d+1$ terms**. The fallback is the
single term $x$. There is no need to split below one.
-/

/-- Take the minimum of the initial bound and the values at positive indices up to
the given cutoff. -/
def scan (base : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => base
  | n+1 => min (scan base f n) (f (n+1))

theorem scan_spec (base : Nat) (f : Nat → Nat) (n : Nat) :
    scan base f n ≤ base ∧
    (∀ i, 1 ≤ i → i ≤ n → scan base f n ≤ f i) ∧
    (scan base f n = base ∨ ∃ i, 1 ≤ i ∧ i ≤ n ∧ scan base f n = f i) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,by intros; omega,.inl rfl⟩
  | succ n ih =>
    rw [scan]
    refine ⟨Nat.le_trans (Nat.min_le_left _ _) ih.1,?_,?_⟩
    · intro i lo hi
      by_cases h : i ≤ n
      · exact Nat.le_trans (Nat.min_le_left _ _) (ih.2.1 i lo h)
      rw [show i=n+1 by omega]
      exact Nat.min_le_right _ _
    · by_cases h : scan base f n ≤ f (n+1)
      · rw [Nat.min_eq_left h]
        rcases ih.2.2 with b|⟨i,lo,hi,eq⟩
        · exact .inl b
        exact .inr ⟨i,lo,by omega,eq⟩
      exact .inr ⟨n+1,by omega,Nat.le_refl _,Nat.min_eq_right (by omega)⟩

/-- The minimum total cofactor cost for expressing a positive $x$ as a sum of at
most $d+1$ positive terms. -/
def least : Nat → Nat → Nat
  | 0, x => single x
  | d+1, x => scan (single x) (fun i => single i + least d (x-i)) (x-1)

theorem fallback (d x : Nat) : least d x ≤ single x := by
  cases d with
  | zero => exact Nat.le_refl _
  | succ d => rw [least]; exact (scan_spec _ _ _).1

theorem cut {i x : Nat} (d : Nat) (lo : 0 < i) (lt : i < x) :
    least (d+1) x ≤ single i + least d (x-i) := by
  rw [least]
  exact (scan_spec _ _ _).2.1 i lo (by omega)

theorem attain (d : Nat) {x : Nat} (p : 0 < x) :
    ∃ w : List Column, w.length ≤ d+1 ∧ (∀ a ∈ w, a.valid) ∧
      (w.map Column.val).sum = x ∧ (w.map Column.cost).sum = least d x := by
  induction d generalizing x with
  | zero =>
    refine ⟨[strip x],Nat.le_refl _,?_,?_,?_⟩
    · intro a m
      obtain rfl := List.mem_singleton.mp m
      exact (strip_valid p).1
    · simp [(strip_valid p).2]
    · simp [strip,least]
  | succ d ih =>
    rw [least]
    rcases (scan_spec (single x) (fun i => single i + least d (x-i)) (x-1)).2.2 with
        eq|⟨i,lo,hi,eq⟩
    · refine ⟨[strip x],by simp,?_,?_,?_⟩
      · intro a m
        obtain rfl := List.mem_singleton.mp m
        exact (strip_valid p).1
      · simp [(strip_valid p).2]
      · rw [eq]; simp [strip]
    obtain ⟨w,len,valid,src,pay⟩ := ih (show 0 < x-i by omega)
    refine ⟨strip i::w,by simp only [List.length_cons]; omega,?_,?_,?_⟩
    · intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact (strip_valid lo).1
      exact valid _ m
    · rw [List.map_cons,List.sum_cons,src,(strip_valid lo).2]; omega
    rw [List.map_cons,List.sum_cons,pay,eq]
    rfl

theorem list_pos {w : List Column} (nonempty : w ≠ []) (ok : ∀ a ∈ w, a.valid) :
    0 < (w.map Column.val).sum := by
  cases w with
  | nil => contradiction
  | cons b v =>
    have p := value_pos (ok b List.mem_cons_self)
    rw [List.map_cons,List.sum_cons]
    omega

theorem optimal (d : Nat) {w : List Column} (len : w.length ≤ d+1)
    (ok : ∀ a ∈ w, a.valid) :
    least d (w.map Column.val).sum ≤ (w.map Column.cost).sum := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => simp [least,single,bitCost,rest]
    | cons a v =>
      have p := single_le (ok a List.mem_cons_self)
      have : v=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len; omega)
      simpa [this,least] using p
  | succ d ih =>
    cases w with
    | nil =>
      have := fallback (d+1) 0
      exact Nat.le_trans this (show single 0 ≤ 0 by simp [single,rest,bitCost])
    | cons a v =>
      have pa := ok a List.mem_cons_self
      have p := single_le pa
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      by_cases he : v=[]
      · simp only [he,List.map_nil,List.sum_nil,Nat.add_zero]
        exact Nat.le_trans (fallback _ _) p
      have hv : ∀ b ∈ v, b.valid := fun b m => ok b (List.mem_cons_of_mem _ m)
      have vp := list_pos he hv
      have h := cut (x:=a.val+(v.map Column.val).sum) d (value_pos pa) (by omega)
      rw [Nat.add_sub_cancel_left] at h
      have r := ih (Nat.le_of_succ_le_succ len) hv
      exact Nat.le_trans h (Nat.add_le_add p r)

/-!
## Using smaller certificates recursively

We can combine bounds on two summands even when the split is not
the one the minimizer would have used. Scaling all terms by powers
of two and three costs nothing. This is useful for glued words,
where those two powers are exactly the factors multiplying the
corrections for the two halves.

The recursion here specifies a finite minimum. It is meant for
proofs and small tests. A direct evaluation tries all splits
anew on different branches.
-/

theorem zero (d : Nat) : least d 0 = 0 := by
  have := fallback d 0
  rw [show single 0 = 0 by simp [single,rest,bitCost]] at this
  omega

theorem realizes (d x : Nat) :
    ∃ w : List Column, w.length ≤ d+1 ∧ (∀ a ∈ w, a.valid) ∧
      (w.map Column.val).sum = x ∧ (w.map Column.cost).sum = least d x := by
  cases x with
  | zero => exact ⟨[],by simp,by simp,rfl,(zero _).symm⟩
  | succ x => exact attain d (Nat.succ_pos _)

theorem more {d e : Nat} (le : d ≤ e) (x : Nat) : least e x ≤ least d x := by
  obtain ⟨w,len,ok,src,eq⟩ := realizes d x
  have b := optimal e (w:=w) (by omega) ok
  rwa [src,eq] at b

theorem scale (d x a b : Nat) : least d (2^a*3^b*x) ≤ least d x := by
  obtain ⟨w,len,ok,src,eq⟩ := realizes d x
  have cheap := optimal d (w:=w.map (Column.bump a b)) (by rwa [List.length_map]) (by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact ok v hv)
  rw [Column.bump_sum,src,List.map_map] at cheap
  rw [← eq]
  exact cheap

theorem combine (d e x y : Nat) :
    least (d+e+1) (x+y) ≤ least d x + least e y := by
  obtain ⟨w,len,ok,src,eq⟩ := realizes d x
  obtain ⟨v,size,good,start,val⟩ := realizes e y
  have cheap := optimal (d+e+1) (w:=w++v) (by rw [List.length_append]; omega) (by
    intro c hc
    exact (List.mem_append.mp hc).elim (ok c) (good c))
  rwa [List.map_append,List.map_append,List.sum_append,List.sum_append,src,start,eq,val] at cheap

theorem free_scale (d x a b : Nat) : least d (2^a*3^b*x) ≤ bitCost x := by
  have le := scale d x a b
  cases x with
  | zero => rw [zero] at le; exact Nat.le_trans le (Nat.zero_le _)
  | succ x =>
    have ok : (⟨0,0,x+1,bitCost (x+1)⟩ : Column).valid :=
      ⟨Nat.succ_pos _,(bits_iff _ _).mp (Nat.le_refl _)⟩
    have one := single_le ok
    simp only [Column.val,Nat.pow_zero,Nat.one_mul] at one
    exact Nat.le_trans le (Nat.le_trans (fallback _ _) one)

theorem sample : least 0 104 = 4 ∧ least 1 104 = 0 := by
  have c : 0 < 104 := by decide
  have hit : least 1 104 ≤ 0 := by
    have a := free_scale 0 1 5 1
    have b := free_scale 0 1 3 0
    exact Nat.le_trans (combine 0 0 96 8) (Nat.add_le_add a b)
  have e : least 0 104 = 4 := by
    rw [least,single,rest,smooth]
    have h : twos 104 = 3 := by
      have z := (twos_ge c (d:=3)).mpr (by decide)
      have f := mt (twos_ge c (d:=4)).mp (by decide)
      omega
    rw [h,threes_zero (by decide : 104%3 ≠ 0)]
    decide
  exact ⟨e,by omega⟩

end Collatz.DigitCost
