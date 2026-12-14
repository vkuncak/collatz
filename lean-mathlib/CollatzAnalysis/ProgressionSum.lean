import CollatzAnalysis.PositiveTail

/-!
# Summing an observable on an arithmetic progression

We will sum one contribution $f(y)$ for each different
destination $y$. A threshold test counts destinations.
The function $f(y)=y$ sums their heights.

For a nondecreasing observable $f$ we only need a primitive
$F$ between the lower and upper rectangle estimates. We can
therefore include functions with jumps, without differentiating
at the jump.
-/

namespace CollatzAnalysis.Table

open Finset

structure Test (f F : ℝ → ℝ) : Prop where
  start : F 0 = 0
  pos : ∀ {x}, 0≤x → 0≤f x
  mono : ∀ {x y}, 0≤x → x≤y → f x ≤ f y
  low : ∀ {x y}, 0≤x → x≤y → (y-x)*f x ≤ F y-F x
  high : ∀ {x y}, 0≤x → x≤y → F y-F x ≤ (y-x)*f y

variable {f F : ℝ → ℝ}

theorem Test.increasing (h : Test f F) {x y : ℝ} (a : 0≤x) (b : x≤y) : F x ≤ F y :=
  sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr b) (h.pos a)).trans (h.low a b))

theorem test_height : Test id (fun x => x^2/2) := by
  refine ⟨by norm_num,fun {_} h => h,fun {_ _} _ h => h,?_,?_⟩ <;>
    intro x y _ _ <;> simp only [id] <;> nlinarith [sq_nonneg (y-x)]

noncomputable def high (a x : ℝ) : ℝ := if a ≤ x then 1 else 0

theorem test_high {a : ℝ} (ha : 0≤a) : Test (high a) (fun x => max (x-a) 0) := by
  unfold high
  constructor
  · simp [ha]
  · intro x _; split <;> norm_num
  · intro x y _ c; split_ifs <;> grind
  · intro x y _ c; split_ifs <;> grind
  · intro x y _ c; split_ifs <;> grind

/-!
## The distance to the next sample

At the integer cutoff $m$ the next sample in the residue
$r$ modulo $p$ is $m+d$, where $0\le d<p$. On moving
the cutoff one place to the right the distance decreases
by one, except when we pass a sample and must start over.
-/

def gap (p r m : ℕ) := if m%p≤r then r-m%p else p+r-m%p

theorem gap_lt {p r : ℕ} (a : r<p) (m : ℕ) : gap p r m < p := by
  unfold gap
  split <;> omega

theorem gap_step {p r : ℕ} (a : r<p) (m : ℕ) :
    gap p r (m+1)+1 = gap p r m + (if m%p=r then p else 0) := by
  have h := Nat.mod_lt m (by omega : 0<p)
  unfold gap
  rw [← Nat.mod_add_mod]
  by_cases c : m%p+1=p
  · rw [c,Nat.mod_self]; split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (show m%p+1<p by omega)]
  split_ifs <;> omega

noncomputable def sampled (f : ℝ → ℝ) (p r m : ℕ) : ℝ :=
  ∑ j ∈ range m, if j%p=r then f j else 0

theorem Test.at_integer (h : Test f F) {p r : ℕ} (a : r<p) (m : ℕ) :
    p * sampled f p r m ≤ F m + gap p r m * f m ∧
    F m ≤ p * sampled f p r m + ((p:ℝ)-gap p r m) * f m := by
  induction m with
  | zero =>
    have e : (gap p r 0:ℝ) < p := by exact_mod_cast gap_lt a 0
    have pos := h.pos (le_refl 0)
    simp only [Nat.cast_zero,sampled,range_zero,sum_empty,mul_zero,h.start,zero_add]
    exact ⟨by positivity,mul_nonneg (by linarith) pos⟩
  | succ m ih =>
    have b : (m:ℝ)≤↑(m+1:ℕ) := by push_cast; linarith
    have up := h.mono (by positivity) b
    have one := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α:=ℝ) (gap p r (m+1)))
    have two := mul_le_mul_of_nonneg_left up
      (show 0≤(p:ℝ)-gap p r (m+1)-1 by
        have u : (gap p r (m+1):ℝ)+1≤p := by exact_mod_cast gap_lt a (m+1)
        linarith)
    have small := h.low (by positivity) b
    have large := h.high (by positivity) b
    rw [show (↑(m+1:ℕ):ℝ)-m=1 by push_cast; ring] at small large
    have g := congrArg Nat.cast (gap_step a m) (α:=ℕ) (β:=ℝ)
    push_cast at g
    have e : sampled f p r (m+1) = sampled f p r m + (if m%p=r then f m else 0) :=
      sum_range_succ _ _
    rw [e]
    split_ifs at g ⊢ <;> constructor <;>
      linarith only [ih.1,ih.2,small,large,one,two,congrArg (· * f m) g]

noncomputable def tick (f : ℝ → ℝ) (b : ℝ) (j : ℕ) :=
  if (j:ℝ)<b then f j else 0

noncomputable def grid (f : ℝ → ℝ) (L p r : ℕ) (b : ℝ) :=
  ∑ j ∈ range L, if j%p=r then tick f b j else 0

theorem grid_floor {p r L : ℕ} {b : ℝ} (hb : 0≤b) (c : b<L) :
    grid f L p r b = sampled f p r ⌊b⌋₊ +
      (if ⌊b⌋₊%p=r then tick f b ⌊b⌋₊ else 0) := by
  have k : ⌊b⌋₊<L := (Nat.floor_lt hb).mpr c
  have g : grid f L p r b = grid f (⌊b⌋₊+1) p r b := by
    symm
    apply sum_subset (range_mono k)
    intro j _ h
    have v : ⌊b⌋₊+1≤j := le_of_not_gt (mt mem_range.mpr h)
    have t : b≤j := (Nat.lt_floor_add_one b).le.trans (by exact_mod_cast v)
    simp [tick,not_lt.mpr t]
  rw [g,grid,sum_range_succ,sampled]
  congr 1
  apply sum_congr rfl
  intro j hj
  have w : (j:ℝ)<b :=
    lt_of_lt_of_le (by exact_mod_cast mem_range.mp hj) (Nat.floor_le hb)
  simp [tick,w]

theorem Test.at_cutoff (h : Test f F) {p r L : ℕ} {b : ℝ} (a : r<p)
    (hb : 0≤b) (c : b<L) :
    |grid f L p r b - F b/p| ≤ 2*f b := by
  let m := ⌊b⌋₊
  have e : (m:ℝ)≤b := Nat.floor_le hb
  have z : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have t := h.at_integer a m
  have u := h.mono (by positivity) e
  have w := h.pos (show (0:ℝ)≤m by positivity)
  have d := (h.high (by positivity) e).trans
    (mul_le_mul_of_nonneg_right (by linarith [show (1:ℝ)≤p by exact_mod_cast (show 1≤p by omega),show b<(m:ℝ)+1 from Nat.lt_floor_add_one b] :
      b-m ≤ (p:ℝ)) (h.pos hb))
  have g : (gap p r m:ℝ) ≤ p := by exact_mod_cast (gap_lt a m).le
  have y : (gap p r m:ℝ)*f m ≤ p*f b :=
    mul_le_mul g u w z.le
  have v : ((p:ℝ)-gap p r m)*f m ≤ p*f b :=
    mul_le_mul (sub_le_self _ (by positivity)) u w z.le
  have add : 0 ≤ grid f L p r b - sampled f p r m ∧
      grid f L p r b - sampled f p r m ≤ f b := by
    rw [grid_floor hb c,add_sub_cancel_left]
    unfold tick
    split_ifs <;> exact ⟨by first | exact w | exact le_rfl,by first | exact u | exact h.pos hb⟩
  apply abs_le.mpr
  constructor
  · rw [le_sub_comm,div_le_iff₀ z]
    linarith only [t.2, v, d, mul_nonneg z.le add.1]
  · rw [sub_le_comm,le_div_iff₀ z]
    linarith only [t.1,y,h.increasing (by positivity) e,mul_le_mul_of_nonneg_left add.2 z.le]

/-- Raise the endpoint of this one progression to at least $b$.
If the old cutoff was already higher, the change vanishes.
Otherwise both rounding errors are bounded using $f(b)$. -/
theorem Test.change (h : Test f F) {p r L : ℕ} {a b : ℝ} (rp : r<p)
    (ha : 0≤a) (hb : 0≤b) (c : b<L) :
    |(grid f L p r (max b a) - grid f L p r a) -
      (F (max b a) - F a)/p| ≤ 4*f b := by
  rcases le_total b a with low | up
  · rw [max_eq_right low]
    simp only [sub_self,zero_div,abs_zero]
    exact mul_nonneg (by norm_num) (h.pos hb)
  rw [max_eq_left up,sub_div,show ∀ x y u v : ℝ, x-y-(u-v)=x-u-(y-v) by intros; ring]
  apply (abs_sub _ _).trans
  linarith only [h.at_cutoff rp hb c, h.at_cutoff rp ha (up.trans_lt c),h.mono ha up]

end CollatzAnalysis.Table
