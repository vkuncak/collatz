import CollatzAnalysis.CrossBound

/-!
# Comparing the walk with a shorter walk

Round the last $m$ steps to their mean. Except for a probability
at most $vm/d^2$ this moves the score at most $d$. The longer
part of the walk has few atoms in any interval of length $2d$.
Thus the following error bound holds simultaneously at every
real threshold. It assumes no limit distribution.
-/

namespace CollatzAnalysis.Visits

open Real Filter Topology

theorem bin_append (n m : ℕ) (x : ℝ) :
    bin (n+m) x = roll n (bin m) x := by
  induction n generalizing x with
  | zero => simp [roll]
  | succ n ih =>
    rw [Nat.succ_add,bin_succ,roll,transfer,ih,ih]

theorem bin_padding (n m : ℕ) {d : ℝ} (p : 0<d) (x : ℝ) :
    bin n (x-(speed*m-d))-spread*m/d^2 ≤ bin (n+m) x ∧
    bin (n+m) x ≤ bin n (x-(speed*m+d))+spread*m/d^2 := by
  have v := spread_pos
  have s : 0 ≤ spread*m/d^2 := by positivity
  have hi (y : ℝ) : bin m y ≤ 1*cut (speed*m+d) y + 0*bin m y + spread*m/d^2 := by
    simp only [cut,one_mul,zero_mul,add_zero]
    split
    · exact (Table.bin_cap ..).trans (le_add_of_nonneg_right s)
    rename_i h
    rw [zero_add]
    apply (bin_far (by linarith : speed*m<y)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ p.le (by linarith) _)
  have lo (y : ℝ) : 1*cut (speed*m-d) y + 0*bin m y + -(spread*m/d^2) ≤ bin m y := by
    simp only [cut,one_mul,zero_mul,add_zero]
    split
    next h =>
      have r := Table.bin_left (by linarith : y<speed*m)
      have f := r.trans (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<d^2)
        (pow_le_pow_left₀ p.le (by linarith) _))
      linarith
    linarith [bin_nonneg m y]
  have a := roll_le hi n x
  have b := roll_le lo n x
  rw [bin_append]
  rw [roll_linear,roll_cut,one_mul,zero_mul,add_zero] at a b
  exact ⟨by simpa only [sub_eq_add_neg] using b,a⟩

noncomputable def blur (n m : ℕ) (d : ℝ) :=
  (2*d/log 3+1)*(2/width n)+spread*m/d^2

theorem bin_blur (n m : ℕ) {d : ℝ} (p : 0<d) (x : ℝ) :
    bin (n+m) x - bin n (x-(speed*m-d)) ≤ blur n m d ∧
    bin n (x-(speed*m+d)) - bin (n+m) x ≤ blur n m d := by
  have c := bin_modulus n (x-(speed*m+d)) (x-(speed*m-d))
  rw [show x-(speed*m+d)-(x-(speed*m-d))= -(2*d) by ring,abs_neg,
    abs_of_pos (by positivity : 0<2*d),abs_le] at c
  unfold blur
  constructor <;> linarith [bin_padding n m p x]

noncomputable def outside (t : ℕ) (z : ℝ) :=
  (4*spread+32)*((t:ℝ)+1)/z^2

theorem outside_nn (t : ℕ) (z : ℝ) : 0 ≤ outside t z := by
  have := spread_pos
  unfold outside
  positivity

theorem outside_bound {n t : ℕ} {y z : ℝ}
    (h : n≤t) (p : 0<z) (u : z≤y) :
    (4*spread*n+32)/y^2 ≤ outside t z := by
  have a := spread_pos
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ p.le u 2))
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have l : (n:ℝ)≤t := by exact_mod_cast h
  nlinarith [Nat.cast_nonneg (α:=ℝ) t]

theorem outside_short {n t : ℕ} {y z : ℝ}
    (h : n≤t) (p : 0<z) (u : z≤y) :
    spread*n/y^2 ≤ outside t z := by
  apply le_trans _ (outside_bound h p u)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [mul_nonneg spread_pos.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem blur_nn (n m : ℕ) {d : ℝ} (p : 0<d) : 0 ≤ blur n m d := by
  have a := spread_pos
  have b := width_pos n
  have c := log_pos (by norm_num : (1:ℝ)<3)
  unfold blur
  positivity

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem Front.cold (p : Front f g) {z x : ℝ} {t : ℕ} (a : 0<z) (h : z ≤ speed*t-x) :
    |f t x - g x*bin t x| ≤ outside t z := by
  have r : x<speed*t := by linarith
  have b := (p.below r).trans (outside_bound le_rfl a h)
  have c := (Table.bin_left r).trans (outside_short le_rfl a h)
  have nn := (p.range 0 x).1.trans (p.le_limit 0 x)
  have m := Table.bin_cap t x
  rw [abs_le]
  constructor
  · linarith [mul_le_of_le_one_right nn m]
  linarith [p.le_limit t x,mul_le_of_le_one_left (sub_nonneg.mpr m) (p.limit_le x)]

theorem Front.hot (p : Front f g) {n m : ℕ} {B a z d e x : ℝ}
    (u : 0<z) (v : 0<d) (q : 0≤B) (b : B≤2)
    (close : ∀ y, a≤y → g y≤B ∧ B-g y≤e)
    (lo : a≤x) (h : z≤x-speed*n) (w : z≤x-a-speed*n) :
    |f (n+m) x-g x*bin (n+m) x| ≤
      e+2*blur n m d+2*outside (n+m) z+outside m d := by
  have c (y : ℝ) (r : a≤y) := (close y r).1
  have r := p.first v q c n m x
  have s := p.last v q c n m x
  have y := (p.above (sub_pos.mp (u.trans_le h))).trans
    (outside_short (Nat.le_add_right n m) u h)
  have j := (bin_far (sub_pos.mp (u.trans_le w))).trans
    (outside_short (Nat.le_add_right n m) u w)
  have l := mul_le_mul_of_nonneg_right b (blur_nn n m v)
  have hb := bin_blur n m v x
  have g₀ := (close x lo).1
  have g₁ := (close x lo).2
  have g₂ := mul_le_of_le_one_right (sub_nonneg.mpr g₀) (Table.bin_cap (n+m) x)
  have g₃ := mul_nonneg (sub_nonneg.mpr g₀) (bin_nonneg (n+m) x)
  rw [abs_le]
  constructor
  · linarith only [s,j, (mul_le_mul_of_nonneg_left hb.1 q).trans l, g₁,g₃,
      outside_bound (n:=m) le_rfl v le_rfl, outside_nn (n+m) z]
  linarith only [r,j,y,(mul_le_mul_of_nonneg_left hb.2 q).trans l,g₁,g₂,
    outside_short (n:=m) le_rfl v le_rfl]

theorem Front.compare (p : Front f g) (n m : ℕ) {B a z d e : ℝ}
    (u : 0<z) (v : 0<d) (q : 0≤B) (b : B≤2)
    (close : ∀ y, a≤y → g y≤B ∧ B-g y≤e)
    (r : a≤z) (h : 3*z≤speed*m) (x : ℝ) :
    |f (n+m) x-g x*bin (n+m) x| ≤
      e+2*blur n m d+2*outside (n+m) z+outside m d := by
  rcases le_total z (speed*(n+m:ℕ)-x) with l|l
  · apply (p.cold u l).trans
    have s := close a le_rfl
    linarith only [s,blur_nn n m v,outside_nn (n+m) z,outside_nn m d]
  rw [Nat.cast_add] at l
  have t := mul_nonneg speed_pos.le (Nat.cast_nonneg (α:=ℝ) n)
  apply p.hot u v q b close <;> linarith

theorem blur_zero :
    Tendsto (fun t => blur (longPart t) (shortPart t) (margin t)) atTop (𝓝 0) := by
  have c := (width_top.comp longPart_top).const_div_atTop 1
  have b : Tendsto (fun t => spread*shortPart t/margin t^2) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (margin_large.bound spread)
    · filter_upwards with t
      have := spread_pos
      positivity
    filter_upwards with t
    exact div_le_div_of_nonneg_right (by linarith [spread_pos]) (sq_nonneg _)
  have h := ((((margin_small.const_mul 2).div_const (log 3)).add c).mul_const 2).add b
  simp only [mul_zero,zero_div,add_zero,zero_mul] at h
  apply h.congr'
  filter_upwards with t
  simp only [Function.comp_apply,blur]
  ring

noncomputable def strip (t : ℕ) := (speed/3)*shortPart t

theorem strip_large : Ahead atTop id strip := by
  have d := shortPart_large.const_mul_atTop (by have := speed_pos;positivity : 0<speed/3)
  apply d.congr'
  filter_upwards with t
  change speed/3*(shortPart t/width t) = strip t/width t
  rw [strip,mul_div_assoc]

theorem strip_top : Tendsto strip atTop atTop := by
  apply tendsto_atTop_mono' atTop _ strip_large
  filter_upwards with t
  change strip t/width t ≤ _
  exact div_le_self (by unfold strip; have := speed_pos;positivity) (Table.width_one _)

theorem Front.uniform (p : Front f g) {K : ℝ} (l : Tendsto g atTop (𝓝 K))
    {ε : ℝ} (r : 0<ε) :
    ∀ᶠ t in atTop, ∀ x, |f t x-g x*bin t x| < ε := by
  let δ := min (ε/4) 1
  have d : 0<δ := by unfold δ;positivity
  have h : K≤1 := le_of_tendsto' l (fun x => p.limit_le x)
  have m : 0≤K := ge_of_tendsto' l (fun x => (p.range 0 x).1.trans (p.le_limit 0 x))
  obtain ⟨a,u⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp l) δ d)
  have near (y : ℝ) (j : a≤y) : g y≤K+δ ∧ K+δ-g y≤2*δ := by
    have v := u y j
    rw [Real.dist_eq,abs_lt] at v
    constructor <;> linarith
  have g₀ := (strip_large.bound (4*spread+32))
  have g₁ := (margin_large.bound (4*spread+32))
  have b := (((blur_zero.const_mul 2).add (g₀.const_mul 2)).add g₁).const_add (2*δ)
  simp only [mul_zero,add_zero] at b
  have z : 2*δ<ε := by linarith [show δ≤ε/4 from min_le_left ..]
  filter_upwards [b.eventually (gt_mem_nhds z),strip_large.pos,margin_large.pos,
    strip_top.eventually (eventually_ge_atTop a),split_deadline] with t w j k s eq x
  have c := p.compare (longPart t) (shortPart t) j k
    (show 0≤K+δ by positivity) (by linarith [show δ≤1 from min_le_right ..])
    near s (by unfold strip;exact le_of_eq (by ring)) x
  rw [eq] at c
  change 2*δ+(2*blur (longPart t) (shortPart t) (margin t)+2*outside t (strip t)+
    outside (shortPart t) (margin t)) < ε at w
  linarith only [c,w]

end CollatzAnalysis.Visits
