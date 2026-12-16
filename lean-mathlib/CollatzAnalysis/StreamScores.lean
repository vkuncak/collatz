import CollatzAnalysis.Accurate
import Collatz.StreamLevel

/-!
# Scores realized by surviving prefixes

A prefix with $h$ rises in $d$ steps has score
$h\log 3-d\log 2$. We need that these scores meet every
positive interval, even under the condition that every
prefix has survived. Use all the rises first. It remains
to find two integers giving a prescribed range of scores.
-/

namespace CollatzAnalysis.StreamScores

open Collatz Collatz.Survival Real

noncomputable def score (d h : ℕ) := (h:ℝ)*log 3 - d*log 2

theorem good (d h : ℕ) : Good d h ↔ 0≤score d h := by
  unfold Good score
  rw [sub_nonneg,← log_pow,← log_pow,log_le_log_iff (by positivity) (by positivity)]
  norm_cast

theorem eq_zero {d h : ℕ} (e : score d h=0) : d=0 ∧ h=0 := by
  unfold score at e
  rw [sub_eq_zero,← log_pow,← log_pow] at e
  have eq : 3^h=2^d := by
    have a := log_injOn_pos (show (3:ℝ)^h ∈ Set.Ioi 0 by change 0<(3:ℝ)^h; positivity)
      (show (2:ℝ)^d ∈ Set.Ioi 0 by change 0<(2:ℝ)^d; positivity) e
    exact_mod_cast a
  have z : d=0 := by
    cases d with
    | zero => rfl
    | succ d =>
      have odd := WordGrowth.odd_three_pow h
      rw [Nat.pow_succ] at eq
      omega
  subst d
  simp at eq
  exact ⟨rfl,eq⟩

theorem equal_le {d h e g : ℕ} (l : d≤e) (s : score d h=score e g) : d=e ∧ h=g := by
  have le : h≤g := by
    by_contra! bad
    have a := mul_lt_mul_of_pos_right (show (g:ℝ)<h by exact_mod_cast bad)
      (log_pos (by norm_num : (1:ℝ)<3))
    have b := mul_le_mul_of_nonneg_right (show (d:ℝ)≤e by exact_mod_cast l)
      (log_pos (by norm_num : (1:ℝ)<2)).le
    unfold score at s
    linarith
  have eq : score (e-d) (g-h)=0 := by
    unfold score at *
    rw [Nat.cast_sub le,Nat.cast_sub l]
    linarith
  obtain ⟨p,q⟩ := eq_zero eq
  omega

theorem equal {d h e g : ℕ} (s : score d h=score e g) : d=e ∧ h=g := by
  rcases le_total d e with l|l
  · exact equal_le l s
  obtain ⟨a,b⟩ := equal_le l s.symm
  exact ⟨a.symm,b.symm⟩

theorem scale (d h n : ℕ) : score (n*d) (n*h)=n*score d h := by
  unfold score
  push_cast
  ring

theorem tiny {ε : ℝ} (ep : 0<ε) :
    ∃ d h : ℕ, h≤d ∧ 0<score d h ∧ score d h<ε := by
  let a := log 3-log 2
  let b := log 2
  have ap : 0<a := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have bp : 0<b := log_pos (by norm_num)
  let q (i : ℕ) := ⌊i*a/b⌋₊
  let u (i : ℕ) := (i:ℝ)*a-q i*b
  have form (i : ℕ) : u i=score (i+q i) i := by
    unfold score u a b
    push_cast
    ring
  have inside (i : ℕ) : 0≤u i ∧ u i<b := by
    have l := (le_div_iff₀ bp).mp (Nat.floor_le (by positivity : 0 ≤ (i:ℝ)*a/b))
    have g := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one ((i:ℝ)*a/b))
    unfold u q
    constructor <;> linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (b/ε)
  let cell (i : ℕ) : Fin n := ⟨⌊u i/ε⌋₊,(Nat.floor_lt (div_nonneg (inside i).1 ep.le)).mpr
      ((div_lt_div_of_pos_right (inside i).2 ep).trans hn)⟩
  have same (i : ℕ) : (cell i).val*ε≤u i ∧ u i<((cell i).val+1:ℝ)*ε :=
    ⟨(le_div_iff₀ ep).mp (Nat.floor_le (div_nonneg (inside i).1 ep.le)),
      (div_lt_iff₀ ep).mp (Nat.lt_floor_add_one _)⟩
  have close : ∃ i j, i<j ∧ cell i=cell j := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite cell
    rcases ne.lt_or_gt with l|l
    · exact ⟨i,j,l,e⟩
    exact ⟨j,i,l,e.symm⟩
  obtain ⟨i,j,l,e⟩ := close
  have diff : u i≠u j := by
    rw [form,form]
    exact fun p => l.ne (equal p).2
  have lo := same i
  have hi := same j
  rw [e] at lo
  let h := j-i
  let d := (j-i)+(q j-q i)
  have le : h≤d := Nat.le_add_right _ _
  have step : score d h=u j-u i := by
    have m : q i≤q j := Nat.floor_mono (by gcongr)
    unfold score d h u
    rw [Nat.cast_add,Nat.cast_sub m,Nat.cast_sub l.le]
    unfold a b
    ring
  rcases diff.lt_or_gt with up|down
  · exact ⟨d,h,le,step.symm ▸ sub_pos.mpr up,by linarith⟩
  let δ := u i-u j
  have pos : 0<δ := sub_pos.mpr down
  let t := ⌊a/δ⌋₊
  have small : (t:ℝ)*δ≤a := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have large : a<((t:ℝ)+1)*δ := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have key : score (1+t*d) (1+t*h)=a-t*δ := by
    have s : score d h= -δ := by unfold δ; linarith
    rw [← neg_neg δ,← s]
    unfold a score
    push_cast
    ring
  have nz : score (1+t*d) (1+t*h)≠0 := fun y => by
    have := (eq_zero y).1
    omega
  have bound : δ<ε := by unfold δ;linarith
  exact ⟨1+t*d,1+t*h,Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _,
    lt_of_le_of_ne (by linarith) (Ne.symm nz),by linarith⟩

theorem interval {x y : ℝ} (lo : 0≤x) (lt : x<y) :
    ∃ d h, h≤d ∧ x<score d h ∧ score d h<y := by
  obtain ⟨d,h,le,pos,less⟩ := tiny (sub_pos.mpr lt)
  let n := ⌊x/score d h⌋₊
  have small : (n:ℝ)*score d h≤x := (le_div_iff₀ pos).mp
    (Nat.floor_le (div_nonneg lo pos.le))
  have large : x<((n:ℝ)+1)*score d h := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  refine ⟨(n+1)*d,(n+1)*h,Nat.mul_le_mul_left _ le,?_⟩
  rw [scale,Nat.cast_add,Nat.cast_one]
  exact ⟨large,by linarith⟩

end CollatzAnalysis.StreamScores
