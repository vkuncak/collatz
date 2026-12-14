import Collatz.WordRoot
import CollatzAnalysis.MultiplierTail

/-!
# Positive weight with bounded correction

Think of a rise and a fall as having weights $3/4$ and
$1/4$. The product along a word is its squared multiplier
times the fraction of roots accepting it. This is why we
use these particular weights.

In each family, stop the instant we take a prescribed number
of rises and require a nonnegative score throughout. The mass
of this family is bounded below independently of that number.
-/

namespace CollatzAnalysis.Tilt

open Collatz.ResidueProduct Finset

noncomputable def gain (w : Word) : ℝ := 3^ones w / 2^w.length

noncomputable def weight (w : Word) : ℝ := 3^ones w / 4^w.length

theorem weight_pos (w : Word) : 0 < weight w := by unfold weight; positivity

theorem gain_pos (w : Word) : 0 < gain w := by unfold gain; positivity

theorem cost (w : Word) : weight w = gain w ^ 2 / 3^ones w := by
  unfold weight gain
  rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm]
  field_simp

theorem gain_append (u v : Word) : gain (u++v)=gain u*gain v := by
  simp only [gain,ones_append,List.length_append,pow_add]
  ring

theorem weight_append (u v : Word) : weight (u++v)=weight u*weight v := by
  simp only [weight,ones_append,List.length_append,pow_add]
  ring

def good : ℕ → ℕ → Finset Word
  | 0, _ => {[]}
  | h+1,s => (good h (s+1)).image (true :: ·) ∪
      (if 2≤s then (good (h+1) (s-2)).image (false :: ·) else ∅)
termination_by h s => 2*h+s

theorem mem_good_zero (w : Word) (s : ℕ) : w ∈ good 0 s ↔ w=[] := by
  simp [good]

theorem mem_good_step (w : Word) (h s : ℕ) : w ∈ good (h+1) s ↔
    (∃ v ∈ good h (s+1), true :: v=w) ∨
    (2≤s ∧ ∃ v ∈ good (h+1) (s-2), false :: v=w) := by
  rw [good]
  split <;> simp [*]

theorem data {h s : ℕ} {w : Word} (m : w ∈ good h s) : ones w = h ∧ Credit s w := by
  match h with
  | 0 =>
    rw [(mem_good_zero w s).mp m]
    simp [ones,Credit]
  | h+1 =>
    rw [mem_good_step] at m
    rcases m with ⟨v,p,rfl⟩|⟨l,v,p,rfl⟩
    · have d := data p
      exact ⟨by rw [ones_rise,d.1],d.2⟩
    have d := data p
    exact ⟨by rw [ones_fall,d.1],l,d.2⟩
termination_by 2*h+s

theorem first_rises {h s q : ℕ} {w : Word} (m : w ∈ good h s)
    (p : q≤h) : ∃ u ∈ good q s, ∃ v, w=u++v := by
  match q with
  | 0 => exact ⟨[],(mem_good_zero _ _).mpr rfl,w,rfl⟩
  | q+1 =>
    have h0 : h≠0 := by omega
    rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0),mem_good_step] at m
    rcases m with ⟨v,a,rfl⟩|⟨l,v,a,rfl⟩
    · obtain ⟨u,g,z,rfl⟩ := first_rises a (show q≤h-1 by omega)
      exact ⟨true::u,(mem_good_step _ _ _).mpr (.inl ⟨u,g,rfl⟩),z,rfl⟩
    obtain ⟨u,g,z,rfl⟩ := first_rises a (show q+1≤h-1+1 by omega)
    exact ⟨false::u,(mem_good_step _ _ _).mpr (.inr ⟨l,u,g,rfl⟩),z,rfl⟩
termination_by 2*h+s

noncomputable def mass (h s : ℕ) := ∑ w ∈ good h s, weight w

theorem mass_step (h s : ℕ) :
    mass (h+1) s = 3/4 * mass h (s+1) +
      if 2≤s then (1/4)*mass (h+1) (s-2) else 0 := by
  have dis (A B : Finset Word) :
      Disjoint (A.image (true::·)) (B.image (false::·)) := by
    rw [disjoint_left]
    simp
  have f (A : Finset Word) (b : Bool) :
      (∑ w ∈ A.image (b::·), weight w) = weight [b] * ∑ w ∈ A, weight w := by
    rw [sum_image (by intro i _ j _ e; simpa using e),mul_sum]
    exact sum_congr rfl fun i _ => weight_append [b] i
  have a : weight [true] = 3/4 := by norm_num [weight,ones]
  have b : weight [false] = 1/4 := by norm_num [weight,ones]
  unfold mass
  rw [good]
  split
  · rw [sum_union (dis _ _),f,f,a,b]
  rw [union_empty,f,a,add_zero]

theorem mass_bounds (h s : ℕ) :
    1-(4/5:ℝ)^(s+1) ≤ mass h s ∧ mass h s ≤ 1 := by
  match h with
  | 0 =>
    simp [mass,good,weight,ones]
    positivity
  | h+1 =>
    rw [mass_step]
    have a := mass_bounds h (s+1)
    split
    · next l =>
      have b := mass_bounds (h+1) (s-2)
      rw [show s+1=s-2+1+2 by omega, pow_add]
      rw [show s+1+1=s-2+1+3 by omega, pow_add, show s+1=s-2+1+2 by omega] at a
      have n : 0≤(4/5:ℝ)^(s-2+1) := by positivity
      constructor <;> linarith
    next l =>
      interval_cases s <;> constructor <;> norm_num at * <;> linarith
termination_by 2*h+s

theorem fifth (h : ℕ) : 1/5 ≤ mass h 0 := by
  have a := (mass_bounds h 0).1
  norm_num at a
  exact a

theorem long_gain {h : ℕ} {w : Word} (m : w ∈ good h 0) :
    (9/8:ℝ)^h ≤ gain w ^ 2 := by
  obtain ⟨a,b⟩ := data m
  have l : 2*w.length≤3*h := by have := b.length; omega
  have e := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) l
  rw [gain,a,div_pow _ _ 2,← pow_mul,← pow_mul,Nat.mul_comm w.length]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (9/8:ℝ)^h * 2^(3*h) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by rw [pow_mul,← mul_pow,Nat.mul_comm h,pow_mul]; norm_num

theorem one_lt_gain {h : ℕ} {w : Word} (m : w ∈ good h 0) (p : 0<h) :
    1 < gain w := by
  have a := one_lt_pow₀ (by norm_num : (1:ℝ)<9/8) p.ne'
  nlinarith [long_gain m, gain_pos w]

theorem sparse_gain {d : ℕ} {w : Word} (m : w ∈ good (100*d) 0) :
    (256:ℝ)^d ≤ gain w := by
  have p : (256:ℝ) ≤ (9/8)^50 := by norm_num
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤256) p d
  have q := long_gain m
  rw [show 100*d=50*d*2 by omega,pow_mul,pow_mul] at q
  exact a.trans (le_of_sq_le_sq q (gain_pos _).le)

/-!
## Group the multipliers

At fixed rise count, changing the length by one changes the
multiplier by a factor of two. Thus within each of these
intervals the length is fixed. We make the upper endpoint
inclusive, so the intervals partition the whole open ray
above one.
-/

def Tag (i : ℕ) (w : Word) : Prop := 2^i < gain w ∧ gain w ≤ 2^(i+1)

theorem exists_tag {h : ℕ} {w : Word} (m : w ∈ good h 0) (p : 0<h) :
    ∃ i<h, Tag i w := by
  have hi : gain w ≤ 2^h := by
    have l : h ≤ w.length := (data m).1 ▸ (List.count_le_length (a:=true) (l:=w))
    rw [gain,(data m).1,div_le_iff₀ (by positivity)]
    calc
      _ ≤ ((2:ℝ)*2)^h := by gcongr; norm_num
      _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
  have lo := one_lt_gain m p
  clear m p
  induction h with
  | zero => simp at hi; linarith
  | succ h ih =>
    rcases lt_or_ge ((2:ℝ)^h) (gain w) with a|a
    · exact ⟨h,by omega,a,hi⟩
    obtain ⟨i,u,v⟩ := ih a
    exact ⟨i,by omega,v⟩

theorem Tag.unique {i j : ℕ} {w : Word} (a : Tag i w) (b : Tag j w) : i=j := by
  have le {k l : ℕ} (u : Tag k w) (v : Tag l w) : k≤l := by
    by_contra! h
    have e := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
    exact u.1.not_ge (v.2.trans e)
  exact le_antisymm (le a b) (le b a)

theorem Tag.lt_twice {i : ℕ} {v w : Word} (a : Tag i v) (b : Tag i w) :
    gain v < 2 * gain w := by
  have q := a.2
  rw [pow_succ] at q
  linarith [b.1]

theorem Tag.length {i : ℕ} {v w : Word} (a : Tag i v) (b : Tag i w)
    (h : ones v = ones w) : v.length=w.length := by
  have le {u z : Word} (f : Tag i u) (g : Tag i z) (e : ones u = ones z) :
      u.length≤z.length := by
    by_contra! l
    have p := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) l
    apply (g.lt_twice f).not_ge
    rw [gain,gain,e,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ] at p
    nlinarith only [mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 3^ones z)]
  exact le_antisymm (le a b h) (le b a h.symm)

end CollatzAnalysis.Tilt
