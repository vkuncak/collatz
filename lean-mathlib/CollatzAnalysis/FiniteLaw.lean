import CollatzAnalysis.PowerWords
import Collatz.SourceDigits

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# Finite averages with explicit support

The two random choices will be words (with a possible bias towards
rises) and residues (uniform, for a counting argument). Keeping the
support allows us to use comparisons that hold only at a fixed length.
-/

structure Law (α : Type) where
  support : Finset α
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a ∈ support, mass a = 1

namespace Law

variable {α β : Type} (L : Law α)

def mean (f : α → ℝ) := ∑ a ∈ L.support, L.mass a * f a

theorem const (c : ℝ) : L.mean (fun _ => c) = c := by
  rw [mean,← sum_mul,L.total,one_mul]

theorem add (f g : α → ℝ) : L.mean (fun x => f x+g x) = L.mean f+L.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub (f g : α → ℝ) : L.mean (fun x => f x-g x) = L.mean f-L.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem lmul (c : ℝ) (f : α → ℝ) : L.mean (fun x => c*f x) = c*L.mean f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

theorem rmul (f : α → ℝ) (c : ℝ) : L.mean (fun x => f x*c) = L.mean f*c := by
  simp only [mean,mul_assoc,sum_mul]

theorem div (f : α → ℝ) (c : ℝ) : L.mean (fun x => f x/c) = L.mean f/c := by
  simp only [div_eq_mul_inv,L.rmul]

theorem exchange (K : Law β) (f : α → β → ℝ) :
    L.mean (fun x => K.mean (f x)) = K.mean fun y => L.mean (fun x => f x y) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm ..

theorem sum (S : Finset β) (f : α → β → ℝ) :
    L.mean (fun x => ∑ y ∈ S, f x y) = ∑ y ∈ S, L.mean (fun x => f x y) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem cong {f g : α → ℝ} (h : ∀ x ∈ L.support, f x = g x) :
    L.mean f = L.mean g := sum_congr rfl fun i hi => by rw [h i hi]

theorem mono {f g : α → ℝ} (h : ∀ x ∈ L.support, f x ≤ g x) :
    L.mean f ≤ L.mean g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (L.nonneg i)

theorem le {f : α → ℝ} {b : ℝ} (h : ∀ x ∈ L.support, f x ≤ b) : L.mean f ≤ b :=
  (L.mono (g:=fun _ => b) h).trans_eq (L.const b)

theorem ge {f : α → ℝ} {a : ℝ} (h : ∀ x ∈ L.support, a ≤ f x) : a ≤ L.mean f :=
  (L.const a).symm.trans_le (L.mono h)

theorem abs_le (f : α → ℝ) : |L.mean f| ≤ L.mean (fun x => |f x|) := by
  rw [mean,mean]
  exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun i _ => by
    rw [abs_mul,abs_of_nonneg (L.nonneg i)])

theorem sq_le (f : α → ℝ) : L.mean f ^ 2 ≤ L.mean (fun x => f x ^ 2) := by
  have h := L.ge (f:=fun x => f x ^ 2 - 2*L.mean f * f x + L.mean f ^ 2)
    (a:=0) fun x _ => by nlinarith [sq_nonneg (f x-L.mean f)]
  rw [L.add,L.sub,L.lmul,L.const] at h
  nlinarith

theorem tendsto {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ L.support, Tendsto (fun n => f n a) atTop (𝓝 (g a))) :
    Tendsto (fun n => L.mean (f n)) atTop (𝓝 (L.mean g)) := by
  exact tendsto_finsetSum _ fun i hi => (h i hi).const_mul _

end Law

variable {z : ℝ}

def draw (hz : 0 < z) (n : ℕ) : Law Word where
  support := words n
  mass w := z ^ ones w / (1+z)^n
  nonneg _ := by positivity
  total := by rw [← sum_div,Powers.all_words,div_self (by positivity)]

theorem draw_formula (hz : 0 < z) (n : ℕ) (f : Word → ℝ) :
    (draw hz n).mean f = (∑ w ∈ words n, z ^ ones w * f w) / (1+z)^n := by
  simp only [Law.mean,draw,div_mul_eq_mul_div,sum_div]

theorem draw_zero (hz : 0 < z) (f : Word → ℝ) : (draw hz 0).mean f = f [] := by
  simp [draw_formula,words,ones]

theorem draw_step (hz : 0 < z) (n : ℕ) (f : Word → ℝ) :
    (draw hz (n+1)).mean f = ((draw hz n).mean (fun w => f (false::w)) +
      z * (draw hz n).mean (fun w => f (true::w))) / (1+z) := by
  rw [draw_formula,split_words,draw_formula,draw_formula]
  simp only [ones_fall,ones_rise,pow_succ',mul_assoc,sum_add_distrib,← mul_sum]
  field_simp

theorem draw_split (hz : 0 < z) (n m : ℕ) (f : Word → ℝ) :
    (draw hz (n+m)).mean f =
      (draw hz n).mean fun u => (draw hz m).mean fun v => f (u++v) := by
  induction n generalizing f with
  | zero => simp only [zero_add,draw_zero,List.nil_append]
  | succ n ih =>
    rw [Nat.succ_add,draw_step,draw_step,ih,ih (fun w => f (true::w))]
    rfl

end

end CollatzAnalysis.Mixing
