import CollatzAnalysis.PairBarrier
import Collatz.PairOffset

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# Tracking a pair until its first meeting

The two remaining rise counts and the difference of the two
affine constants suffice. With $A=3^a$ and $B=3^b$, the
coordinates below are the signed offset divided by $A+B$,
and the imbalance $(A-B)/(A+B)$. The imbalance either vanishes
or has absolute value at least $1/2$.
-/

structure PairData where
  left : ℕ
  right : ℕ
  diff : ℤ
  deriving DecidableEq

def label (u v : Word) : PairData := ⟨ones u, ones v, Multiplier.offset u v⟩

def place (s : PairData) : ℝ := s.diff/((3:ℝ)^s.left+3^s.right)
def imbalance (s : PairData) : ℝ := (3^s.left-3^s.right)/(3^s.left+3^s.right)

def extendPair (i j : Bool) (s : PairData) : PairData :=
  ⟨s.left+i.toNat,s.right+j.toNat,2*s.diff+
    (if j then 3^s.right else 0)-(if i then 3^s.left else 0)⟩

theorem label_cons (i j : Bool) (u v : Word) :
    label (i::u) (j::v)=extendPair i j (label u v) := by
  have a := Multiplier.offset_cons i j u v
  cases i <;> cases j <;>
    simp [label,extendPair,ones_fall,ones_rise] at a ⊢ <;> omega

theorem extend_injective (i j : Bool) : Function.Injective (extendPair i j) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp only [extendPair,PairData.mk.injEq,Nat.add_right_cancel_iff] at h
  obtain ⟨rfl,rfl,g⟩ := h
  have : c=f := by omega
  rwa [PairData.mk.injEq,and_iff_right rfl,and_iff_right rfl]

theorem imbalance_bound (s : PairData) : |imbalance s|≤1 := by
  rw [imbalance,abs_div,abs_of_pos (by positivity : 0<(3:ℝ)^s.left+3^s.right),
    div_le_iff₀ (by positivity),abs_le]
  have a := pow_pos (by norm_num : (0:ℝ)<3) s.left
  have b := pow_pos (by norm_num : (0:ℝ)<3) s.right
  constructor <;> linarith

theorem imbalance_gap {s : PairData} (h : s.left≠s.right) :
    1/2≤|imbalance s| := by
  rw [imbalance,abs_div,abs_of_pos (by positivity : 0<(3:ℝ)^s.left+3^s.right),
    le_div_iff₀ (by positivity)]
  rcases lt_or_gt_of_ne h with l|l
  · have t := pow_le_pow_right₀ (by norm_num : 1≤(3:ℝ)) l
    rw [pow_succ] at t
    linarith [neg_le_abs ((3:ℝ)^s.left-3^s.right)]
  have t := pow_le_pow_right₀ (by norm_num : 1≤(3:ℝ)) l
  rw [pow_succ] at t
  linarith [le_abs_self ((3:ℝ)^s.left-3^s.right)]

theorem label_valid {u v : Word} (e : Encounter u v) (h : u≠[]) :
    1/2≤|imbalance (label u v)| ∨
    (imbalance (label u v)=0 ∧ 1/2≤|place (label u v)|) := by
  by_cases a : ones u=ones v
  · right
    have b := e.separation h a
    have g : (3:ℝ)^ones u≤|(Multiplier.offset u v : ℝ)| := by
      have m := Nat.cast_le (α:=ℝ) |>.mpr b
      simpa using m
    simp only [label,imbalance,place,← a,sub_self,zero_div,true_and,abs_div,
      abs_of_pos (by positivity : 0<(3:ℝ)^ones u+3^ones u)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact Or.inl (imbalance_gap a)

theorem step_even (s : PairData) :
    place s=place (extendPair false false s)/2 ∧
    imbalance s=imbalance (extendPair false false s) := by
  simp only [place,imbalance,extendPair,Bool.toNat_false,
    Bool.false_eq_true,ite_false,add_zero,sub_zero,Int.cast_mul,Int.cast_ofNat]
  exact ⟨by ring,trivial⟩

theorem step_odd (s : PairData) :
    place s=(3*place (extendPair true true s)+imbalance (extendPair true true s))/2 ∧
    imbalance s=imbalance (extendPair true true s) := by
  simp only [place,imbalance,extendPair,Bool.toNat_true,pow_succ,
    ite_true,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sub,Int.cast_pow]
  constructor <;> field_simp
  ring

theorem step_different {i j : Bool} (h : i≠j) (s : PairData) :
    |place (extendPair i j s)|≤2*|place s|+1 := by
  have main {x y a b : ℝ} (p : 0<a) (q : a≤b) (m : |y|≤2*|x|+a) :
      |y/b|≤2*|x/a|+1 := by
    rw [abs_div,abs_div,abs_of_pos p,abs_of_pos (p.trans_le q)]
    calc
      _ ≤ (2*|x|+a)/a := div_le_div₀ (by positivity) m p q
      _ = _ := by rw [add_div,div_self p.ne',mul_div_assoc]
  have l := pow_pos (by norm_num : (0:ℝ)<3) s.left
  have r := pow_pos (by norm_num : (0:ℝ)<3) s.right
  cases i <;> cases j <;> try contradiction
  · simp [place,extendPair,pow_succ]
    apply main (by positivity) (by linarith)
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (s.diff:ℝ),le_abs_self (s.diff:ℝ)]
  simp [place,extendPair,pow_succ]
  apply main (by positivity) (by linarith)
  rw [abs_le]
  constructor <;> linarith [neg_le_abs (s.diff:ℝ),le_abs_self (s.diff:ℝ)]

end

end CollatzAnalysis.Survival
