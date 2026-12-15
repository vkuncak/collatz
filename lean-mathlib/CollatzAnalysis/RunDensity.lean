import CollatzAnalysis.Density
import Collatz.RunSearch

/-!
# Rare cutoffs, typical bit lengths

Use two different counting variables. For a fixed length of at least
three, the cutoffs with a run of missed records from the first possible
date have density zero. The bit lengths containing at least one such
cutoff have density one. The argument only uses integer counts.
-/

namespace CollatzAnalysis.Survival

open Finset Collatz Collatz.Multiplier Collatz.WordGrowth
open scoped Classical

/-- A uniform bound on failures in long blocks gives density one.
Both the width and the starting threshold may depend on the accuracy. -/
theorem typical_of_blocks {P : ℕ → Prop}
    (blocks : ∀ R : ℕ, ∃ C w : ℕ, 0<w ∧ ∀ a, C≤a →
      R*(failures P a (a+w)).card≤w) : Typical P := by
  intro R
  obtain ⟨C,w,pos,h⟩ := blocks (2*R)
  have whole (i : ℕ) :
      2*R*(failures P 0 (C+i*w)).card≤2*R*C+i*w := by
    induction i with
    | zero =>
      have g : (failures P 0 C).card≤C := by
        simpa [failures] using (card_filter_le (Ico 0 C) (fun x => ¬P x))
      simpa using Nat.mul_le_mul_left (2*R) g
    | succ i ih =>
      rw [Nat.succ_mul i w,← add_assoc,← add_assoc]
      refine (Nat.mul_le_mul_left (2*R)
        (combine_failures P 0 (C+i*w) (C+i*w+w))).trans ?_
      rw [mul_add]
      exact Nat.add_le_add ih (h _ (by omega))
  refine ⟨2*R*C+w,fun X x => ?_⟩
  have a := Nat.div_mul_le_self X w
  have e : X < (X/w+1)*w :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have l := failures_le (p:=P) (p':=P) (show X≤C+(X/w+1)*w by omega) (fun _ _ => id)
  have j := (Nat.mul_le_mul_left (2*R) l).trans (whole (X/w+1))
  rw [mul_assoc 2 R,Nat.succ_mul (X/w) w] at j
  omega

theorem block_decay (D j : ℕ) : (D+j)*D^j ≤ D*(D+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ (D+1)*((D+j)*D^j) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (j*D^j)]
      _ ≤ (D+1)*(D*(D+1)^j) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem block_rounds {D : ℕ} (p : 0<D) (R : ℕ) :
    ∃ j : ℕ, R*D^j≤(D+1)^j := by
  refine ⟨D*R,Nat.le_of_mul_le_mul_left ?_ p⟩
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ D)).trans (block_decay D _)

/-- A band has a cutoff with a missed record at each of the first L+1
possible dates. The indexing variable b is the bit length of the winner. -/
def RunBand (L b : ℕ) :=
  2≤b ∧ ∃ N, 2^(b-1)≤N ∧ N<2^b ∧ MissedRun N (b+1) L

variable {L b : ℕ}

theorem band_list (l : 2≤L) (g : 2≤b) :
    RunBand L b ↔ runCutoffs (b-1) L ≠ [] := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  rw [add_comm] at e
  subst b
  simp only [RunBand,g,true_and,Nat.add_sub_cancel]
  rw [Ne,List.eq_nil_iff_forall_not_mem,not_forall]
  simp only [not_not]
  exact exists_congr fun _ => (cutoffs_iff (by omega : 1≤k) l).symm

theorem typical_runs (l : 2≤L) : Typical (RunBand L) := by
  apply typical_of_blocks
  intro R
  have pos : 0<2^(L+3)-1 := by
    have := Nat.one_lt_two_pow (by omega : L+3≠0)
    omega
  obtain ⟨j,v⟩ := block_rounds pos R
  rw [Nat.sub_add_cancel (Nat.two_pow_pos _)] at v
  refine ⟨5+(L+3)*j,2*(2^(L+3))^j,by positivity,fun a g => ?_⟩
  let F := failures (RunBand L) a (a+2*(2^(L+3))^j)
  have h : F.toList.length≤2*(2^(L+3)-1)^j := by
    apply empty_bands l g _ F.nodup_toList
    intro i p
    obtain ⟨u,w,f⟩ := fail_iff.mp (mem_toList.mp p)
    exact ⟨u,w,by_contra fun t => f ((band_list l (by omega)).mpr t)⟩
  rw [length_toList] at h
  exact (Nat.mul_le_mul_left R h).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left 2 v)

theorem typical_maximum (l : 2≤L) :
    Typical (fun b => 3^(b-1+L)<2^L*(M b (b+1+L)+1)) := by
  refine (typical_runs l).mono ?_
  rintro b ⟨g,h⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  rw [add_comm] at e
  subst b
  exact (maximum_run (by omega : 1≤k) l).mpr h

/-- Below a power of two the number of exceptional cutoffs
is at most quadratic in the exponent. -/
theorem sparse_runs (l : 2≤L) (k : ℕ) :
    (failures (fun N => ¬MissedRun N (N.log2+2) L) 0 (2^k)).card ≤ (k+2)^2 := by
  let P := fun N : ℕ => ¬MissedRun N (N.log2+2) L
  have small (n : ℕ) : (failures P 0 n).card≤n := by
    simpa [failures] using (card_filter_le (Ico 0 n) (fun x => ¬P x))
  induction k with
  | zero => exact (small 1).trans (by decide)
  | succ k ih =>
    by_cases e : k=0
    · subst k
      exact (small 2).trans (by decide)
    have g : failures P (2^k) (2^(k+1)) ⊆ (runCutoffs k L).toFinset := by
      intro N a
      obtain ⟨u,v,h⟩ := fail_iff.mp a
      have n := (Nat.two_pow_pos _).trans_le u
      have w : N.log2=k := by
        have := (Nat.le_log2 (by omega : N≠0)).mpr u
        have := (Nat.log2_lt (by omega : N≠0)).mpr v
        omega
      unfold P at h
      rw [w,not_not] at h
      exact List.mem_toFinset.mpr ((cutoffs_iff (by omega) l).mpr ⟨u,v,h⟩)
    have c := (card_le_card g).trans ((List.toFinset_card_le _).trans (cutoffs_length k L))
    exact (combine_failures P 0 (2^k) _).trans
      ((Nat.add_le_add ih c).trans (by nlinarith))

theorem cube_le_binary {k : ℕ} (l : 12≤k) : (k+2)^3≤2^k := by
  induction l with
  | refl => decide
  | @step k h ih =>
    rw [pow_succ]
    have g : (k+1+2)^3≤(k+2)^3*2 := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
    exact g.trans (Nat.mul_le_mul_right 2 ih)

theorem typical_cutoffs (l : 2≤L) :
    Typical (fun N => ¬MissedRun N (N.log2+2) L) := by
  intro R
  refine ⟨2^(12+R),fun X u => ?_⟩
  have p := (Nat.two_pow_pos _).trans_le u
  have q := (Nat.le_log2 (by omega : X≠0)).mpr u
  have h : 2^X.log2≤X := (Nat.le_log2 (by omega : X≠0)).mp le_rfl
  have w : X<2^(X.log2+1) := (Nat.log2_lt (by omega : X≠0)).mp (by omega)
  let P := fun N : ℕ => ¬MissedRun N (N.log2+2) L
  have g := (failures_le (p:=P) (p':=P) w.le (fun _ _ => id)).trans (sparse_runs l _)
  have t : R*(X.log2+1+2)^2≤(X.log2+2)^3 := by
    obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le q
    rw [e]
    ring_nf
    omega
  exact (Nat.mul_le_mul_left R g).trans (t.trans ((cube_le_binary (by omega)).trans h))

end CollatzAnalysis.Survival
