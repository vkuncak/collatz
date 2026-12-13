import Collatz.VisitPieces
import CollatzAnalysis.Forms
import CollatzAnalysis.Reals

/-!
# Producing the small coordinates from a walk

Each nonzero correction contributes one number. The pieces before
it supply the powers of 2, and the pieces after it supply the powers
of 3. Powers of these primes are free in the arithmetic estimate.
Only the correction itself needs a binary length bound.
-/

namespace CollatzAnalysis
open Collatz Collatz.VisitPieces

/-- Multiply a term by $2^p$ by increasing its binary exponent. -/
def advance (p : ℕ) (a : Column) : Column :=
  { a with two := p+a.two }

theorem advance_val (p : ℕ) (a : Column) :
    (advance p a).val = 2^p * a.val := by
  simp only [advance,Column.val,pow_add,mul_assoc]

/-- Turn the nonzero corrections of the consecutive path pieces into separate positive summands. -/
def columns : List Piece → List Column
  | [] => []
  | a::w =>
    let tail := (columns w).map (advance a.len)
    if a.corr = 0 then tail else ⟨0,rises w,a.corr,a.len+9⟩::tail

/-- Sum all the shifted correction terms after accounting for their places in the path. -/
def offset (w : List Piece) := ((columns w).map Column.val).sum

/-- The combined bit allowance for the positive correction terms. -/
def cost (w : List Piece) := ((columns w).map Column.cost).sum

theorem column_count (w : List Piece) : (columns w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    simp only [columns]
    split <;> simp only [List.length_cons,List.length_map] <;> omega

private theorem advance_sum (p : ℕ) (w : List Column) :
    ((w.map (advance p)).map Column.val).sum = 2^p*(w.map Column.val).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,advance_val,ih,mul_add]

theorem offset_cons (a : Piece) (w : List Piece) :
    offset (a::w) = 3^(rises w)*a.corr + 2^a.len*offset w := by
  simp only [offset,columns]
  split
  · rename_i e
    rw [advance_sum,e,mul_zero,zero_add]
  · rw [List.map_cons,List.sum_cons,advance_sum]
    simp [Column.val]

theorem cost_cons (a : Piece) (w : List Piece) :
    cost (a::w) = (if a.corr = 0 then 0 else a.len+9) + cost w := by
  have eq : ∀ v : List Column,
      ((v.map (advance a.len)).map Column.cost).sum = (v.map Column.cost).sum :=
    fun v => by rw [List.map_map]; rfl
  simp only [cost,columns]
  split <;> simp only [List.map_cons,List.sum_cons,eq,zero_add]

theorem column_cost {x z : ℕ} {w : List Piece} (ch : Chain x z w) :
    cost w + climbs w ≤ duration w + 9*w.length := by
  induction ch with
  | nil => exact Nat.le_refl _
  | @cons x y z a w h tail ih =>
    rw [cost_cons]
    simp only [climbs,duration,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    rw [charged]
    have := h.self
    split <;> split <;> omega

theorem column_valid {x z : ℕ} {w : List Piece} (ch : Chain x z w) :
    ∀ c ∈ columns w, c.valid := by
  induction ch with
  | nil => simp [columns]
  | @cons x y z a w h tail ih =>
    have good : ∀ c ∈ (columns w).map (advance a.len), c.valid := by
      intro c hc
      obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hc
      exact ih b mem
    simp only [columns]
    split
    · exact good
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|mem
      · constructor
        · change 0 < a.corr
          omega
        · refine h.correction.trans ?_
          change 343*2^a.len ≤ 2^(a.len+9)
          rw [pow_add,mul_comm]
          exact Nat.mul_le_mul_left _ (by decide)
      · exact good c mem

theorem telescope {x z : ℕ} {w : List Piece} (ch : Chain x z w) :
    2^duration w*(z+1) = (x+1)*3^rises w + offset w := by
  induction ch with
  | nil => simp [duration,rises,offset,columns]
  | @cons x y z a w h tail ih =>
    have d : duration (a::w) = a.len + duration w := rfl
    have r : rises (a::w) = a.odds + rises w := rfl
    rw [d,r,pow_add,pow_add,mul_assoc,ih,offset_cons]
    rw [mul_add,mul_comm (y+1),← mul_assoc,mul_right_comm, h.eqn]
    ring

/-!
## A uniform cutoff for domination

For a fixed number of pieces, an endpoint tending to infinity forces
every boundary value to tend to infinity. This only needs a crude
quadratic estimate on one piece. It does not assume that a whole
trajectory stays above its initial value, or even that it converges.
-/

theorem piece_growth {x y : ℕ} {a : Piece} (h : Link x y a) :
    y+1 ≤ 400*(x+1)^2 := by
  have strong : 3^a.odds ≤ 2^(2*a.odds) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a.len)
  rw [h.eqn]
  by_cases tag : a.tag = 3
  · obtain ⟨odds,corr⟩ := h.self tag
    rw [odds,two_mul,pow_add] at strong
    have d := Nat.le_of_dvd (Nat.succ_pos x) (h.self_dvd tag)
    rw [odds,corr,add_zero]
    calc
      3^a.len * (x+1) ≤ (2^a.len*(x+1))*(x+1) :=
        Nat.mul_le_mul_right _ (strong.trans (Nat.mul_le_mul_left _ d))
      _ = 2^a.len * (x+1)^2 := by ring
      _ ≤ 2^a.len * (400*(x+1)^2) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
  · have m := strong.trans (Nat.pow_le_pow_right (by decide) (h.normal_count tag))
    rw [pow_add] at m
    calc
      _ ≤ 2^a.len*2^3*(x+1) + 343*2^a.len :=
        Nat.add_le_add (Nat.mul_le_mul_right _ m) h.correction
      _ = 2^a.len * (8*(x+1) + 343) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

/-- A sufficient endpoint size for comparing the leading term with the
corrections, iterated over a bounded number of pieces. -/
def cutoff : ℕ → ℕ → ℕ
  | 0, K => K
  | d+1, K => cutoff d (400*(343*(K+1))^2)

theorem cutoff_ge (d K : ℕ) : K ≤ cutoff d K := by
  induction d generalizing K with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [cutoff]
    exact le_trans (by nlinarith : K ≤ 400*(343*(K+1))^2) (ih _)

theorem offset_small {x z : ℕ} {w : List Piece} (ch : Chain x z w)
    {d : ℕ} (len : w.length ≤ d) {K : ℕ} (big : cutoff d K < z+1) :
    K < x+1 ∧ K * offset w ≤ w.length * (2^duration w*(z+1)) := by
  induction ch generalizing K d with
  | nil =>
    refine ⟨(cutoff_ge _ _).trans_lt big,?_⟩
    simp [offset,columns]
  | @cons x y z a w h tail ih =>
    cases d with
    | zero => simp at len
    | succ d =>
      rw [cutoff] at big
      obtain ⟨high,small⟩ := ih (Nat.le_of_succ_le_succ len) big
      have h1 : 343*(K+1) < x+1 := by
        by_contra! neg
        exact high.not_ge ((piece_growth h).trans (Nat.mul_le_mul_left 400
          (Nat.pow_le_pow_left neg _)))
      have h2 : 343*K ≤ y+1 := by nlinarith
      have kk : K ≤ 400*(343*(K+1))^2 := by nlinarith
      have first : K*a.corr ≤ 2^a.len*(y+1) := by
        calc
          _ ≤ K*(343*2^a.len) := Nat.mul_le_mul_left _ h.correction
          _ = 2^a.len * (343*K) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h2
      have rest : (y+1)*3^rises w ≤ 2^duration w*(z+1) :=
        (telescope tail) ▸ Nat.le_add_right _ _
      have count := (Nat.mul_le_mul_right (offset w) kk).trans small
      refine ⟨by omega,?_⟩
      rw [offset_cons,List.length_cons,show duration (a::w) = a.len + duration w from rfl,
        pow_add]
      calc
        _ = 3^rises w * (K*a.corr) + 2^a.len * (K*offset w) := by ring
        _ ≤ 3^rises w * (2^a.len*(y+1)) +
            2^a.len * (w.length * (2^duration w*(z+1))) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ first) (Nat.mul_le_mul_left _ count)
        _ = 2^a.len * ((y+1)*3^rises w) +
            2^a.len * (w.length * (2^duration w*(z+1))) := by ring
        _ ≤ 2^a.len * (2^duration w*(z+1)) +
            2^a.len * (w.length * (2^duration w*(z+1))) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ rest) _
        _ = _ := by ring

theorem dominates {x z : ℕ} {w : List Piece} (ch : Chain x z w)
    {d : ℕ} (len : w.length ≤ d) {K : ℕ}
    (big : cutoff d ((K+2)*(d+1)) < z+1) :
    K < (x+1)*3^rises w ∧ (K+1)*offset w ≤ (x+1)*3^rises w := by
  obtain ⟨high,small⟩ := offset_small ch len big
  constructor
  · have : K+2 ≤ (K+2)*(d+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact lt_of_lt_of_le (by omega : K < x+1) (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [telescope ch] at small
    by_contra! neg
    have e : (x+1)*3^rises w + offset w < (K+2)*offset w := by
      rw [Nat.succ_mul (K+1)]
      omega
    have gt := Nat.mul_lt_mul_of_pos_left e (Nat.succ_pos d)
    rw [← mul_assoc,mul_comm (d+1) (K+2)] at gt
    exact gt.not_ge (small.trans (Nat.mul_le_mul_right _ (show w.length ≤ d+1 by omega)))

/-!
## One shared binary budget

Allow any factorization x+1 = u * 3^v. The two bounds below pay
for the total number of self steps and replace the affine equation
by a product inequality. The order of quantifiers is important.
The cutoff may depend on the allowed piece count and precision,
but is independent of time, the individual lengths and all values.
-/

theorem chain_budget (st : SubspaceAtTwo) (d r : ℕ) (pr : 0 < r) :
    ∃ B : ℕ, ∀ {x z : ℕ} {w : List Piece}, Chain x z w → w.length ≤ d → B < z+1 →
      ∀ {u v : ℕ}, x+1 = u*3^v →
        r*climbs w ≤ r*(u.log2+1+9*d) + ((x+1).log2+1+2*rises w) ∧
        2^duration w*(z+1) ≤ 2*((x+1)*3^rises w) := by
  obtain ⟨K,budget⟩ := list_budget st d r pr
  refine ⟨cutoff d ((K+2)*(d+1)),?_⟩
  intro x z w ch len big u v fac
  obtain ⟨large,dom⟩ := dominates ch len big
  have basic := telescope ch
  have eq : u*3^(v+rises w) = (x+1)*3^rises w := by rw [fac,pow_add,mul_assoc]
  have pos : 0 < u := Nat.pos_of_ne_zero (by intro e; simp [e] at fac)
  have upper : u*3^(v+rises w) ≤ 2^((x+1).log2+1+2*rises w) := by
    rw [eq,pow_add 2 ((x+1).log2+1),pow_mul]
    exact Nat.mul_le_mul Nat.lt_log2_self.le (Nat.pow_le_pow_left (by decide) _)
  have good : ∀ a ∈ columns w, a.valid ∧ (K+1)*a.val ≤ u*3^(v+rises w) := by
    intro a mem
    refine ⟨column_valid ch a mem,?_⟩
    rw [eq]
    exact (Nat.mul_le_mul_left _ (List.le_sum_of_mem (List.mem_map.mpr ⟨a,mem,rfl⟩))).trans dom
  have dv : 2^duration w ∣ u*3^(v+rises w) + offset w := by
    rw [eq,← basic]
    exact dvd_mul_right _ _
  have spent := budget u (v+rises w) (u.log2+1) _ _ (columns w)
    ((column_count w).trans len) pos Nat.lt_log2_self.le (eq.symm ▸ large) upper good dv
  constructor
  · have saved := column_cost ch
    have total : cost w + climbs w ≤ duration w + 9*d := by omega
    have b := Nat.mul_le_mul_left r total
    rw [Nat.mul_add,Nat.mul_add] at b
    change r*duration w ≤ r*(u.log2+1+cost w) + _ at spent
    rw [Nat.mul_add] at spent ⊢
    omega
  · have t := (Nat.le_mul_of_pos_left (offset w) (Nat.succ_pos K)).trans dom
    omega

end CollatzAnalysis
