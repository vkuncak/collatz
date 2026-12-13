import Collatz.MinimumTail
import Collatz.Threes

/-!
# Feasibility of the 48 inverse rules for section landings

A rule (`MinimumRules.Rule`) specifies a short beginning and a congruence
condition on $P=2^d w$. Each matching row works (`MinimumRules.feasible`), and
the list of 48 rules (`MinimumRules.rules`) covers all eligible $P$ with a
sufficiently short beginning (`MinimumRules.coverage_short`).

Every target $27f+20$ therefore has a section source landing there in at most
$\nu_3(4f+3)+11$ shortcut steps (`MinimumRules.exists_short_source`). For
$f=6$ this gives 14, whereas the source 47 needs only six. A short path need
not start at the smallest possible source.

The list is in the order of rules.tsv, with bits in execution order.
The finite check acts on pairs of coefficients and covers all inputs
in the corresponding progression. The subsequent odd run has arbitrary
length. We check first returns without assuming minimality.
-/

namespace Collatz.MinimumRules

/-- A row records an initial parity word, the last bit and a residue test on the
stripped target parameter $P$. -/
structure Rule where
  word : List Nat
  b : Nat
  depth : Nat
  residue : Nat
  deriving DecidableEq

/-- The numerator and denominator of the prescribed affine path
x ↦ (a*x + c)/q. Prepending a bit composes on the right. -/
def affine : List Nat → Nat × Nat × Nat
  | [] => (1,0,1)
  | bit :: tail =>
    let (a,c,q) := affine tail
    if bit = 1 then (3*a,a+2*c,2*q) else (a,2*c,2*q)

/-- The multiplier taking $P$ to the shifted value at the end of the initial word. -/
def Rule.factor (r : Rule) := 3^(3-r.b)

/-- Solve the affine equation backwards to obtain the section source on the
matching parameter class. -/
def Rule.source (r : Rule) (P : Nat) : Nat :=
  let (a,c,q) := affine r.word
  (q*(r.factor*P-1)-c)/a

/-- The starting value of the progression of sources for this row. -/
def Rule.x0 (r : Rule) := r.source r.residue

/-- The amount added to the source when $P$ advances by one full period of this row's congruence. -/
def Rule.stride (r : Rule) : Nat :=
  let (a,_,q) := affine r.word
  q * (r.factor * 3^r.depth) / a

/-- Prefix, final bit, depth and least nonnegative residue. -/
def rules : List Rule := [
  ⟨[1],1,2,8⟩,
  ⟨[0,1,1],1,3,23⟩,
  ⟨[0,1,0,1,1],1,4,68⟩,
  ⟨[1,1],0,2,4⟩,
  ⟨[0,1,0,1,0,1,1],1,5,203⟩,
  ⟨[1,0,0,1],1,3,20⟩,
  ⟨[0,1,1,1],0,3,25⟩,
  ⟨[0,1,0,1,0,1,0,1,1],1,6,608⟩,
  ⟨[1,0,0,0,1,1],1,4,5⟩,
  ⟨[0,1,1,0,0,1],1,4,29⟩,
  ⟨[0,1,0,1,1,1],0,4,34⟩,
  ⟨[0,0,1],1,2,1⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,1],1,7,1823⟩,
  ⟨[1,0,0,0,1,0,1,1],1,5,95⟩,
  ⟨[0,1,1,0,0,0,1,1],1,5,113⟩,
  ⟨[0,1,0,1,1,0,0,1],1,5,56⟩,
  ⟨[0,1,0,1,0,1,1,1],0,5,223⟩,
  ⟨[0,0,0,1,1],1,3,11⟩,
  ⟨[0,1,0,0,1],1,3,16⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,1],1,8,5468⟩,
  ⟨[1,0,0,0,1,0,1,0,1,1],1,6,527⟩,
  ⟨[0,1,1,0,0,0,1,0,1,1],1,6,176⟩,
  ⟨[0,1,0,1,1,0,0,0,1,1],1,6,680⟩,
  ⟨[0,1,0,1,0,1,1,0,0,1],1,6,623⟩,
  ⟨[0,1,0,1,0,1,0,1,1,1],0,6,304⟩,
  ⟨[0,0,0,1,0,1,1],1,4,59⟩,
  ⟨[0,1,0,0,0,1,1],1,4,2⟩,
  ⟨[0,1,0,1,0,0,1],1,4,7⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,0,1,1],1,9,16403⟩,
  ⟨[0,0,1,1],0,2,5⟩,
  ⟨[0,1,0,1,0,1,0,1,1,0,0,1],1,7,1595⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,1,1],0,7,2005⟩,
  ⟨[0,1,0,1,0,0,0,1,1],1,5,218⟩,
  ⟨[0,1,0,1,0,1,0,0,1],1,5,142⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,1,0,0,1],1,8,2324⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,1,1],0,8,2734⟩,
  ⟨[0,1,0,1,0,1,0,0,0,1,1],1,6,380⟩,
  ⟨[0,1,0,1,0,1,0,1,0,0,1],1,6,61⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,1],1,9,4511⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,1],0,9,18043⟩,
  ⟨[0,1,0,1,0,1,0,1,0,0,0,1,1],1,7,866⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,0,1],1,7,1276⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,1],1,10,50438⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,1],0,10,24604⟩,
  ⟨[0,0,1,0,0,1,1],0,3,7⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,0,0,1,1],1,8,137⟩,
  ⟨[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,1],1,11,129170⟩,
  ⟨[0,0,1,0,0,1,0,0,1],1,4,56⟩]

private def slope (bit s : Nat) := (if bit = 1 then 3 else 1) * (s/2)

private def replay (A B : Nat) : List Nat → Nat → Nat → Bool
  | [], v, s => decide (v+1 = A ∧ s = B)
  | bit :: tail, v, s =>
    decide (v%2 = bit ∧ s%2 = 0 ∧ 1 < T v ∧ T v%27 ≠ 20 ∧ slope bit s%27 = 0) &&
      replay A B tail (T v) (slope bit s)

private theorem replay_sound {A B v s : Nat} {word : List Nat}
    (ok : replay A B word v s = true) (n : Nat) :
    walk word.length (v+s*n) + 1 = A+B*n ∧
    ∀ i, 0 < i → i ≤ word.length → ¬ Stop (walk i (v+s*n)) := by
  induction word generalizing v s with
  | nil =>
    simp only [replay,decide_eq_true_eq] at ok
    rw [← ok.1,← ok.2]
    exact ⟨Nat.add_right_comm _ _ _,fun i _ le => by change i ≤ 0 at le; omega⟩
  | cons bit tail ih =>
    simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hb,hs,hv,hm,hd⟩,next⟩ := ok
    have twice : 2*(s/2*n) = s*n := by
      rw [← Nat.mul_assoc, show 2*(s/2) = s by omega]
    have step : T (v+s*n) = T v + slope bit s*n := by
      rw [slope,Nat.mul_assoc]
      unfold T
      split <;> split <;> split <;> omega
    have suffix := ih next
    refine ⟨?_,?_⟩
    · change walk tail.length (T (v+s*n)) + 1 = _
      rw [step]
      exact suffix.1
    intro i p le
    cases i with
    | zero => omega
    | succ i =>
      change ¬ Stop (walk i (T (v+s*n)))
      rw [step]
      by_cases zero : i = 0
      · subst i
        change ¬ Stop (T v + slope bit s*n)
        have : (T v + slope bit s*n)%27 = T v%27 := by
          rw [Nat.add_mod,Nat.mul_mod,hd]
          simp
        unfold Stop InS
        omega
      exact suffix.2 i (by omega) (Nat.le_of_succ_le_succ le)

private def check (r : Rule) : Bool :=
  let (a,c,q) := affine r.word
  decide (r.b ≤ 1 ∧ r.word.length ≤ 20 ∧ r.x0%27 = 20 ∧ r.stride%27 = 0 ∧
    0 < a ∧ a*r.x0+c+q = q*(r.factor*r.residue) ∧
    a*r.stride = q*(r.factor*3^r.depth)) &&
    replay (r.factor*r.residue) (r.factor*3^r.depth) r.word r.x0 r.stride

theorem size : rules.length = 48 := by decide

private theorem table : rules.all check = true := by decide +kernel

private theorem checked {r : Rule} (mem : r ∈ rules) :
    r.b ≤ 1 ∧ r.word.length ≤ 20 ∧ r.x0%27 = 20 ∧ r.stride%27 = 0 ∧
    0 < (affine r.word).1 ∧
    (affine r.word).1*r.x0 + (affine r.word).2.1 + (affine r.word).2.2 =
      (affine r.word).2.2*(r.factor*r.residue) ∧
    (affine r.word).1*r.stride = (affine r.word).2.2*(r.factor*3^r.depth) ∧
    replay (r.factor*r.residue) (r.factor*3^r.depth) r.word r.x0 r.stride = true := by
  have ok := List.all_eq_true.mp table r mem
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  exact ok

/-- The inverse formula gives an affine progression with no rounding. -/
theorem source_eq {r : Rule} (mem : r ∈ rules) (n : Nat) :
    r.source (r.residue + 3^r.depth*n) = r.x0 + r.stride*n := by
  obtain ⟨_,_,_,_,pos,base,step,_⟩ := checked mem
  let a := (affine r.word).1
  let c := (affine r.word).2.1
  let q := (affine r.word).2.2
  change a*r.x0+c+q = q*(r.factor*r.residue) at base
  change a*r.stride = q*(r.factor*3^r.depth) at step
  have e : a*(r.x0 + r.stride*n)+c+q = q*(r.factor*(r.residue + 3^r.depth*n)) := by
    rw [Nat.mul_add r.factor,Nat.mul_add q,← Nat.mul_assoc r.factor,
        ← Nat.mul_assoc q (r.factor*3^r.depth) n,← step,← base,Nat.mul_add a,Nat.mul_assoc a r.stride]
    omega
  change (q*(r.factor*(r.residue+3^r.depth*n)-1)-c)/a = _
  rw [Nat.mul_sub,Nat.mul_one,← e,Nat.add_sub_cancel,Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ pos]

/-- The first return is exact for every target satisfying the row's
congruence. No assumption on which matching row was chosen is needed. -/
theorem feasible {r : Rule} (mem : r ∈ rules) {P d w f : Nat}
    (matchRow : P % 3^r.depth = r.residue) (scale : P = 2^d*w)
    (target : 27*(4*f+3) = 3^(d+3)*w) :
    InS (r.source P) ∧ landing (r.source P) = point f ∧
      gap (r.source P) = r.word.length+d+2 ∧ gap (r.source P) ≤ d+22 := by
  obtain ⟨bit,len,base,slopeOk,_,_,_,ok⟩ := checked mem
  let n := P / 3^r.depth
  have split : P = r.residue + 3^r.depth*n := by
    rw [← matchRow]
    exact (Nat.mod_add_div _ _).symm
  let x := r.source P
  have form : x = r.x0 + r.stride*n := by
    unfold x
    rw [split]
    exact source_eq mem n
  have start : InS x := by
    rw [form,InS,Nat.add_mod,Nat.mul_mod,base,slopeOk,Nat.zero_mul]
  have prefixRun : walk r.word.length x + 1 = r.factor*P ∧
      ∀ i, 0 < i → i ≤ r.word.length → ¬ Stop (walk i x) := by
    rw [form,split,Nat.mul_add,← Nat.mul_assoc r.factor]
    exact replay_sound ok n
  obtain ⟨final,clear⟩ := MinimumTail.suffix bit scale target prefixRun.1
  have join (j : Nat) : walk (r.word.length+j) x = walk j (walk r.word.length x) :=
    orbit_add T _ _ _
  rw [← join,← Nat.add_assoc] at final
  obtain ⟨pos,_,stop,first⟩ := gap_spec (x := x) (by unfold InS at start; omega)
  have clock : gap x = r.word.length+d+2 := by
    rcases Nat.lt_trichotomy (gap x) (r.word.length+d+2) with lt|eq|gt
    · exfalso
      by_cases short : gap x ≤ r.word.length
      · exact prefixRun.2 _ pos short stop
      have no := clear (gap x-r.word.length) (by omega)
      rw [← join,Nat.add_sub_of_le (by omega)] at no
      exact no stop
    · exact eq
    · exfalso
      apply first _ (by omega) gt
      rw [final]
      exact .inr (point_mem _)
  refine ⟨start,?_,clock,show gap x ≤ d+22 by omega⟩
  change walk (gap x) x = _
  rw [clock,final]

/-- Rows of depth at most four already cover every unit modulo 81. -/
private theorem cover : ∀ i : Fin 81, i.val % 3 = 0 ∨
    rules.any (fun r => decide (3^r.depth ∣ 81 ∧ i.val % 3^r.depth = r.residue ∧ r.word.length ≤ 9)) = true :=
  by decide +kernel

theorem coverage_short {P : Nat} (unit : P%3 ≠ 0) :
    ∃ r ∈ rules, P%3^r.depth = r.residue ∧ r.word.length ≤ 9 := by
  have small := cover ⟨P%81,Nat.mod_lt _ (by decide)⟩
  have ne : P%81%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]; exact unit
  obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp (small.resolve_left ne)
  obtain ⟨divides,eq,len⟩ := of_decide_eq_true ok
  exact ⟨r,mem,(Nat.mod_mod_of_dvd P divides).symm.trans eq,len⟩

theorem coverage {P : Nat} (unit : P%3 ≠ 0) :
    ∃ r ∈ rules, P%3^r.depth = r.residue := by
  obtain ⟨r,mem,matchRow,_⟩ := coverage_short unit
  exact ⟨r,mem,matchRow⟩

private theorem unit_shift {w : Nat} (unit : w%3 ≠ 0) (d : Nat) : (2^d*w)%3 ≠ 0 := by
  induction d with
  | zero => simpa using unit
  | succ d ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

/-- Every section point has a section predecessor within the uniform
gap bound. This statement refers to actual section returns, even at f=0. -/
theorem exists_short_source (f : Nat) :
    ∃ x, InS x ∧ landing x = point f ∧ gap x ≤ threes (4*f+3)+11 := by
  let d := threes (4*f+3)
  obtain ⟨w,hw⟩ := (threes_ge (x := 4*f+3) (by omega)).mp (Nat.le_refl d)
  have unit : w%3 ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
    have more : d+1 ≤ threes (4*f+3) := by
      apply (threes_ge (by omega)).mpr
      exact ⟨v,by rw [hw,hv,Nat.pow_succ,Nat.mul_assoc]⟩
    exact Nat.not_succ_le_self d more
  obtain ⟨r,mem,matchRow,len⟩ := coverage_short (unit_shift unit d)
  have target : 27*(4*f+3) = 3^(d+3)*w := by
    rw [hw,Nat.pow_add,Nat.mul_comm (3^d) (3^3),Nat.mul_assoc]
  obtain ⟨start,hit,clock,_⟩ := feasible mem matchRow rfl target
  refine ⟨_,start,hit,?_⟩
  rw [clock]
  unfold d
  omega

theorem exists_source (f : Nat) :
    ∃ x, InS x ∧ landing x = point f ∧ gap x ≤ threes (4*f+3)+22 := by
  obtain ⟨x,start,hit,bound⟩ := exists_short_source f
  exact ⟨x,start,hit,by omega⟩

end Collatz.MinimumRules
