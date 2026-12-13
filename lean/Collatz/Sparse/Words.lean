import Collatz.Sparse.Basic

/-!
# Counting ternary addresses of shortcut endpoints

Fix a word of $t$ parities with $h$ odd inputs. Its endpoint $y$ satisfies
$2^t y=3^h x+c$, where the word determines $c$. Modulo $3^h$ the initial value
$x$ disappears and $2^t$ is invertible. The word therefore specifies a single
remainder of $y$.

Call this remainder an **address**. At depth $d$ we use $h=d-3$ and list the
addresses allowed by the length bound (`Sparse.addresses`). Different words
may give the same address. Even counting repetitions, the twentieth power of
the list length is at most $3^{19d}$ (`Sparse.address_bound`).
-/

namespace Collatz.Sparse

/-- Division by two in the ring of residues modulo 3^h. -/
private def halve (h x : Nat) : Nat := x * ((3^h+1)/2) % 3^h

private theorem halve_double (h y : Nat) : halve h (2*y) = y % 3^h := by
  have parity : 3^h % 2 = 1 := by
    rw [Nat.pow_mod, show 3%2 = 1 from rfl, Nat.one_pow]
  have twice : 2 * ((3^h+1)/2) = 3^h+1 := by omega
  unfold halve
  rw [Nat.mul_comm 2 y,Nat.mul_assoc,twice,Nat.mul_add,Nat.mul_one,
    Nat.add_comm,Nat.add_mul_mod_self_right]

private theorem halve_even (h x : Nat) (he : x%2 = 0) :
    halve h (x % 3^h) = T x % 3^h := by
  have e : x = 2 * T x := by rw [T,ite_eq_left he]; omega
  unfold halve
  rw [Nat.mod_mul_mod]
  exact (congrArg (halve h) e).trans (halve_double h (T x))

private theorem halve_odd (h x : Nat) (ho : x%2 ≠ 0) :
    halve (h+1) (3*(x % 3^h)+1) = T x % 3^(h+1) := by
  have e : 3*x+1 = 2 * T x := by rw [T,ite_eq_right ho]; omega
  have hm : (3*(x % 3^h)+1) % 3^(h+1) = (3*x+1) % 3^(h+1) := by
    rw [Nat.pow_succ',← Nat.mul_mod_mul_left,Nat.mod_add_mod]
  unfold halve
  rw [← Nat.mod_mul_mod,hm,Nat.mod_mul_mod,e]
  exact halve_double (h+1) (T x)

/-- One entry per length L word with h odd letters, allowing repetitions. -/
private def rows : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _+1 => []
  | L+1, h+1 =>
      (rows L (h+1)).map (halve (h+1)) ++
      (rows L h).map (fun z => halve (h+1) (3*z+1))

private theorem rows_mem {L t h y : Nat} (le : t ≤ L) (ho : oddCount t y = h) :
    walk t y % 3^h ∈ rows L h := by
  induction L generalizing t h with
  | zero =>
    have ht : t = 0 := by omega
    subst t
    simp only [oddCount] at ho
    subst h
    simp [rows,Nat.mod_one]
  | succ L ih =>
    cases h with
    | zero => simp [rows,Nat.mod_one]
    | succ h =>
      cases t with
      | zero => simp [oddCount] at ho
      | succ t =>
        have count : oddCount t y + walk t y % 2 = h+1 := by
          rw [oddCount_add] at ho
          simpa [oddCount] using ho
        rw [rows, walk, orbit_succ]
        by_cases he : walk t y % 2 = 0
        · exact List.mem_append_left _ (List.mem_map.mpr
            ⟨_, ih (t:=t) (h:=h+1) (by omega) (by omega),
             halve_even (h+1) (walk t y) he⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr
            ⟨_, ih (t:=t) (h:=h) (by omega) (by omega),
             halve_odd h (walk t y) he⟩)

/-- Candidate endpoint residues at depth d, using the score budget 502. -/
def addresses (d : Nat) : List Nat :=
  rows ((317*(d-3)+502)/200) (d-3)

theorem address_mem {d t y : Nat} (le : 200*t ≤ 317*(d-3)+502)
    (ho : oddCount t y = d-3) : walk t y % 3^(d-3) ∈ addresses d :=
  rows_mem (by omega) ho

/-- Pascal's recurrence weighted by 117 for an even letter and 200 for
an odd letter. Multiplication by 117^h avoids a truncated subtraction. -/
private theorem rows_weight (L h : Nat) :
    (rows L h).length * 200^h * 117^L ≤ 317^L * 117^h := by
  induction L generalizing h with
  | zero =>
    cases h with
    | zero => decide
    | succ h => simp [rows]
  | succ L ih =>
    cases h with
    | zero =>
      simp [rows]
      exact Nat.pow_le_pow_left (show 117 ≤ 317 by decide) (L+1)
    | succ h =>
      rw [rows,List.length_append,List.length_map,List.length_map]
      let a := (rows L (h+1)).length
      let b := (rows L h).length
      calc
        _ = (a * 200^(h+1) * 117^L) * 117 + (b * 200^h * 117^L) * (200*117) := by
          change (a+b) * 200^(h+1) * 117^(L+1) = _
          rw [Nat.add_mul,Nat.add_mul,Nat.pow_succ 117,Nat.pow_succ 200]
          congr 1 <;> ac_rfl
        _ ≤ (317^L * 117^(h+1)) * 117 + (317^L * 117^h) * (200*117) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (ih (h+1))) (Nat.mul_le_mul_right _ (ih h))
        _ = 317^(L+1) * 117^(h+1) := by
          rw [Nat.pow_succ 317,show 317^L * 317 = 317^L * (117+200) from rfl,
              Nat.mul_add,Nat.add_mul,Nat.pow_succ 117]
          congr 1 <;> ac_rfl

set_option exponentiation.threshold 502 in
/-- Clear denominators in the estimate 317^317 < 3^190 117^117 200^200
and absorb the additive score allowance using 317 ≤ 3·117. -/
private theorem budget (h : Nat) :
    317^(317*h+502) * 117^(200*h) ≤
      3^(190*h+502) * 200^(200*h) * 117^(317*h+502) := by
  have main := Nat.pow_le_pow_left
    (show 317^317 ≤ 3^190 * 200^200 * 117^117 by decide +kernel) h
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at main
  have extra := Nat.pow_le_pow_left (show 317 ≤ 3*117 by decide) 502
  rw [Nat.mul_pow] at extra
  calc
    _ = 317^(317*h) * 317^502 * 117^(200*h) := by rw [Nat.pow_add]
    _ ≤ (3^(190*h) * 200^(200*h) * 117^(117*h)) * (3^502 * 117^502) * 117^(200*h) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul main extra)
    _ = _ := by
      rw [Nat.pow_add 3,Nat.pow_add 117 (317*h),
        show 317*h = 117*h + 200*h by omega,Nat.pow_add 117 (117*h)]
      generalize 3^502 = c
      generalize 117^502 = k
      ac_rfl

/-- Raising to the 200th power lets us replace 200·L by the full
budget, multiplying the two sides by powers of 117 and 317. -/
private theorem rows_power {L h : Nat} (hle : 200*L ≤ 317*h+502) :
    (rows L h).length^200 ≤ 3^(190*h+502) := by
  have base := Nat.pow_le_pow_left (rows_weight L h) 200
  simp only [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm L 200,Nat.mul_comm h 200] at base
  let r := 317*h + 502 - 200*L
  have eq : 200*L + r = 317*h+502 := by unfold r; omega
  have ext : (rows L h).length^200 * 200^(200*h) * 117^(317*h+502) ≤
      317^(317*h+502) * 117^(200*h) := by
    rw [← eq,Nat.pow_add 117,Nat.pow_add 317,← Nat.mul_assoc,Nat.mul_right_comm _ (317^r)]
    exact Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) r)
  have e := Nat.le_trans ext (budget h)
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right e (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

/-- A bound on the list itself, before removing any duplicate addresses. -/
theorem address_bound (d : Nat) : (addresses d).length ^ 20 ≤ 3^(19*d) := by
  by_cases small : d ≤ 2
  · simp [addresses,show d-3=0 by omega,rows]
    exact Nat.one_le_pow _ _ (by decide)
  have q : (addresses d).length^200 ≤ 3^(190*(d-3)+502) :=
    rows_power (by omega)
  have p : ((addresses d).length^20)^10 ≤ (3^(19*d))^10 := by
    rw [← Nat.pow_mul,← Nat.pow_mul]
    exact Nat.le_trans q (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_not_gt
  intro h
  exact (Nat.not_lt_of_ge p) (Nat.pow_lt_pow_left h (by decide))

end Collatz.Sparse
