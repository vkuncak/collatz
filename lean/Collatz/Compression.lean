import Collatz.Loops

/-!
# Shortcut time consumed by first returns

A jump can cover several shortcut steps. How much does this shorten a cycle?
Count one unit for each arrow and three extra units for each odd input. For
example, $209\to314\to157\to236$ costs $4+1+4=9$. Both endpoints are in $S$,
the class $20\bmod27$.

In a segment of $t$ arrows write $h$ for the number of odd **inputs**
(`oddCount`), omitting the endpoint. Every positive-length segment between two
members of $S$ satisfies $t\ge3$ and $t+3h\ge9$ (`return_cost`). A table of
the 54 possible combinations of parity and remainder modulo 27 certifies both
bounds. At the shortest delay, $x\equiv1\bmod8$ and $8(L(x)+7)=9(x+7)$
(`landing_gap_three`). In particular the fastest return increases the value.

If a cycle contains a member of $S$ and has period $p$ in shortcut steps,
split it into $i$ jumps there. Their costs add to at least $9i$. On the other
hand a period has $84h<53p$ (`period_odd_bound`). Substituting in $9i\le p+3h$
gives $28i<9p$ (`jump_period_bound`). This compares the two lengths. It gives
no absolute upper bound on either one.
-/

namespace Collatz

/-- Odd inputs among the first `t` shortcut steps, excluding the endpoint. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => x % 2 + oddCount t (T x)

theorem oddCount_add (s t x : Nat) :
    oddCount (s+t) x = oddCount s x + oddCount t (walk s x) := by
  induction s generalizing x with
  | zero => simp [oddCount,walk,orbit]
  | succ s ih =>
    rw [Nat.succ_add,oddCount,oddCount,ih,Nat.add_assoc]
    rfl

-- Shortest distances to residue 20 in the two edge metrics.
private def distance : Nat → Nat
  | 20 => 0
  | 4 | 13 | 22 => 1
  | 8 | 17 | 26 => 2
  | 2 | 5 | 7 | 11 | 14 | 16 | 23 | 25 => 3
  | _ => 4

private def cost : Nat → Nat
  | 20 => 0
  | 13 => 1
  | 26 => 2
  | 25 => 3
  | 4 | 22 | 23 => 4
  | 8 | 17 | 19 => 5
  | 7 | 11 | 16 => 6
  | 5 | 14 => 7
  | 1 | 6 | 10 | 15 | 24 => 8
  | 2 | 3 | 12 | 21 => 9
  | _ => 11

-- When we depart from the target, count the cost of a positive return.
private def departure (r : Nat) := if r = 20 then 3 else distance r
private def charge (r : Nat) := if r = 20 then 9 else cost r

private theorem table : ∀ i : Fin 54,
    departure (i.val % 27) ≤ 1 + distance (T i.val % 27) ∧
    charge (i.val % 27) ≤ 1 + 3*(i.val%2) + cost (T i.val % 27) := by
  decide

private theorem edge (x : Nat) :
    departure (x % 27) ≤ 1 + distance (T x % 27) ∧
    charge (x % 27) ≤ 1 + 3*(x%2) + cost (T x % 27) := by
  rw [step_mod, ← show x%54%27 = x%27 by omega, ← show x%54%2 = x%2 by omega]
  exact table ⟨x%54,Nat.mod_lt x (by decide)⟩

private theorem suffix_bound {x t : Nat} (h : InS (walk t x)) :
    distance (x%27) ≤ t ∧ cost (x%27) ≤ t + 3*oddCount t x := by
  induction t generalizing x with
  | zero =>
    change x%27 = 20 at h
    rw [h,oddCount]
    decide
  | succ t ih =>
    obtain ⟨d,c⟩ := ih (x:=T x) h
    obtain ⟨e,f⟩ := edge x
    rw [oddCount]
    unfold departure at e
    unfold charge at f
    by_cases hx : x%27 = 20
    · simp [hx,distance,cost]
    · simp only [hx,ite_false] at e f
      omega

/-- These bounds hold for every positive return, even if it skips visits. -/
theorem return_cost {x t : Nat} (hx : InS x) (ht : 0 < t) (h : InS (walk t x)) :
    3 ≤ t ∧ 9 ≤ t + 3*oddCount t x := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨d,c⟩ := suffix_bound (x:=T x) (t:=t) h
    obtain ⟨e,f⟩ := edge x
    unfold InS at hx
    simp only [hx,departure,charge,ite_true] at e f
    rw [oddCount]
    omega

theorem gap_cost {x : Nat} (hx : InS x) (hs : InS (landing x)) :
    3 ≤ gap x ∧ 9 ≤ gap x + 3*oddCount (gap x) x :=
  return_cost hx (Nat.succ_pos _) hs

/-- Accumulate the two costs over every successful finite sequence of jumps. -/
theorem jumps_cost {x y i : Nat} (h : jumps i x = some y) :
    ∃ t, walk t x = y ∧ 3*i ≤ t ∧ 9*i ≤ t + 3*oddCount t x := by
  induction i generalizing x with
  | zero =>
    simp [jumps] at h
    exact ⟨0,h,by decide, Nat.zero_le _⟩
  | succ i ih =>
    cases e : next? x with
    | none => simp [jumps,e] at h
    | some z =>
      obtain ⟨hx,hz,rfl⟩ := next_some_iff.mp e
      obtain ⟨a,b⟩ := gap_cost hx hz
      obtain ⟨t,ht,c,d⟩ := ih (x:=landing x) (by simpa [jumps,e] using h)
      refine ⟨gap x + t, (orbit_add T (gap x) t x).trans ht, by omega, ?_⟩
      rw [oddCount_add]
      unfold landing at d
      omega

/-- Conversely, a visit at a prescribed time produces a jump count charged
to that very time. This direction does not replace a period by a multiple. -/
theorem visits_cost {x t : Nat} (hx : InS x) (ht : InS (walk t x)) :
    ∃ i, jumps i x = some (walk t x) ∧ (0 < t → 0 < i) ∧
      3*i ≤ t ∧ 9*i ≤ t + 3*oddCount t x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases he : t = 0
    · subst t
      exact ⟨0,rfl,fun h => h,by decide,Nat.zero_le _⟩
    have pos : 0 < x := by unfold InS at hx; omega
    have le := gap_le pos (show 0 < t by omega) ht
    have hz : InS (landing x) := by
      cases e : next? x with
      | none => exact False.elim ((none_iff_no_return hx).mp e ⟨t,by omega,ht⟩)
      | some z =>
        obtain ⟨_,hs,rfl⟩ := next_some_iff.mp e
        exact hs
    have first : next? x = some (landing x) := next_some_iff.mpr ⟨hx,hz,rfl⟩
    obtain ⟨a,b⟩ := gap_cost hx hz
    have eq : walk (t-gap x) (landing x) = walk t x := by
      change orbit T (t-gap x) (orbit T (gap x) x) = orbit T t x
      rw [← orbit_add, Nat.add_sub_of_le le]
    obtain ⟨i,hi,_,c,d⟩ := ih (t-gap x) (by omega) hz (by rw [eq]; exact ht)
    refine ⟨i+1,?_,fun _ => Nat.succ_pos _,by omega,?_⟩
    · rw [jumps,first]
      rw [eq] at hi
      exact hi
    · have count := oddCount_add (gap x) (t-gap x) x
      rw [Nat.add_sub_of_le le] at count
      unfold landing at d
      omega

private theorem growth (x t : Nat) :
    3 ^ oddCount t x * x ≤ 2^t * walk t x := by
  induction t generalizing x with
  | zero => simp [oddCount,walk,orbit]
  | succ t ih =>
    have hs : 3^(x%2) * x ≤ 2 * T x := by
      by_cases he : x%2 = 0
      · rw [T,ite_eq_left he,he,Nat.pow_zero]
        omega
      · rw [T,ite_eq_right he,show x%2 = 1 by omega,Nat.pow_one]
        omega
    rw [oddCount,Nat.pow_add,Nat.pow_succ]
    calc
      _ = 3^oddCount t (T x) * (3^(x%2) * x) := by ac_rfl
      _ ≤ 3^oddCount t (T x) * (2 * T x) := Nat.mul_le_mul_left _ hs
      _ = 2 * (3^oddCount t (T x) * T x) := by ac_rfl
      _ ≤ 2 * (2^t * walk t (T x)) := Nat.mul_le_mul_left _ (ih (T x))
      _ = 2^t * 2 * walk t (T x) := by ac_rfl
      _ = _ := rfl

/-- An elementary rational form of the logarithmic obstruction. -/
theorem period_odd_bound {x p : Nat} (hx : 0 < x) (hp : 0 < p) (loop : walk p x = x) :
    84 * oddCount p x < 53 * p := by
  have g := growth x p
  rw [loop] at g
  have h := Nat.le_of_mul_le_mul_right g hx
  by_cases he : oddCount p x = 0
  · omega
  have h₁ := Nat.pow_lt_pow_left (show (2:Nat)^84 < 3^53 by decide) he
  have h₂ := Nat.pow_le_pow_left h 53
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 53] at h₁
  rw [← Nat.pow_mul,← Nat.pow_mul] at h₂
  have lt := Nat.lt_of_lt_of_le h₁ h₂
  by_cases hle : p*53 ≤ 84 * oddCount p x
  · exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hle)) lt)
  · omega

/-- Every shortcut period based in S has a corresponding positive jump
period strictly shorter than nine twenty-eighths of the shortcut period. -/
theorem jump_period_bound {x p : Nat} (hx : InS x) (hp : 0 < p) (loop : walk p x = x) :
    ∃ i, 0 < i ∧ jumps i x = some x ∧ 28*i < 9*p := by
  have pos : 0 < x := by unfold InS at hx; omega
  obtain ⟨i,hi,hpos,_,bound⟩ := visits_cost hx (t:=p) (by rw [loop]; exact hx)
  have odd := period_odd_bound pos hp loop
  rw [loop] at hi
  exact ⟨i,hpos hp,hi,by omega⟩

-- One and two steps cannot reach either stopping class. In three steps
-- the only return word is 101, where one denotes an odd input.
set_option maxRecDepth 2048 in
private theorem short_table : ∀ i : Fin 216, i.val%27 = 20 →
    T i.val % 27 ≠ 20 ∧ T (T i.val) % 27 ≠ 20 ∧
    (T (T (T i.val)) % 27 = 20 ↔ i.val%8 = 1) := by
  decide

private theorem short_residues {x : Nat} (hx : InS x) :
    T x % 27 ≠ 20 ∧ T (T x) % 27 ≠ 20 ∧
    (T (T (T x)) % 27 = 20 ↔ x%8 = 1) := by
  unfold InS at hx
  have h₁ : T x % 108 = T (x%216) % 108 := by
    unfold T
    split <;> split <;> omega
  have step (a b : Nat) (h : a % 108 = b % 108) : T a % 54 = T b % 54 := by
    unfold T
    split <;> split <;> omega
  have h₂ := step _ _ h₁
  have h₃ : T (T (T x)) % 27 = T (T (T (x%216))) % 27 := by
    rw [step_mod, h₂, ← step_mod]
  rw [h₃,show T x%27 = T (x%216)%27 by omega,
      show T (T x)%27 = T (T (x%216))%27 by omega,
      ← show x%216%8 = x%8 by omega]
  apply short_table ⟨x%216,Nat.mod_lt _ (by decide)⟩
  change x%216%27 = 20
  omega

private theorem short_cases {x : Nat} (hx : InS x) :
    ¬ Stop (T x) ∧ ¬ Stop (T (T x)) ∧
    (Stop (T (T (T x))) ↔ x%8 = 1) ∧
    (x%8 = 1 → T (T (T x)) = 9*(x/8)+2) := by
  obtain ⟨a,b,c⟩ := short_residues hx
  have lower (u : Nat) : u ≤ 2*T u := by unfold T; split <;> omega
  have lo : 20 ≤ x := by unfold InS at hx; omega
  have l₁ := lower x
  have l₂ := lower (T x)
  have l₃ := lower (T (T x))
  have ne₁ : T x ≠ 1 := by omega
  have ne₂ : T (T x) ≠ 1 := by omega
  have ne₃ : T (T (T x)) ≠ 1 := by omega
  refine ⟨fun h => a (h.resolve_left ne₁),fun h => b (h.resolve_left ne₂),
    ⟨fun h => c.mp (h.resolve_left ne₃),fun e => .inr (c.mpr e)⟩,?_⟩
  intro guard
  have first : T x = 12*(x/8)+2 := by rw [T,ite_eq_right (by omega)]; omega
  have second : T (T x) = 6*(x/8)+1 := by rw [first,T,ite_eq_left (by omega)]; omega
  rw [second,T,ite_eq_right (by omega)]
  omega

/-- The three-step minimum still holds when the next stop is one. -/
theorem gap_ge_three {x : Nat} (hx : InS x) : 3 ≤ gap x := by
  have pos : 0 < x := by unfold InS at hx; omega
  obtain ⟨a,_,b,_⟩ := gap_spec pos
  obtain ⟨h₁,h₂,_⟩ := short_cases hx
  unfold landing at b
  by_cases h : gap x = 1
  · rw [h] at b
    exact False.elim (h₁ b)
  by_cases h' : gap x = 2
  · rw [h'] at b
    exact False.elim (h₂ b)
  omega

theorem gap_three_iff {x : Nat} (hx : InS x) : gap x = 3 ↔ x%8 = 1 := by
  have pos : 0 < x := by unfold InS at hx; omega
  obtain ⟨_,_,b,c⟩ := gap_spec pos
  obtain ⟨_,_,e,_⟩ := short_cases hx
  constructor
  · intro h
    unfold landing at b
    rw [h] at b
    exact e.mp b
  · intro h
    have low := gap_ge_three hx
    by_cases hi : 3 < gap x
    · exact False.elim (c 3 (by decide) hi (e.mpr h))
    omega

/-- The fastest return is expanding. Its shifted form tracks repetitions. -/
theorem landing_gap_three {x : Nat} (hx : InS x) (h : gap x = 3) :
    landing x = 9*(x/8)+2 ∧ 8*(landing x+7) = 9*(x+7) ∧ x < landing x := by
  have guard := (gap_three_iff hx).mp h
  have eq := (short_cases hx).2.2.2 guard
  have out : landing x = 9*(x/8)+2 := by
    unfold landing
    rw [h]
    exact eq
  omega

/-- In the coordinate x=27k+20, the shortest branch maps k=8m+7 to 9m+8. -/
theorem short_branch (k : Nat) :
    (gap (27*k+20) = 3 ↔ k%8 = 7) ∧
    (k%8 = 7 → landing (27*k+20) = 27*(9*(k/8)+8)+20) := by
  have hx : InS (27*k+20) := by unfold InS; omega
  have e := gap_three_iff hx
  constructor
  · omega
  · intro hk
    have out := landing_gap_three hx (by omega)
    omega

private theorem short_run_step (x h : Nat) :
    (∀ i, i < h+1 → gap (orbit landing i x) = 3) ↔
    gap x = 3 ∧ ∀ i, i < h → gap (orbit landing i (landing x)) = 3 := by
  constructor
  · exact fun H => ⟨H 0 (by omega), fun i hi => H (i+1) (by omega)⟩
  · rintro ⟨e,H⟩ i hi
    cases i with
    | zero => exact e
    | succ i => exact H i (by omega)

private theorem short_run {x : Nat} (hx : InS x) (h : Nat) :
    (∀ i, i < h → gap (orbit landing i x) = 3) ↔ 8^h ∣ x+7 := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    rw [short_run_step,Nat.pow_succ']
    have first : gap x = 3 ↔ 8 ∣ x+7 := by
      rw [gap_three_iff hx,Nat.dvd_iff_mod_eq_zero]
      omega
    by_cases e : gap x = 3
    · have eq := (landing_gap_three hx e).2.1
      have hy : InS (landing x) := by unfold InS at *; omega
      rw [ih hy]
      constructor
      · rintro ⟨_,d⟩
        have dd := Nat.mul_dvd_mul_left 8 d
        rw [eq] at dd
        have cop : Nat.Coprime (8^(h+1)) 9 := Nat.Coprime.pow_left _ (by decide)
        rw [Nat.pow_succ'] at cop
        exact cop.dvd_of_dvd_mul_left dd
      · intro d
        have dd := Nat.dvd_trans d (Nat.dvd_mul_left _ 9)
        rw [← eq] at dd
        exact ⟨e,Nat.dvd_of_mul_dvd_mul_left (by decide) dd⟩
    · exact ⟨fun p => False.elim (e p.1),
        fun d => False.elim (e (first.mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) d)))⟩

/-- A run of h shortest returns is one dyadic class of the S-index k.
In particular these strictly expanding runs can be arbitrarily long. -/
theorem short_run_iff (k h : Nat) :
    (∀ i, i < h → gap (orbit landing i (27*k+20)) = 3) ↔ 8^h ∣ k+1 := by
  have hx : InS (27*k+20) := by unfold InS; omega
  rw [short_run hx,show 27*k+20+7 = 27*(k+1) by omega]
  have cop : Nat.Coprime (8^h) 27 := Nat.Coprime.pow_left _ (by decide)
  exact ⟨cop.dvd_of_dvd_mul_left, fun d => Nat.dvd_trans d (Nat.dvd_mul_left _ 27)⟩

theorem short_run_formula {x h : Nat} (hx : InS x)
    (run : ∀ i, i < h → gap (orbit landing i x) = 3) :
    8^h * (orbit landing h x + 7) = 9^h * (x+7) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    obtain ⟨e,tail⟩ := (short_run_step x h).mp run
    have eq := (landing_gap_three hx e).2.1
    have hy : InS (landing x) := by unfold InS at *; omega
    rw [orbit,Nat.pow_succ',Nat.pow_succ 9,Nat.mul_assoc,ih hy tail,
      Nat.mul_left_comm,eq,Nat.mul_assoc]

end Collatz
