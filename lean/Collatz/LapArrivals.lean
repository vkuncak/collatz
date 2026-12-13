import Collatz.Arrivals
import Collatz.Index
import Collatz.Adjacent

/-!
# Short incoming paths to landings and the first lap of a cycle

Suppose the reference start lies on a cycle of least period $p$
(`Arrivals.Lap`). A short incoming path to a late point, if already present at
an earlier date, can force a repetition before a full period. The period
assumption therefore gives a lower bound on the later value.

Precisely, keep $B,L$ fixed. Suppose the missing count is unchanged from $a$
to $j$, where $a+4<j$ and $j+L<p+4$. If $y=T^j(n)$ belongs to $S$, then
$27B+50\le16y$ (`Arrivals.Lap.landing_bound`). The bound on $j+L$ specifies
how close to the end of the lap this reasoning still applies.
-/

namespace Collatz.Arrivals

variable {n B L a j k p : Nat}

/-- The periodic point n has no earlier positive return. -/
structure Lap (n p : Nat) : Prop where
  pos : 0 < p
  loop : walk p n = n
  least : ∀ i, 0 < i → i < p → walk i n ≠ n

theorem Lap.separated (c : Lap n p) {s t : Nat} (lt : s < t) (range : t < s+p) :
    walk s n ≠ walk t n := by
  induction s generalizing t with
  | zero => exact fun e => c.least _ lt (by omega) e.symm
  | succ s ih =>
    intro e
    cases t with
    | zero => omega
    | succ t =>
      apply ih (t := t) (by omega) (by omega)
      have cancel (i : Nat) : walk (p-1) (walk (i+1) n) = walk i n := by
        have pos := c.pos
        rw [show walk (p-1) (walk (i+1) n) = walk (i+1+(p-1)) n from
              (orbit_add T _ _ _).symm,show i+1+(p-1) = p+i by omega,
            show walk (p+i) n = walk i (walk p n) from orbit_add T _ _ _,c.loop]
      exact (cancel s).symm.trans ((congrArg (walk (p-1)) e).trans (cancel t))

theorem Lap.flat (c : Lap n p) (range : j+L < p)
    (eq : missing n L j B = missing n L a B)
    {m u : Nat} (pos : 0 < m) (gap : a+u < j) (meet : walk u m = walk j n) :
    B+1 ≤ m := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨v,lt,hi,e⟩ := repeat_of_short gap pos small meet eq
  exact c.separated lt (by omega) e

/-- With r+1 ternary factors in 4y+1, an inverse word of length
r+2 is available. It has r odd inputs followed by 01. -/
theorem odd_visitor {y r w m : Nat} (trits : 4*y+1 = 3^(r+1)*w)
    (source : m+1 = 2^r*w) : walk (r+2) m = y := by
  have h := odd_run_shift source
  rw [Nat.pow_succ',Nat.mul_assoc,← h] at trits
  rw [show walk (r+2) m = walk 2 (walk r m) from orbit_add T r 2 m]
  change T (T (walk r m)) = y
  have a : T (walk r m) = walk r m / 2 := by rw [T]; split <;> omega
  rw [a,T]; split <;> omega

/-- Each extra factor of three in 4k+3 improves the necessary
height by a factor of 3/2 in the shifted coordinates. -/
theorem Lap.index_bound (c : Lap n p) (range : j+L < p)
    (eq : missing n L j B = missing n L a B) (hit : walk j n = point k)
    {d w : Nat} (digits : 4*k+3 = 3^d*w) (gap : a+(d+4) < j) :
    B+2 ≤ 2^(d+2)*w := by
  have pw : 0 < w := Nat.pos_of_ne_zero fun z => by rw [z,Nat.mul_zero] at digits; omega
  have low : 4 ≤ 2^(d+2)*w := by
    rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) pw)
  have trits : 4*walk j n+1 = 3^(d+2+1)*w := by
    rw [hit,point,show d+2+1 = 3+d by omega,Nat.pow_add,Nat.mul_assoc,← digits]
    omega
  have e := odd_visitor (m := 2^(d+2)*w-1) trits (by omega)
  have h := c.flat range eq (by omega) gap e
  omega

/-- The universal arrival word 1101. -/
theorem to_point (k : Nat) : walk 4 (16*k+11) = point k := by
  change T (T (T (T (16*k+11)))) = 27*k+20
  have a : T (16*k+11) = 24*k+17 := by rw [T]; split <;> omega
  have b : T (24*k+17) = 36*k+26 := by rw [T]; split <;> omega
  have d : T (36*k+26) = 18*k+13 := by rw [T]; split <;> omega
  rw [a,b,d,T]; split <;> omega

private theorem visitor {y : Nat} (hit : InS y) :
    ∃ m, 0 < m ∧ walk 4 m = y ∧ 16*y = 27*m+23 := by
  obtain ⟨k,rfl⟩ : ∃ k, y = point k := ⟨y/27,(point_index hit).symm⟩
  exact ⟨16*k+11,by omega,to_point k,by unfold point; omega⟩

/-- A sufficiently low landing either spends a source or creates a
bounded repetition. No hypothesis about other visits to the section. -/
theorem landing_or_repeat (gap : a+4 < j) (hit : InS (walk j n))
    (eq : missing n L j B = missing n L a B) :
    27*B+50 ≤ 16*walk j n ∨
      ∃ v, a+4 < v ∧ v ≤ j+a+L ∧ walk (a+4) n = walk v n := by
  obtain ⟨m,pos,e,aff⟩ := visitor hit
  by_cases low : m ≤ B
  · exact .inr (repeat_of_short gap pos low e eq)
  · exact .inl (by omega)

/-- The bound still holds inside the first lap of a cycle.
The four-step arm lets j reach p when the slack is zero. -/
theorem Lap.landing_bound (c : Lap n p) (range : j+L < p+4) (gap : a+4 < j)
    (hit : InS (walk j n)) (eq : missing n L j B = missing n L a B) :
    27*B+50 ≤ 16*walk j n := by
  rcases landing_or_repeat gap hit eq with h|⟨v,lt,hi,e⟩
  · exact h
  · exact (c.separated lt (by omega) e).elim

end Collatz.Arrivals
