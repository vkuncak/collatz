import Collatz.Peaks
import Collatz.Adjacent
import Collatz.PowerLift

/-!
# Growth in shortcut time and a second climb after an extremal landing

The bound and its exact rising condition appear together below. To
prove `PeakTail.envelope`, multiply the one-step inequalities
$2(T(x)+1)\le3(x+1)$ along the walk. Equality holds on odd steps.
Conversely, after a rise the next shifted value is three times half the
previous one. Since three is odd, each further rise requires another
factor of two in the original shifted value.
-/

namespace Collatz.PeakTail

/-- The exponential envelope uses the actual shortcut clock. -/
theorem envelope (x t : Nat) :
    2^t * (walk t x + 1) ≤ 3^t * (x+1) := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have step : 2*(T x + 1) ≤ 3*(x+1) := by unfold T; split <;> omega
    rw [Nat.pow_succ', Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih (T x)))
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ step)

/-- A block of r consecutive increases. -/
theorem climb {x r : Nat} (div : 2^r ∣ x+1) :
    (∀ i, i < r → walk i x < walk (i+1) x) ∧
    2^r * (walk r x+1) = 3^r * (x+1) := by
  obtain ⟨w,hw⟩ := div
  constructor
  · intro i lt
    have split : x+1 = 2^i * (2^(r-i)*w) := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega),← hw]
    have h := odd_run_shift split
    rw [show r-i = (r-i-1)+1 by omega, Nat.pow_succ', Nat.mul_assoc 2,
        Nat.mul_left_comm (3^i)] at h
    rw [show walk (i+1) x = T (walk i x) from orbit_succ T _ _, T]
    split <;> omega
  · rw [odd_run_shift hw,hw,Nat.mul_left_comm]

/-- A rising prefix of length r occurs exactly at −1 modulo 2^r. -/
theorem climb_iff (x r : Nat) :
    (∀ i, i < r → walk i x < walk (i+1) x) ↔ 2^r ∣ x+1 := by
  refine ⟨?_,fun h => (climb h).1⟩
  induction r generalizing x with
  | zero => exact fun _ => Nat.one_dvd _
  | succ r ih =>
    intro rises
    have first : x < T x := rises 0 (by omega)
    have eq : 2*(T x+1) = 3*(x+1) := by
      by_cases e : x%2 = 0
      · rw [T,ite_eq_left e] at first
        omega
      · rw [T,ite_eq_right e]
        omega
    have tail := ih (T x) (fun i lt => rises (i+1) (by omega))
    have dvd : 2^(r+1) ∣ 3*(x+1) := by
      rw [← eq,Nat.pow_succ']
      exact Nat.mul_dvd_mul_left _ tail
    have unit : Nat.Coprime (2^(r+1)) 3 := Nat.Coprime.pow_left _ (by decide)
    exact unit.dvd_of_dvd_mul_left dvd

/-!
## Choosing the next run of odd steps

One step beyond the first landing we are at
$U_n=(729^{n+1}-1)/8$. The next $r$ steps rise exactly when
$U_n\equiv-1\pmod{2^r}$. In fact `PeakTail.prescribe` realizes **every**
remainder in every interval of $2^r$ consecutive parameters $n$.

<details class="proof" markdown="1">
<summary>Proof</summary>

To lift a solution modulo $2^j$, compare $n$ and $n+2^j$. The difference
of their $U$ values is $729^{n+1}(729^{2^j}-1)/8$. The power calculation
gives exactly $j$ factors of two in this difference. The lower $j$ bits
stay fixed and the next bit flips. Choose the desired half of the
interval at each stage. For exactly $r$ rises, set the next bit of
$U_n$ to zero after its $r$ trailing ones.

</details>

For instance $n=0$ gives $U_0=91$, so the second climb is
$91\to137\to206$, then a fall to 103. The theorem chooses a new
starting point for each requested length.
-/

/-- The state one shortcut step after the first landing from `peak n`. -/
def after (n : Nat) := T (landing (peak n))

theorem after_peak (n : Nat) :
    walk (6*n+7) (peak n) = after n ∧ 8*after n + 1 = 729^(n+1) := by
  obtain ⟨g,h⟩ := landing_peak n
  have eq : 3^(6*n+6) = 729^(n+1) := by
    rw [show 6*n+6 = 6*(n+1) by omega,Nat.pow_mul]
  rw [eq] at h
  have md : 729^(n+1) % 8 = 1 := by
    rw [Nat.pow_mod,show 729%8 = 1 from rfl,Nat.one_pow]
  constructor
  · rw [show walk (6*n+7) (peak n) = T (walk (6*n+6) (peak n)) from
          orbit_succ T _ _, ← g]
    rfl
  · have half {a b : Nat} (e : 4*a+1=b) (m : b%8=1) : 8*T a + 1=b := by
      unfold T
      split <;> omega
    exact half h md

private theorem shift (r : Nat) :
    ∃ u, u%2 = 1 ∧ 729^(2^r) = 1 + 2^(r+3)*u := by
  obtain ⟨v,hv,eq⟩ := PowerLift.period r
  let z := 3^(2^(r+1))
  have mod : z%2 = 1 := by
    unfold z
    rw [Nat.pow_mod,show 3%2 = 1 from rfl,Nat.one_pow]
  refine ⟨v*(z*z+z+1),?_,?_⟩
  · have zz : z*z%2=1 := by rw [Nat.mul_mod,mod]
    rw [Nat.mul_mod,hv,Nat.one_mul,Nat.mod_mod]
    omega
  · have p : 729^(2^r) = z^3 := by
      unfold z
      rw [show 729 = 3^6 from rfl,← Nat.pow_mul,← Nat.pow_mul,Nat.pow_succ]
      congr 1
      omega
    change z = 1 + 2^(r+3)*v at eq
    rw [p, ← Nat.mul_assoc]
    grind

private theorem toggle (r n : Nat) :
    ∃ k, k%2 = 1 ∧ after (n+2^r) = after n + 2^r*k := by
  obtain ⟨u,odd,eq⟩ := shift r
  have a := (after_peak n).2
  have b := (after_peak (n+2^r)).2
  rw [show n+2^r+1=n+1+2^r by omega,Nat.pow_add,eq,
      Nat.mul_add,Nat.mul_one,Nat.pow_add 2 r 3,Nat.mul_comm (2^r),
      Nat.mul_assoc 8, Nat.mul_left_comm (729^(n+1)) 8,
      Nat.mul_left_comm (729^(n+1)) (2^r)] at b
  refine ⟨729^(n+1)*u,?_,by omega⟩
  rw [Nat.mul_mod,odd,Nat.pow_mod,show 729%2=1 from rfl,Nat.one_pow]

private theorem digit {a b p z : Nat} (eq : a%2 = b%2) :
    (z+p*a)%(p*2) = (z+p*b)%(p*2) := by
  conv => lhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div a 2]
  conv => rhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div b 2]
  rw [Nat.mul_add,Nat.mul_add p (b%2),← Nat.add_assoc,← Nat.add_assoc,
      ← Nat.mul_assoc,← Nat.mul_assoc,Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left,eq]

/-- In every interval of 2^r parameters, the step after the extremal
first landing takes every residue modulo 2^r. -/
theorem prescribe (r b C : Nat) :
    ∃ n, C ≤ n ∧ n < C+2^r ∧ after n % 2^r = b % 2^r := by
  induction r with
  | zero => exact ⟨C,Nat.le_refl _,by omega,by simp [Nat.mod_one]⟩
  | succ r ih =>
    obtain ⟨n,lo,hi,eq⟩ := ih
    obtain ⟨k,odd,step⟩ := toggle r n
    let p := 2^r
    let z := b%p
    let a := after n / p
    have rep : after n = z+p*a := by
      unfold a z p
      rw [← eq,Nat.mod_add_div]
    have finish (m j : Nat) (e : after m = z+p*j) (bit : j%2 = b/p%2) :
        after m % 2^(r+1) = b % 2^(r+1) := by
      rw [Nat.pow_succ,e]
      change (b%p+p*j)%(p*2) = b%(p*2)
      rw [digit bit,Nat.mod_add_div]
    rw [Nat.pow_succ]
    by_cases hit : a%2 = b/p%2
    · exact ⟨n,lo,by omega,finish _ _ rep hit⟩
    · refine ⟨n+2^r,by omega,by omega,finish _ (a+k) ?_ (by omega)⟩
      rw [step,rep,Nat.mul_add,Nat.add_assoc]

/-- Two climbs, with just two halving inputs before the end.
The second climb may be longer than the requested r steps. -/
theorem two_climbs (r C : Nat) :
    ∃ n, C ≤ n ∧ n < C+2^r ∧
      (∀ i, i < 6*n+4 → walk i (peak n) < walk (i+1) (peak n)) ∧
      (∀ j, j < r → walk (6*n+7+j) (peak n) < walk (6*n+7+j+1) (peak n)) ∧
      8 * 2^r * (walk (6*n+7+r) (peak n)+1) = 3^r * (729^(n+1)+7) := by
  obtain ⟨n,lo,hi,bits⟩ := prescribe r (2^r-1) C
  have p : 0 < 2^r := Nat.pow_pos (by decide)
  have div : 2^r ∣ after n + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,bits,← Nat.add_mod,
        Nat.sub_add_cancel p,Nat.mod_self]
  have start : 2^(6*n+4) ∣ peak n+1 := by
    rw [peak_formula,Nat.pow_add,Nat.pow_mul]
    exact ⟨3, by change 48*64^n=64^n*16*3; omega⟩
  have join (j : Nat) : walk (6*n+7+j) (peak n) = walk j (after n) := by
    rw [show walk (6*n+7+j) (peak n) = walk j (walk (6*n+7) (peak n)) from
      orbit_add T _ _ _,(after_peak n).1]
  obtain ⟨rise,endpt⟩ := climb div
  refine ⟨n,lo,hi,(climb start).1,?_,?_⟩
  · intro j lt
    rw [Nat.add_assoc _ j 1,join,join]
    exact rise _ lt
  · rw [join,Nat.mul_assoc,endpt,Nat.mul_left_comm,← (after_peak n).2,
        show 8*(after n + 1) = 8*after n + 1 + 7 by omega]

/-- Prescribe the exact number of subsequent increasing steps. -/
theorem exact_second (r C : Nat) :
    ∃ n, C ≤ n ∧ n < C+2^(r+1) ∧
      (∀ i, i < r → walk i (after n) < walk (i+1) (after n)) ∧
      walk (r+1) (after n) ≤ walk r (after n) := by
  obtain ⟨n,lo,hi,bits⟩ := prescribe (r+1) (2^r-1) C
  have p : 0 < 2^r := Nat.pow_pos (by decide)
  have b : (after n+1) % 2^(r+1) = 2^r := by
    rw [Nat.add_mod,bits,← Nat.add_mod,Nat.sub_add_cancel p,
      Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
  have dvd : 2^r ∣ after n+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd (after n+1)
        (show 2^r ∣ 2^(r+1) from Nat.pow_dvd_pow 2 (by omega)),b,Nat.mod_self]
  have h := (climb dvd).1
  refine ⟨n,lo,hi,h, Nat.le_of_not_gt ?_⟩
  intro last
  have more : 2^(r+1) ∣ after n+1 := by
    apply (climb_iff _ _).mp
    intro i lt
    by_cases e : i = r
    · rwa [e]
    · exact h _ (by omega)
  rw [Nat.dvd_iff_mod_eq_zero,b] at more
  omega

end Collatz.PeakTail
