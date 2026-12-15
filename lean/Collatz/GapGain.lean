import Collatz.GapNearby
import Collatz.GapExample
import Collatz.QuietCriterion

/-!
# A threshold for exact growth

At gaps 1 through 11 fix the two positions. After
$D$ steps the remainder stays below $2^b$.
Consequently it follows the exact shortcut without
overflow for the rest of the window. The ratio
comparison from [Chapter 58](Chapter58.html)
bounds the remaining shifted gain by $2^b$.
Even allowing a doubling on each earlier step,
$$
        T^t(x)+1\le 2^{b+D}(x+1)
$$
whenever the two bits stay clear (`Gap.bound_gain`).
This holds for **all** durations $t$.

At distance twelve the seven-step word has six odd
inputs. Copying $k$ laps gives at least $4^k$ times
the starting value while missing bits 25 and 37
(`Gap.twelve_gain`). Thus twelve is the **least
possible separation** allowing unbounded relative
gain for a fixed pair of zero positions
(`Gap.no_large_gain`, `Gap.unbounded`).

## Exercise 60.1

**Statement.** Why does six odd inputs in seven
steps suffice for the last factor-of-four estimate
on the exact copy?

<details class="proof" markdown="1">
<summary>Solution</summary>

Discard the positive additions on odd steps.
Each lap then contributes a factor of at least
$3^6/2^7=729/128>4$. The exact trajectory uses the
same parities as the machine for the prescribed
number of steps. We have made no claim about the
growth of the machine values themselves.

</details>

[Chapter 63](Chapter63.html) determines all pairs
at distance twelve that allow unbounded relative gain.
-/

namespace Collatz.Gap

open Digit Wrap Overflow

variable {b j n t x : Nat}

def LargeGain (b j : Nat) : Prop :=
  ∀ K, ∃ x>0, ∃ t, ZeroRun b t x ∧ ZeroRun (b+j) t x ∧ K*x<walk t x

theorem after_low (gap : 0<j) (limit : j≤11) (z : ZeroRun b (delay b j+n) x)
    (w : ZeroRun (b+j) (delay b j+n) x) :
    let y := walk (delay b j) x
    let r := y%2^(b+j+1)
    ∀ i≤n, walk i r=walk i y%2^(b+j+1) ∧ walk i r<2^b := by
  intro y r i d
  have l (k : Nat) (u : k≤n) : walk k y%2^(b+j+1)<2^b := by
    unfold y
    rw [walk,← orbit_add]
    exact exact_low checked gap limit (by omega) (z.shorter (by omega)) (w.shorter (by omega))
  have c : ZeroRun (b+j) n y := by
    intro i v
    unfold y
    rw [walk,← orbit_add]
    exact w _ (by omega)
  induction i with
  | zero => exact ⟨rfl,l 0 (by omega)⟩
  | succ i ih =>
    have v := ih (by omega)
    have h : T (walk i r)<2^(b+j) := by
      have u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b+1≤b+j)
      rw [Nat.pow_succ] at u
      unfold T
      have q := v.2
      split <;> omega
    have g : walk (i+1) r=walk (i+1) y%2^(b+j+1) := by
      rw [c.trace (i+1) d,orbit_succ,← c.trace i (by omega),← v.1,walk,orbit_succ]
      exact (Nat.mod_eq_of_lt h).symm
    exact ⟨g,by rw [g];exact l _ d⟩

theorem bound_gain (gap : 0<j) (limit : j≤11) (z : ZeroRun b t x)
    (w : ZeroRun (b+j) t x) :
    walk t x+1 ≤ 2^(b+delay b j)*(x+1) := by
  have up (i : Nat) : walk i x+1≤2^i*(x+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.two_pow_pos i
    have := Quiet.doubles i x
    omega
  by_cases c : t<delay b j
  · exact Nat.le_trans (up _) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide) (by omega)))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
  have a := after_low (b:=b) (j:=j) (n:=n) gap limit z w
  let y := walk (delay b j) x
  let r := y%2^(b+j+1)
  have h (i : Nat) (l : i<n) : walk i y%2=walk i r%2 := by
    have e : walk i r=walk i y%2^(b+j+1) := (a i (by omega)).1
    rw [e,Digit.parity (by omega)]
  have v : r+1≤y+1 := Nat.succ_le_succ (Nat.mod_le _ _)
  have u := Quiet.ratio (s:=1) (by decide) v h (Nat.le_of_eq (Nat.mul_comm _ _))
  have l : walk n y+1≤(y+1)*2^b := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
    (Nat.le_trans u (Nat.mul_le_mul_left _ (a n (Nat.le_refl _)).2))
  rw [walk,orbit_add,Nat.pow_add,Nat.mul_assoc]
  rw [Nat.mul_comm] at l
  exact Nat.le_trans l (Nat.mul_le_mul_left _ (up _))

theorem no_large_gain (gap : 0<j) (limit : j≤11) : ¬LargeGain b j := by
  intro h
  obtain ⟨s,p,n,z,w,l⟩ := h (2^(b+delay b j)*2)
  have q := Nat.le_trans (bound_gain gap limit z w)
    (Nat.mul_le_mul_left _ (by omega : s+1≤2*s))
  rw [← Nat.mul_assoc] at q
  omega

theorem twelve_gain (k : Nat) :
    ∃ y>0, ZeroRun 25 (7*k) y ∧ ZeroRun 37 (7*k) y ∧ 4^k*y ≤ walk (7*k) y := by
  let y := seed 37 start38 (7*k) + 2^(38+7*k)*1
  have v : shadow (37+1) (7*k) start38 y :=
    realize (by decide : start38<2^(37+1)) (7*k) 1
  refine ⟨y,Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)),
    ?_,quiet (by decide) v,?_⟩
  · intro i u
    rw [← bit_mod (a:=37+1) (by decide),v i u]
    exact (always _).2
  have h := TwoSided.backward (7*k) y
  rw [shadow_count v,repeat_odd (w:=38) seven_steps.1,
      show odds 38 7 start38=6 by decide +kernel,Nat.pow_mul,Nat.pow_mul] at h
  have p := Nat.pow_le_pow_left (by decide : 2^7*4≤3^6) k
  rw [Nat.mul_pow] at p
  have d := Nat.le_trans (Nat.mul_le_mul_right y p) h
  rw [Nat.mul_assoc] at d
  exact Nat.le_of_mul_le_mul_left d (Nat.pow_pos (Nat.two_pow_pos _))

theorem unbounded : LargeGain 25 12 := by
  intro K
  obtain ⟨y,p,z,w,g⟩ := twelve_gain K
  have e := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=K))
    (Nat.pow_le_pow_left (by decide : 2≤4) K)
  exact ⟨y,p,_,z,w,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e p) g⟩

end Collatz.Gap
