import Collatz.SyracuseCost
import Collatz.InverseProfile

/-!
# One extra ternary digit for an exact cost

For an inverse tree it is natural to insist that the
ancestor can itself have an odd predecessor. This means
asking for an odd source prime to three
(`InverseTime.UnitStart`). A multiple of three cannot
follow a rise, even with more halvings. For every other odd
integer the construction in `InverseTime.one_predecessor`
gives a predecessor.

**Theorem.** Let $m$ be the first time from an odd
source, possibly a multiple of three. With $h\ge3$
rises, **every** cost from $m+6$ onwards is attainable
even with the coprimality condition. With two rises
the corresponding bound is $m+10$. Both bounds are
sharp. We prove sufficiency here and necessity next.

Here is a finite test (`InverseTime.possible`) for either
choice of source. The arguments are a switch for the extra
condition, a time, a rise count and a target. Work backwards
one step. At $y$ we may come from $2y$ or, if
$y\equiv2\bmod3$, from $(2y-1)/3$. The latter choice uses
up one rise. With time left but no rises left the test can
already report failure. The first input has to be odd.
-/

namespace Collatz.InverseTime

open FirstRows

def possible (unit : Bool) : Nat → Nat → Nat → Bool
  | 0, h, y => decide (h=0 ∧ y%2=1 ∧ (unit=true → y%3≠0))
  | _+1, 0, _ => false
  | t+1, h+1, y => possible unit t (h+1) (2*y) ||
      (decide (y%3=2) && possible unit t h (prior y))

theorem last_count (t x : Nat) : oddCount (t+1) x=oddCount t x + walk t x%2 := by
  rw [oddCount_add]
  simp [oddCount]

theorem possible_iff (b : Bool) (t h y : Nat) : possible b t h y = true ↔
    ∃ x, x%2=1 ∧ (b=true → x%3≠0) ∧ walk t x=y ∧ oddCount t x=h := by
  induction t generalizing h y with
  | zero =>
    rw [possible,decide_eq_true_eq]
    constructor
    · rintro ⟨a,o,u⟩
      exact ⟨y,o,u,rfl,a.symm⟩
    rintro ⟨x,o,u,rfl,r⟩
    exact ⟨r.symm,o,u⟩
  | succ t ih =>
    cases h with
    | zero =>
      simp only [possible,Bool.false_eq_true,false_iff]
      rintro ⟨x,o,_,_,e⟩
      rw [oddCount,o] at e
      omega
    | succ h =>
      rw [possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,ih]
      constructor
      · rintro (⟨x,o,u,e,r⟩|⟨a,x,o,u,e,r⟩)
        · exact ⟨x,o,u,by rw [walk,orbit_succ,preimages];exact Or.inl e,
            by rw [last_count,e,r];simp⟩
        · exact ⟨x,o,u,by rw [walk,orbit_succ,preimages];exact Or.inr ⟨a,e⟩,
            by rw [last_count,e,r];unfold prior;omega⟩
      · rintro ⟨x,o,u,e,r⟩
        rw [walk,orbit_succ,preimages] at e
        rw [last_count,walk] at r
        rcases e with a|⟨a,p⟩
        · exact Or.inl ⟨x,o,u,a,by rw [a] at r;omega⟩
        · exact Or.inr ⟨a,x,o,u,p,by rw [p] at r;unfold prior at r;omega⟩

theorem possible_odd (t h y : Nat) :
    possible false t h y = true ↔ OddStart h y t := by simp [possible_iff,OddStart]

theorem possible_unit (t h y : Nat) :
    possible true t h y = true ↔ UnitStart h y t := by simp [possible_iff,UnitStart]

/-!
For a fixed positive time and $h$ rises, replacing $y$ by
another target in the same class modulo $3^{h+1}$ gives
the same answer. Doubling respects any modulus. The odd
predecessor divides by three, spending one ternary digit.
The last digit checks the source. If we do not insist on
coprimality we saw earlier that $h$ digits suffice.
-/

theorem same_trit {y z h : Nat} (a : y%3^(h+1)=z%3^(h+1)) : y%3=z%3 := by
  have p : 3 ∣ 3^(h+1) := by rw [Nat.pow_succ'];exact Nat.dvd_mul_right _ _
  have e := congrArg (·%3) a
  rwa [Nat.mod_mod_of_dvd y p,Nat.mod_mod_of_dvd z p] at e

theorem same_prior {y z h : Nat} (a : y%3^(h+1)=z%3^(h+1)) :
    prior y%3^h=prior z%3^h := by
  rw [Nat.pow_succ'] at a
  have e := congrArg (·/3) a
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at e
  unfold prior
  rw [Nat.add_mod,Nat.mul_mod,e,← Nat.mul_mod,← Nat.add_mod]

theorem possible_period (b : Bool) {t h y z : Nat} (p : 0<t)
    (a : y%3^(h+1)=z%3^(h+1)) : possible b t h y=possible b t h z := by
  induction t generalizing h y z with
  | zero => omega
  | succ t ih =>
    cases h with
    | zero => rfl
    | succ h =>
      have e : 2*y%3^(h+1+1)=2*z%3^(h+1+1) := by
        rw [Nat.mul_mod,a,← Nat.mul_mod]
      rw [possible,possible,same_trit a]
      cases t with
      | zero =>
        cases h with
        | succ h => simp [possible]
        | zero =>
          have eq := same_trit (same_prior a)
          have odd (x : Nat) : prior x%2=1 := by unfold prior;omega
          simp [possible,eq,odd]
      | succ t => rw [ih (by omega) e,ih (by omega) (same_prior a)]

/-!
We need a short list of costs for each of the residues at
depths two and three. Start at time zero and increase the
candidate while it fails the odd-source test. The budget
of $4h$ tests comes from `InverseTime.unit_bound`. For the
argument below, even an underestimate of the first time
would suffice.
-/

def scan (h y : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 =>
    let m := scan h y fuel
    if possible false m h y then m else m+1

theorem scan_le {h y t : Nat} (p : OddStart h y t) (fuel : Nat) :
    scan h y fuel ≤ t := by
  induction fuel with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [scan]
    split
    · exact ih
    · rename_i f
      have ne : scan h y n ≠ t := by
        intro e
        rw [e] at f
        exact f ((possible_odd t h y).mpr p)
      omega

theorem scan_correct {h y m : Nat} (a : First h y m) {n : Nat} (l : m≤n) :
    scan h y n=m := by
  have aux (k : Nat) : scan h y k=m ∨ scan h y k=k := by
    induction k with
    | zero => exact Or.inr rfl
    | succ k ih =>
      simp only [scan]
      split
      · rename_i e
        exact Or.inl (Nat.le_antisymm (scan_le a.1 k) (a.2 _ ((possible_odd ..).mp e)))
      · rename_i e
        rcases ih with p|p
        · rw [p] at e
          exact False.elim (e ((possible_odd ..).mpr a.1))
        · right;omega
  have := scan_le a.1 n
  rcases aux n with e|e <;> omega

def sixTests (h d y : Nat) : Bool :=
  let m := scan h y (4*h)
  (List.range 6).all fun i => possible true (m+d+i) h y

theorem depth_two : ∀ i : Fin 27, i.val%3≠0 → sixTests 2 10 i.val=true := by
  decide +kernel

theorem depth_three : ∀ i : Fin 81, i.val%3≠0 → sixTests 3 6 i.val=true := by
  decide +kernel

/-!
## Exercise 18.3

**Statement.** An odd source $x$ reaches $y$ with
a positive number of rises. Find a new odd source adding
six steps, preserving the number of rises and keeping
the starting residue modulo three. Why do six consecutive
successes suffice?

<details class="proof" markdown="1">
<summary>Solution</summary>

Use $x\mapsto4x+1$ three times. The first
application adds two steps because $T(4x+1)=4T(x)$.
Each application adds one modulo three, so the final
source $64x+21$ is congruent to $x$ modulo three.
Now take any later time. Subtract a multiple of six to
get back to one of the six successes. Apply the formula
as often as needed to restore the time.

</details>
-/

theorem UnitStart.plus_six {h y t : Nat} (q : UnitStart h y t) (p : 0<h) :
    UnitStart h y (t+6) := by
  have l := q.odd.any.bound
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨x,o,u,e,r⟩ := q
    have a := lift_odd o t
    have b := lift_odd (show (4*x+1)%2=1 by omega) (t+2)
    have c := lift_odd (show (4*(4*x+1)+1)%2=1 by omega) (t+4)
    exact ⟨4*(4*(4*x+1)+1)+1,by omega,by omega,c.1.trans (b.1.trans (a.1.trans e)),
      c.2.trans (b.2.trans (a.2.trans r))⟩

theorem UnitStart.pad {h y t : Nat} (q : UnitStart h y t) (p : 0<h) (n : Nat) :
    UnitStart h y (t+6*n) := by
  induction n with
  | zero => exact q
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.plus_six p

theorem six_suffice {h y t d k : Nat} (p : 0<h) (z : 0<d)
    (tab : ∀ i : Fin (3^(h+1)), i.val%3≠0 → sixTests h d i.val=true)
    (a : OddStart h y t) (l : t+d≤k) : UnitStart h y k := by
  let r := y%3^(h+1)
  have eq : r%3^(h+1)=y%3^(h+1) := Nat.mod_mod _ _
  have ok : r%3≠0 := by rw [same_trit eq];exact a.prime p
  let m := scan h r (4*h)
  have b : m ≤ t := by
    apply scan_le
    rw [← possible_odd, possible_period false (Nat.lt_of_lt_of_le p a.any.bound) eq]
    exact (possible_odd ..).mpr a
  let j := k-(m+d)
  have e : k=m+d+j%6+6*(j/6) := by
    have := Nat.mod_add_div j 6
    unfold j at *
    omega
  have tests : sixTests h d r=true := tab ⟨r,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ok
  have step : possible true (m+d+j%6) h r=true :=
    List.all_eq_true.mp tests _ (List.mem_range.mpr (Nat.mod_lt j (by decide)))
  rw [possible_period true (by omega) eq] at step
  rw [e]
  exact ((possible_unit ..).mp step).pad p (j/6)

/-!
A reason to study one small depth is that we can change
just a prefix. Stop an odd-start trajectory as soon as it
has made three rises. Any replacement reaching that value
with three rises can be followed by the original suffix.
Thus every delay guaranteed at depth three is guaranteed
at every greater depth. No information about the suffix is
needed. The proof strips its steps off from the end.
-/

theorem change_prefix {a n : Nat}
    (small : ∀ y t, OddStart a y t → UnitStart a y (t+n))
    {h y t : Nat} (p : a≤h) (e : OddStart h y t) (z : 0<a) : UnitStart h y (t+n) := by
  induction t generalizing h y with
  | zero => have := e.any.bound;omega
  | succ t ih =>
    by_cases eq : a=h
    · subst h
      exact small y _ e
    obtain ⟨x,o,rfl,rfl⟩ := e
    have l : a≤oddCount t x := by
      rw [last_count] at p eq
      omega
    obtain ⟨v,k,u,b,c⟩ := ih l (show OddStart _ (walk t x) t from ⟨x,o,rfl,rfl⟩)
    rw [Nat.succ_add]
    refine ⟨v,k,u,?_,?_⟩
    · unfold walk at *
      rw [orbit_succ,orbit_succ,b]
    · rw [last_count,last_count,b,c]

theorem every_cost {h y t k : Nat} (b : 3≤h) (p : OddStart h y t) (l : t+6≤k) :
    UnitStart h y k := by
  have e : k=t+(k-t) := by omega
  rw [e]
  apply change_prefix (a:=3) _ b p (by decide)
  intro v s q
  exact six_suffice (by decide) (by decide) depth_three q (by omega)

theorem every_cost_two {y t k : Nat} (p : OddStart 2 y t) (l : t+10≤k) :
    UnitStart 2 y k :=
  six_suffice (by decide) (by decide) depth_two p l

theorem cost_list {h y m : Nat} (b : 3≤h) (p : First h y m) (k : Nat) :
    UnitStart h y k ↔ m+6≤k ∨ m≤k ∧ k<m+6 ∧ possible true k h y = true := by
  constructor
  · intro q
    by_cases e : m+6≤k
    · exact Or.inl e
    exact Or.inr ⟨p.2 _ q.odd,by omega,(possible_unit ..).mpr q⟩
  · rintro (e|⟨_,_,e⟩)
    · exact every_cost b p.1 e
    exact (possible_unit ..).mp e

end Collatz.InverseTime
