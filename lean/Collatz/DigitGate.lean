import Collatz.DigitDensity

/-!
# A computable stopping rule for the exact walk

Stop on a value at most $2^{20}$ or a one at bit $b$
(`Digit.target`). The first case is a known convergence
region. In the second case we have located a designated
class of states. No claim of convergence is implicit
in reaching that class.

Given $x<2^{k+20}$, inspect times zero through
$$
         \left\lfloor\frac{41704+1265k}{62}\right\rfloor+1.
$$
If none passes the test, all states including the endpoint
exceed $2^{20}$. The bound with $H=0$ now contradicts our
choice of time (`Digit.within`). The program takes $k$
to be the bit length minus 20, truncated at zero
(`Digit.limit`). It reports the **first** qualifying time
(`Digit.first`, `Digit.search_ok`). For $x<2^{64}$ the time
bound is at most 1571. It uses exact arithmetic even for
such starts.

There is also a fixed-length alternative (`Digit.descent`).
If none of the first 673 inputs passes, the endpoint is
strictly below the start. Otherwise a nondecreasing endpoint
would let us take $k=0$, and $62\cdot673>41704$.

## Exercise 52.1

**Statement.** In the fixed-length test, why is it safe to
omit the endpoint when looking for a set digit? Why does the
variable-length proof include it in the test for a small value?

<details class="proof" markdown="1">
<summary>Solution</summary>

The digit count only concerns inputs. In the fixed-length
argument a small endpoint is itself a strict drop, since the
first input was large. For the longer test the endpoint
could be far below the start. We use its size to justify
$x\le 2^k y$, and therefore check it as well.

</details>
-/

namespace Collatz.Digit

def target (b x : Nat) : Prop := x ≤ 2^20 ∨ bit b x = 1

instance (b x : Nat) : Decidable (target b x) :=
  inferInstanceAs (Decidable (x ≤ 2^20 ∨ bit b x = 1))

def seek (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if target b x then 0 else seek b n (T x) + 1

def limit (x : Nat) := (41704 + 1265*(x.log2+1-20))/62+1

def first (b x : Nat) := seek b (limit x) x

theorem seek_spec {b n x : Nat} (someHit : ∃ i ≤ n, target b (walk i x)) :
    seek b n x ≤ n ∧ target b (walk (seek b n x) x) ∧
      ∀ i < seek b n x, ¬ target b (walk i x) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨i,p,a⟩ := someHit
    have := Nat.eq_zero_of_le_zero p
    subst i
    exact ⟨Nat.le_refl _, a, fun _ h => by change _ < 0 at h;omega⟩
  | succ n ih =>
    rw [seek]
    split
    · rename_i good
      exact ⟨Nat.zero_le _,good,fun _ h => by omega⟩
    · rename_i skip
      obtain ⟨i,p,a⟩ := someHit
      cases i with
      | zero => exact False.elim (skip a)
      | succ i =>
        obtain ⟨l,q,r⟩ := ih (x:=T x) ⟨i,by omega,a⟩
        refine ⟨by omega,q,?_⟩
        intro j u
        cases j with
        | zero => exact skip
        | succ j => exact r j (by omega)

theorem within {b : Nat} (hb : 0 < b) (cap : Cap b 5 3 104) {x k t : Nat}
    (size : x ≤ 2^(k+20)) (enough : 41704 + 1265*k < 62*t) :
    ∃ i ≤ t, target b (walk i x) := by
  apply Classical.byContradiction
  intro none
  have big (i : Nat) (s : i ≤ t) : 2^20 < walk i x :=
    Nat.lt_of_not_ge fun u => none ⟨i,s,.inl u⟩
  have z : hits b T t x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨i,l,v⟩ := positive_hits.mp p
    exact none ⟨i,by omega,.inr v⟩
  have hi : High T t x := by
    intro i u
    change 2^15 ≤ walk i x
    have := big i (by omega)
    omega
  have l := big t (Nat.le_refl _)
  rw [Nat.pow_add] at size
  have s := Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_of_lt l))
  have a := dates hb (exact_match b) cap (fun _ => Nat.le_refl _) hi s
    (show 0 < walk t x by omega)
  omega

theorem search_ok {b : Nat} (hb : 0 < b) (cap : Cap b 5 3 104) (x : Nat) :
    first b x ≤ limit x ∧ target b (walk (first b x) x) ∧
      ∀ i < first b x, ¬ target b (walk i x) := by
  apply seek_spec
  refine within hb cap (k:=x.log2+1-20) ?_ ?_
  · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=x)))
      (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold limit
    omega

theorem descent {b : Nat} (hb : 0 < b) (cap : Cap b 5 3 104)
    {x : Nat} (pos : 0 < x) :
    (∃ i < 673, target b (walk i x)) ∨ walk 673 x < x := by
  by_cases someHit : ∃ i < 673, target b (walk i x)
  · exact .inl someHit
  right
  apply Nat.lt_of_not_ge
  intro cmp
  have hi : High T 673 x := by
    intro i l
    have a : 2^20 < walk i x := Nat.lt_of_not_ge fun v => someHit ⟨i,l,.inl v⟩
    change 2^15 ≤ walk i x
    omega
  have a := dates hb (exact_match b) cap (fun _ => Nat.le_refl _) hi
    (k:=0) (by rw [Nat.pow_zero,Nat.one_mul];exact cmp) (walk_pos pos 673)
  obtain ⟨i,h,p⟩ := positive_hits.mp (show 0 < hits b T 673 x by omega)
  exact someHit ⟨i,h,.inr p⟩

theorem reduction {b : Nat} (hb : 0 < b) (cap : Cap b 5 3 104) :
    ShortcutConjecture ↔ ∀ x, 0 < x → bit b x = 1 → Reaches T x 1 := by
  refine ⟨fun cc x p _ => cc x p,?_⟩
  intro good x p
  refine Reaches.trans (y:=walk (first b x) x) ⟨_,rfl⟩ ?_
  have q := walk_pos p (first b x)
  rcases (search_ok hb cap x).2.1 with h|h
  · exact Prefix.reaches20 _ q h
  · exact good _ q h

end Collatz.Digit