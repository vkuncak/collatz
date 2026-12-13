import Collatz.Coordinated

/-!
# Does a short start actually exist?

The theorem `Coordinated.gain` assumes a count of odd inputs. The proof answers
two existence questions about this count.

1. Given $m,n$, can we realize the count? Yes. Start with
   $2^n(2^{m+19n}-1)$. There are $n$ halvings followed by $m+19n$
   odd inputs. For $n>0$ this costs $m+20n$ bits.
2. Given $n>0$, can we **choose** $m$ and realize the count with
   just $m+17n$ bits? Yes, even with a prescribed pattern of falls.
   The proof below gives such an $m$ in every sufficiently long interval.

**Open question** Can we meet the second size bound with
$m\le100n$ for arbitrarily large $n$? This would give the fixed
exponent $46/29$.

## What the witnesses establish

First we check the elementary construction (`Coordinated.count_witness`).
The count is taken at
departure times, so the value immediately after the final rise is
not counted.
-/

namespace Collatz.Coordinated

private theorem halve_first (n y t : Nat) :
    oddCount (n+t) (2^n*y) = oddCount t y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, oddCount, Nat.pow_succ', Nat.mul_assoc]
    simp [T, ih]

theorem count_witness (m n : Nat) :
    oddCount (m+20*n) (2^n*(2^(m+19*n)-1)) = m+19*n := by
  rw [show m+20*n = n+(m+19*n) by omega, halve_first]
  apply initial_count (z := 1)
  rw [Nat.mul_one, Nat.sub_add_cancel (Nat.two_pow_pos _)]

/-!
## One more prescribed bit at a time

Suppose $A$ is odd and $3A+B$ is divisible by eight. Then every odd
$m$ gives $A3^m+B$ divisible by eight. Start with an odd $m$ and
suppose we already have divisibility by $2^{j+3}$. By `PowerLift.period`,
adding $2^{j+1}$ to $m$ adds an odd multiple of $2^{j+3}$ to the
expression. Exactly one of the two choices has the next bit zero.

Each extra bit doubles the search interval. Only one choice between
two candidates is needed at each stage. The length of the resulting
climb can grow exponentially in the number of such choices.
-/

theorem lift_sum {A B : Nat} (odd : A%2 = 1) (base : 8 ∣ A*3+B)
    (j C : Nat) :
    ∃ m, C ≤ m ∧ m < C+2^(j+1) ∧ 2^(j+3) ∣ A*3^m+B := by
  induction j with
  | zero =>
    refine ⟨2*(C/2)+1, by omega, by omega, ?_⟩
    change 8 ∣ A*3^(2*(C/2)+1)+B
    rw [Nat.dvd_iff_mod_eq_zero] at base ⊢
    have h : 3^(2*(C/2)+1)%8 = 3 := by
      rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod,
          show 3^2%8 = 1 from rfl, Nat.one_pow]
    rw [Nat.add_mod, Nat.mul_mod, h]
    rw [Nat.add_mod, Nat.mul_mod] at base
    exact base
  | succ j ih =>
    obtain ⟨m,lo,hi,q,eq⟩ := ih
    obtain ⟨u,hu,per⟩ := PowerLift.period j
    have odd' : (A*3^m*u)%2 = 1 := by
      rw [Nat.mul_mod, hu, Nat.mul_mod A, odd, Nat.pow_mod, show 3%2 = 1 from rfl,
        Nat.one_pow]
    have next : A*3^(m+2^(j+1))+B = 2^(j+3)*(q+A*3^m*u) := by
      rw [Nat.pow_add, per]
      grind
    rw [Nat.pow_succ 2 (j+1), Nat.pow_succ 2 (j+3)]
    by_cases good : 2 ∣ q
    · exact ⟨m,lo,by omega,eq ▸ Nat.mul_dvd_mul_left _ good⟩
    · refine ⟨m+2^(j+1),by omega,by omega,?_⟩
      rw [next]
      exact Nat.mul_dvd_mul_left _ (by omega)

/-!
## A freely prescribed continuation

Let $d$ be 5 modulo 8 and take $x=2^m(4d)-1$. After the first $m$
odd steps the shifted value is $4d3^m$. Prescribe two more rises, a
fall and two rises, then **any** list $w$ of parities. If $h$ is the
number of odd entries of $w$, the numerator from `word_iff` at time
$m$ becomes

$$
 4\left(3^h(81d\,3^m+9)+8C(w)\right).
$$

Cancel the 4. The expression left in parentheses is divisible by 8
at $m=1$, since $81\cdot5\cdot3+9$ is divisible by 8. Its coefficient
of $3^m$ is odd. Use the lifting lemma once for each bit of $w$.
This lets us prescribe every bit after the first five, even if we
require $m$ to exceed a given threshold.
-/

/-- Put two rises, a fall and two more rises in front of the chosen suffix. -/
def withFall (w : List Bool) := [true,true,false,true,true] ++ w

theorem prescribe {d : Nat} (hd : d%8 = 5) (w : List Bool) (C : Nat) :
    ∃ m x, C ≤ m ∧ m < C+2^(w.length+1) ∧ x+1 = 2^m*(4*d) ∧
      matchesWord (walk m x) (withFall w) := by
  let a := 3^(rises w)
  have ha : a%2 = 1 := by
    unfold a
    rw [Nat.pow_mod, show 3%2 = 1 from rfl, Nat.one_pow]
  have odd : (a*81*d)%2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod a, ha, show d%2 = 1 by omega]
  have base : 8 ∣ a*81*d*3 + (a*9 + 8*correction w) := by
    have : d = 5+8*(d/8) := by omega
    refine ⟨a*(153+243*(d/8))+correction w,?_⟩
    grind
  obtain ⟨m,lo,hi,q,hq⟩ := lift_sum odd base w.length C
  let x := 2^m*(4*d)-1
  have hx : x+1 = 2^m*(4*d) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  refine ⟨m,x,lo,hi,hx,(word_iff _ _).mpr ?_⟩
  have ht := odd_run_shift hx
  have form : numerator (walk m x) (withFall w) =
      4*(a*81*d*3^m + (a*9 + 8*correction w)) := by
    unfold numerator withFall
    rw [ht, rises_append, correction_append, Nat.pow_add]
    change 3^4 * a * (3^m * (4*d)) + (a*36 + 2^5 * correction w) = _
    grind
  have len : (withFall w).length = 2+(w.length+3) := by
    simp [withFall]
    omega
  rw [len, Nat.pow_add, form, hq, ← Nat.mul_assoc]
  exact Nat.dvd_mul_right _ _

/-!
## Hitting the right bit length

For $n>0$ set $d=2^{17n-3}+5$, so

$$
 x=2^m(2^{17n-1}+20)-1.
$$

This gives exactly $m+17n$ bits, and $d$ is 5 modulo 8 as required.
If $w$ completes our first five parities to $20n$ bits with $19n$
rises, we get the hypotheses of `Coordinated.gain`. We can arrange this inside
any interval of $2^{20n-4}$ consecutive choices for $m$.
-/

theorem prescribed_count {n : Nat} (hn : 0 < n) (C : Nat) {w : List Bool}
    (len : w.length + 5 = 20*n) (count : rises w + 4 = 19*n) :
    ∃ m x, C ≤ m ∧ m < C+2^(20*n-4) ∧
      2^(m+17*n-1) ≤ x ∧ x < 2^(m+17*n) ∧
      matchesWord (walk m x) (withFall w) ∧
      oddCount (m+20*n) x = m+19*n := by
  let d := 2^(17*n-3)+5
  have hd : d%8 = 5 := by
    unfold d
    rw [show 17*n-3 = 3+(17*n-6) by omega, Nat.pow_add]
    omega
  obtain ⟨m,x,lo,hi,hx,matchw⟩ := prescribe hd w C
  rw [show w.length+1 = 20*n-4 by omega] at hi
  have p := Nat.two_pow_pos m
  have hd' : 4*d = 2^(17*n-1)+20 := by
    unfold d
    rw [show 17*n-1 = 2+(17*n-3) by omega, Nat.pow_add]
    omega
  have size := hx
  rw [hd', Nat.mul_add, ← Nat.pow_add, show m+(17*n-1) = m+17*n-1 by omega] at size
  have low : 2^(m+17*n-1) ≤ x := by omega
  have high : x < 2^(m+17*n) := by
    have h : 20 ≤ 2^(17*n-1) :=
      Nat.le_trans (by decide : 20 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))
    have mul := Nat.mul_le_mul_left (2^m) h
    rw [← Nat.pow_add, show m+(17*n-1) = m+17*n-1 by omega] at mul
    rw [show m+17*n = m+17*n-1+1 by omega, Nat.pow_succ]
    omega
  refine ⟨m,x,lo,hi,low,high,matchw,?_⟩
  have ones := word_count ((word_iff _ _).mp matchw)
  have len' : (withFall w).length = 20*n := by simp [withFall]; omega
  have count' : rises (withFall w) = 19*n := by
    rw [withFall, rises_append]
    change 4+rises w = _
    omega
  rw [len', count'] at ones
  rw [oddCount_add, initial_count hx, ones]

/-!
For an explicit choice, put the fall at offset 2 in **every** block.
After the first five inputs of the first block we need fifteen more
rises. Each additional block adds two rises, one fall and seventeen
rises. Thus successive falls are separated by nineteen rises.
-/

/-- Begin with fifteen rises, then add $k$ twenty-step blocks each with one fall. -/
def tailBlocks : Nat → List Bool
  | 0 => List.replicate 15 true
  | k+1 => tailBlocks k ++ withFall (List.replicate 15 true)

theorem tail_profile (k : Nat) :
    (tailBlocks k).length = 20*k+15 ∧ rises (tailBlocks k) = 19*k+15 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [tailBlocks, List.length_append, rises_append, ih.1, ih.2]
    change 20*k+15+20 = _ ∧ 19*k+15+19 = _
    omega

/-- Existence, size and the integer growth comparison together.
There is no parity-count hypothesis left to discharge. -/
theorem exists_gain {n : Nat} (hn : 0 < n) (C : Nat) :
    ∃ m x, C ≤ m ∧ m < C+2^(20*n-4) ∧
      2^(m+17*n-1) ≤ x ∧ x < 2^(m+17*n) ∧
      matchesWord (walk m x) (withFall (tailBlocks (n-1))) ∧
      oddCount (m+20*n) x = m+19*n ∧
      3^(m+17*n) * 9^n * x ≤ 2^(m+17*n) * 8^n * walk (m+20*n) x := by
  obtain ⟨length, count⟩ := tail_profile (n-1)
  obtain ⟨m,x,lo,hi,low,high,word,ones⟩ :=
    prescribed_count hn C (w := tailBlocks (n-1)) (by omega) (by omega)
  exact ⟨m,x,lo,hi,low,high,word,ones,gain ones⟩

/-!
**What we get.** Put $k=m+17n$ and $\kappa=\log_2 3$. The last
inequality divides through to give
$T^{k+3n}(x)\ge x(3/2)^k(9/8)^n$. The upper size bound gives
$(3/2)^k=(2^k)^{\kappa-1}>x^{\kappa-1}$. Thus

$$
 T^{k+3n}(x)>x^\kappa(9/8)^n.
$$

The real powers here explain the integer conclusion checked by Lean.
The lower size bound makes the starts unbounded as $n$ increases.
For a fixed $n$, choosing the threshold $C$ arbitrarily large also
gives arbitrarily large starts. This proof chooses the bit length
along with the start. Covering almost every prescribed bit length
is a separate counting question. The shared prefix construction
in Chapter 11 answers it with many choices per successful length.
-/

end Collatz.Coordinated
