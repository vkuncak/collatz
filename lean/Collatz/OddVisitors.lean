import Collatz.GapContest
import Collatz.ClockLimits

/-!
# Chapter overview

Follow $x$ for $n$ shortcut steps. Could a smaller
start visit the same endpoint? In [Chapter 25](Chapter25.html)
we let the visitor take at most $n$ steps. Now let
it take **any** number of steps, provided it uses
no more odd inputs than our path.

An odd input is a rise (counted by `oddCount`).
An even input gives a fall (`WordGrowth.falls`).
The test at one target is `Multiplier.OddMinimum`.
We ask for it at every prefix (`Multiplier.OddPrefixes`).
Group each rise with the falls up to the next odd
number. Each group is one step of the odd Collatz
map (`InverseTime.S`). Thus this new question controls competitors
on the odd map, even if they spend much longer
halving. We will see a role for the [fall budget
of Chapter 3](results.html#r-cut).

For example, 27 reaches 242 with seven odd inputs
in eight steps. The five-step path from 31 uses
only five odd inputs. Its **start** is too large to
disqualify 27. Could a path from below 27 get there
with at most seven odd inputs if given extra time?

The [odd-map comparison](related-work.html#lit-inverse)
in manuscripts 152 and 167 asks whether a word passing
the test on sufficiently large starts also passes on
all positive starts in its class. We will localize any
exceptions. We do not assume there are any.
-/

/-!
# Beyond the first binary period

Use `Multiplier.OddMinimum` to require that a visit from
$v\le x$ with at most $h$ odd inputs to the same target
must have $v=x$ and exactly the original duration.
Here $h$ counts odd inputs of the original path.
`Multiplier.OddPrefixes` imposes the test at every
prefix. This formulation allows even visitors and
intermediate targets.

Assume the word wins (`Multiplier.Loss` is false)
and $x\ge2^n$. For visitors with at most $n$ steps
we already know the answer by `Multiplier.winner_large`.
Give a visitor $s>n$ steps. Write $j=\lfloor x/2^n\rfloor$,
so $j\ge1$. Then
$$
      v\le x<(j+1)2^n\le j2^s.
$$
If it has $a\le h$ odd inputs, its endpoint is **below**
$j3^a$ by `Multiplier.block_ceiling`. Our own path ends
at or above $j3^h$ by nonnegativity of the affine correction.
Thus a longer visitor cannot catch up.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n s x v t i h : Nat}

def OddMinimum (x n : Nat) := ∀ v s, v≤x → oddCount s v≤oddCount n x →
  walk s v=walk n x → v=x ∧ s=n

def OddPrefixes (x n : Nat) := ∀ i≤n, OddMinimum x i

theorem large_late (b : 2^n≤x) (l : n<s) (z : v≤x)
    (a : oddCount s v≤oddCount n x) : walk s v<walk n x := by
  let j := x/2^n
  have hj : 0<j := Nat.div_pos b (Nat.two_pow_pos _)
  have w : v<2^s*j := by
    calc
      _ ≤ x := z
      _ < 2^n*(j+1) := Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
      _ ≤ 2^n*(2*j) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(n+1)*j := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)
  apply Nat.lt_of_lt_of_le (block_ceiling w)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  calc
    _ = 3^oddCount s v*(2^n*j) := by ac_rfl
    _ ≤ 3^oddCount n x*x := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a)
        (Nat.mul_div_le ..)
    _ ≤ _ := TwoSided.backward n x

theorem odd_min_large (b : 2^n≤x) (p : ¬Loss x n) : OddMinimum x n := by
  intro v s q a e
  rcases Nat.lt_or_ge n s with l|l
  · exact (Nat.ne_of_lt (large_late b l q a) e).elim
  have z := (winner_large b p).2 s l v (by omega) e
  exact ⟨by omega,z.1⟩

theorem odd_prefix_large (b : 2^n≤x) (p : ¬Loss x n) : OddPrefixes x n :=
  fun i l => odd_min_large (Nat.le_trans (Nat.pow_le_pow_right (by decide) l) b)
    (no_loss_prefix p l)

theorem odd_prefix_lift (p : ¬Loss x n) {j : Nat} (b : 0<j) : OddPrefixes (x+2^n*j) n :=
  odd_prefix_large (Nat.le_trans (Nat.le_mul_of_pos_right _ b) (Nat.le_add_left ..))
    (mt (loss_shift ..).mp p)

/-!
# At most one start remains to check

If the word loses, take a rival witnessing the loss at
the original start. When we shift the start by $2^n$,
this rival moves by at most $2^n$. If it moves by
exactly $2^n$ it already started lower. Otherwise it
starts lower after sufficiently many shifts.

Consequently the following tests agree.

* The word wins.
* Arbitrarily large copies pass all the odd-count tests.
* Every copy $x+j2^n$ with $j\ge1$ passes them.

To require the tests at **every** nonnegative copy,
we need only check $x$ as well. For valuation words of the
odd Collatz map, preserving the parity of the endpoint
can double the period. The conclusion for all positive
shifts still holds (`Multiplier.odd_lift_step`).
-/

theorem Loss.eventual_visitors (p : Loss x n) :
    ∃ B, ∀ r≥B, ∃ v s, v<x+2^n*r ∧ s≤n ∧ oddCount s v≤oddCount n (x+2^n*r) ∧
      walk s v=walk n (x+2^n*r) := by
  obtain ⟨v,s,l,q,e,w⟩ := p
  let L := 2^s*3^(oddCount n x-oddCount s v)
  have d : 3^oddCount n x*2^s=3^oddCount s v*L := by
    unfold L
    rw [Nat.mul_comm (2^s),← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le q]
  refine ⟨v+1,fun r b => ⟨v+L*r,s,?_,l,?_,?_⟩⟩
  · unfold Wins Prefer at w
    rw [d] at w
    rcases w with a|⟨a,m⟩
    · have := Nat.mul_le_mul_right r (Nat.lt_of_mul_lt_mul_left a : L<2^n)
      rw [Nat.succ_mul] at this
      omega
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) a
    rw [this]
    omega
  · unfold L
    rw [Nat.mul_assoc,(walk_lift ..).2,(walk_lift ..).2]
    exact q
  unfold L
  rw [Nat.mul_assoc,(walk_lift ..).1,(walk_lift n x r).1,e,← Nat.mul_assoc,← Nat.pow_add,
    Nat.add_sub_of_le q]

theorem odd_eventual_iff (x n : Nat) :
    (∀ B, ∃ r≥B, OddPrefixes (x+2^n*r) n) ↔ ¬Loss x n := by
  constructor
  · intro f p
    obtain ⟨B,h⟩ := p.eventual_visitors
    obtain ⟨r,b,w⟩ := f B
    obtain ⟨v,s,q,_,a,e⟩ := h r b
    exact Nat.ne_of_lt q (w n (Nat.le_refl _) v s (Nat.le_of_lt q) a e).1
  exact fun p B => ⟨B+1,Nat.le_succ _,odd_prefix_lift p (Nat.succ_pos _)⟩

theorem odd_all_lifts (x n : Nat) :
    (∀ r, OddPrefixes (x+2^n*r) n) ↔ ¬Loss x n ∧ OddPrefixes x n := by
  constructor
  · intro h
    exact ⟨(odd_eventual_iff ..).mp (fun B => ⟨B,Nat.le_refl _,h B⟩),by simpa using h 0⟩
  rintro ⟨p,b⟩ (_|r)
  · simpa
  exact odd_prefix_lift p (Nat.succ_pos _)

theorem odd_lift_step {j : Nat} (p : ¬Loss x n) (l : 0<j) :
    OddPrefixes (x+2^(n+1)*j) n := by
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact odd_prefix_lift p (by omega)

/-!
# Why the remaining test is finite

At positive time a winning prefix from a positive
start has multiplier strictly larger than one. Its
endpoint is therefore above the original start.
To reach that value from $v\le x$ with $a$ odd
inputs and $s-a$ even ones, each odd input can
at most double the value and each even one halves
it. This forces $s<2a$. We now have a finite loop
over times for the remaining copy.

The decision procedure `Multiplier.shortOddTest`
has a correctness theorem for positive starts and
winning words. For 27 the earlier word test succeeds
[through time 58](results.html#r-copies-27). So the
following check answers the opening question through
time eight, including all intermediate targets.
-/

theorem odd_finite (p : ¬Loss x n) (pos : 0<x) (duration : 0<n) (b : v≤x)
    (e : walk s v=walk n x) :
    s<2*oddCount s v := by
  have t : 2^n < 3^oddCount n x := by
    apply Nat.lt_of_le_of_ne (test_bound p)
    intro h
    have f : 3^oddCount n x%2=1 := by rw [Nat.pow_mod];simp
    have g : 2^n%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 duration)
    omega
  have j : x<walk n x := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t pos) (TwoSided.backward n x))
  have q : 0<v := by
    apply Nat.pos_of_ne_zero
    intro z
    have f : walk s 0=0 := by
      clear e
      induction s with
      | zero => rfl
      | succ s ih => exact ih
    rw [z,f] at e
    omega
  have d := FallClock.at_most_double q s
  rw [e,show 4=2^2 by rfl,← Nat.pow_mul] at d
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (show v<walk n x by omega) (Nat.two_pow_pos s)) d))

theorem odd_empty (x : Nat) (p : 0<x) : OddMinimum x 0 := by
  have q : ¬Loss x 0 := by
    rintro ⟨v,s,l,_,f,r⟩
    rw [show s=0 by omega] at f r
    change v=x at f
    rw [f,Wins,Prefer] at r
    omega
  exact odd_min_large p q

def shortOddTest (x n : Nat) := ∀ i : Fin (n+1), 0<i.val → ∀ v : Fin (x+1),
  ∀ s : Fin (2*oddCount i.val x), oddCount s.val v.val≤oddCount i.val x →
    walk s.val v.val=walk i.val x → v.val=x ∧ s.val=i.val

instance (x n : Nat) : Decidable (shortOddTest x n) := by
  unfold shortOddTest
  infer_instance

theorem short_odd_exact (p : ¬Loss x n) (pos : 0<x) :
    shortOddTest x n ↔ OddPrefixes x n := by
  constructor
  · intro h i l
    by_cases z : i=0
    · rw [z];exact odd_empty x pos
    intro v s b a e
    have u := odd_finite (no_loss_prefix p l) pos (by omega) b e
    exact h ⟨i,Nat.lt_succ_of_le l⟩ (by dsimp;omega) ⟨v,Nat.lt_succ_of_le b⟩
      ⟨s,by dsimp;omega⟩ a e
  exact fun h i _ v s => h i.val (Nat.le_of_lt_succ i.isLt) v.val s.val (Nat.le_of_lt_succ v.isLt)

theorem short_example :
    shortOddTest 27 8 ∧ walk 8 27=242 ∧ walk 5 31=242 ∧
    oddCount 8 27=7 ∧ oddCount 5 31=5 := by decide +kernel

theorem odd_27 : OddPrefixes 27 8 :=
  (short_odd_exact (no_loss_prefix last_win27.1 (by decide : 8≤58)) (by decide)).mp
    short_example.1

/-!
## Exercise 26.1

**Statement.** At the last target for 27 in this example,
how long a visitor clock does `Multiplier.shortOddTest` check?
Would allowing fifteen steps change the result?

<details class="proof" markdown="1">
<summary>Solution</summary>

There are seven odd steps, so the times checked range
from zero through thirteen. Fourteen or more steps with
at most seven rises cannot give a net increase from
a positive visitor. They cannot give 242 from below 27.

</details>
-/

end Collatz.Multiplier
