import Collatz.FirstWinner

/-!
# Near ties decide how many periods we need

Suppose the best earlier path saves $d$ steps and
uses $k$ fewer rises. Measure multipliers in units
of the winner's multiplier. The earlier path then
has ratio $2^d/3^k<1$. A sufficient number of binary
periods is any $M$ with
$$
    3^k\le M(3^k-2^d).
$$
The criterion only compares powers of two and three.
It need not be sharp for a given word because it
ignores the endpoint already achieved in the first
period.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n x M : Nat}

def CoversGaps (n M : Nat) :=
  0<M ∧ ∀ d k : Nat, 0<d → d≤n → 0<k → k≤n →
    2^d<3^k → 3^k≤M*(3^k-2^d)

def CopiesAll (n M : Nat) :=
  ∀ x, x<2^n → (First T (M*2^n) n (finalCopy M n x) ↔ ¬Loss x n)

theorem gap_data (a : ¬Loss x n) (pos : 0<n) :
    ∃ r d k : Nat, 0<d ∧ d≤n ∧ 0<k ∧ k≤n ∧
      3^oddCount n x=3^r*3^k ∧ previous n (walk n x)=3^r*2^d ∧ 2^d<3^k := by
  obtain ⟨v,s,l,e,q⟩ := before_witness (y:=walk n x) pos
  have b := later_rises l a e
  have p : previous n (walk n x)=3^oddCount s v*2^(n-s) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s)
    rw [← q,Nat.mul_left_comm (2^s),← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt l),Nat.mul_comm]
  have h : 3^oddCount n x = 3^oddCount s v*3^(oddCount n x-oddCount s v) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt b)]
  have c : oddCount n x≤n := by
    obtain ⟨w,rfl,f⟩ := path_word x n
    rw [path_count f]
    exact List.count_le_length
  refine ⟨oddCount s v,n-s,oddCount n x-oddCount s v,by omega,by omega,by omega,by omega,h,p,?_⟩
  have t := previous_lt a
  rw [h,p] at t
  exact Nat.lt_of_mul_lt_mul_left t

theorem covers_all (c : CoversGaps n M) : CopiesAll n M := by
  intro x hx
  rw [last_copy_iff hx c.1]
  refine ⟨And.left,fun a => ⟨a,?_⟩⟩
  by_cases pos : 0<n
  · obtain ⟨r,d,k,u,v,l,p,g,h,e⟩ := gap_data a pos
    rw [g,h,← Nat.mul_sub,Nat.mul_left_comm M]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (c.2 d k u v l p e)) (Nat.le_add_right ..)
  have := c.1
  have j : n=0 := by omega
  subst n
  simp [oddCount,previous]
  omega

theorem plus_one_covers (n : Nat) : CoversGaps n (2^n+1) := by
  refine ⟨Nat.succ_pos _,?_⟩
  intro d k _ l _ _ h
  have b : 1≤3^k-2^d := by omega
  have j := Nat.mul_le_mul_left (2^n) b
  rw [Nat.mul_one] at j
  have a := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [Nat.succ_mul]
  omega

/-!
## An elementary bound and a sharp example

Using $3^k-2^d\ge 1$ already gives $M=2^n+1$
since $2^d\le 2^n$. This reduces the table to
$4^n+2^n$ starts. The actual gaps between powers
can save much more. At depth 19, check all $19^2$
pairs of exponents. The number $M=75$ works for every
pair (`Multiplier.covers_nineteen`).

Is this sufficient bound ever necessary? Look at the
path from $239$ to $244$. It has $12$ rises. The old
profile in our units is $2^{19}$, already obtained
by the trivial path that starts at $244$ and takes no
steps. Their difference is
$3^{12}-2^{19}=531441-524288=7153$.
-/

theorem covers_nineteen : CoversGaps 19 75 := by
  have q : ∀ i j : Fin 19, 2^(i.val+1)<3^(j.val+1) →
      3^(j.val+1)≤75*(3^(j.val+1)-2^(i.val+1)) := by decide +kernel
  refine ⟨by decide,?_⟩
  intro d k a b c e
  have f := q ⟨d-1,by omega⟩ ⟨k-1,by omega⟩
  dsimp only at f
  rw [Nat.sub_add_cancel a,Nat.sub_add_cancel c] at f
  exact f

theorem near_nineteen :
    walk 19 239=244 ∧ oddCount 19 239=12 ∧ previous 19 244=2^19 := by
  decide +kernel

theorem wins_nineteen : ¬Loss 239 19 := by
  have test : ∀ v : Fin 239, walk 19 v.val ≠ 244 := by decide +kernel
  obtain ⟨u,h,q⟩ := near_nineteen
  rintro ⟨v,s,l,b,e,w⟩
  rw [u] at e
  by_cases j : s=19
  · subst s
    exact test ⟨v,same_time b w⟩ e
  have t := before_bound (show s<19 by omega) e
  rw [q] at t
  unfold Wins Prefer at w
  rw [h] at w
  rw [Nat.mul_comm (2^19),Nat.mul_comm (2^s)] at t
  have g := Nat.mul_le_mul_right (2^s) (by decide : 2^19+1≤3^12)
  rw [Nat.add_mul,Nat.one_mul] at g
  have := Nat.two_pow_pos s
  omega

theorem sharp_nineteen (M : Nat) : CopiesAll 19 M ↔ 75≤M := by
  constructor
  · intro b
    have f := (b 239 (by decide)).mpr wins_nineteen
    have p : 0<M := by have := f.1;omega
    have e := ((last_copy_iff (by decide : 239<2^19) p).mp f).2
    rw [near_nineteen.1,near_nineteen.2.1,near_nineteen.2.2] at e
    omega
  intro b
  apply covers_all
  exact ⟨by omega,fun d k p h q l t =>
    Nat.le_trans (covers_nineteen.2 d k p h q l t) (Nat.mul_le_mul_right _ b)⟩

/-!
## Exercise 21.1

**Statement.** Why does the word of $239$ still miss
a first appearance in a table of $74$ periods?

<details class="proof" markdown="1">
<summary>Solution</summary>

Its last copy needs $531441\le M\cdot7153+244$
(`Multiplier.last_copy_iff`). The right side is
$529566$ at $M=74$. Equivalently, the endpoint of
even the last copy is below the number of rows and
already occurs in column zero. Every earlier copy
has a smaller endpoint still. The proof above checks
that $239$ is indeed a winner, including the tie rule.

</details>

## How many extra bits?

The elementary argument loses track of the relative
size of the two powers. A lower bound for
$k\log 3-d\log 2$ controls exactly this issue. With
the [explicit logarithm hypothesis](results.html#r-polynomial-copies)
(`CollatzAnalysis.RhinTwo`), $M=2+n^{14}$ suffices
for every depth. Thus only $O(\log n)$ extra input
bits beyond the $n$ bits of the parity word are
needed to make all the winners first in a single
table. The Lean proof takes that numerical estimate
as an external hypothesis. The elementary bound and
the exact depth-19 calculation use no such hypothesis.
-/

end Collatz.Multiplier
