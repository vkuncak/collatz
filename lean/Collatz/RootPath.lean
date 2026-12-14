import Collatz.Coordinated
import Collatz.WordRoot

/-!
# Where one word can land

Fix a word $w$ with $i$ steps and $h$ rises. Starting it one
full binary period later adds $3^h$ to its endpoint. To count
destinations we must also find the first point in that progression.

Take $w=110$ as in the lesson on destinations. Its first start is
$3$, the first destination $4$. The next pair is $11,13$.
Every number $4+9j$ occurs. The goal of this lesson is the same
exact result for every word and every cutoff.
-/

namespace Collatz.ResidueProduct

open Collatz.FirstRows Collatz.Coordinated

/-- The affine equation from $x$ to $y$ along $w$. -/
def Line (w : Word) (x y : Nat) : Prop :=
  2^w.length*y = 3^ones w*x + C w

theorem Line.root {x y : Nat} {w : Word} (e : Line w x y) : Root w y := by
  unfold Line at e
  unfold Root
  rw [e,Nat.add_comm, Nat.add_mul_mod_self_left]

theorem line_false (w : Word) (x y : Nat) :
    Line (w++[false]) x y ↔ Line w x (2*y) := by
  simp [Line,C_append,ones,C,Nat.pow_succ,Nat.mul_assoc]

theorem line_true (w : Word) (x y : Nat) :
    Line (w++[true]) x y ↔ y%3=2 ∧ Line w x (prior y) := by
  constructor
  · intro e
    have h := e.root.odd.1
    refine ⟨h,?_⟩
    unfold Line at *
    simp only [List.length_append,List.length_cons,List.length_nil,ones_append,C_append,
      Nat.zero_add,show ones [true]=1 by decide,show C [true]=1 by decide,
      Nat.pow_succ,Nat.mul_one] at e
    have v : 2*y = 3*prior y+1 := by unfold prior; omega
    rw [Nat.mul_assoc _ 2 y,v,Nat.mul_succ, Nat.mul_left_comm _ 3 (prior y),
      Nat.mul_right_comm (3^ones w) 3 x] at e
    omega
  rintro ⟨h,e⟩
  unfold Line at *
  simp only [List.length_append,List.length_cons,List.length_nil,ones_append,C_append,
    Nat.zero_add,show ones [true]=1 by decide,show C [true]=1 by decide,
    Nat.pow_succ,Nat.mul_one]
  have v : 2*y = 3*prior y+1 := by unfold prior; omega
  rw [Nat.mul_assoc _ 2 y,v,Nat.mul_succ, Nat.mul_left_comm _ 3 (prior y),
      Nat.mul_right_comm (3^ones w) 3 x]
  omega

theorem Root.line {w : Word} {y : Nat} (r : Root w y) : ∃ x, Line w x y := by
  revert r
  rw [← List.reverse_reverse w]
  generalize w.reverse = v
  induction v generalizing y with
  | nil => intro; exact ⟨y,by simp [Line,ones,C]⟩
  | cons b t ih =>
    rw [List.reverse_cons]
    intro h
    cases b
    · obtain ⟨x,e⟩ := ih h.even
      exact ⟨x,(line_false ..).2 e⟩
    obtain ⟨x,e⟩ := ih h.odd.2
    exact ⟨x,(line_true ..).2 ⟨h.odd.1,e⟩⟩

theorem Line.orbit_eq {w : Word} {x y : Nat} (e : Line w x y) : orbit T w.length x=y := by
  revert e
  rw [← List.reverse_reverse w]
  generalize w.reverse = v
  induction v generalizing y with
  | nil => simp [Line,orbit,ones,C]; omega
  | cons b t ih =>
    rw [List.reverse_cons,List.length_append,orbit_add]
    intro h
    change T _ = _
    rw [preimages]
    cases b
    · exact Or.inl (ih ((line_false ..).1 h))
    obtain ⟨a,e⟩ := (line_true ..).1 h
    exact Or.inr ⟨a,ih e⟩

/-!
## Why the affine equation checks the parities

Chapter 3 used shifted heights (`Coordinated.numerator`).
The two conventions agree after adding $2^i$ to the
numerator. Therefore any solution of `ResidueProduct.Line`
passes the divisibility test (`Coordinated.word_iff`)
for these exact parity bits.
-/

theorem count_rises (w : Word) : rises w = ones w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [rises,ih,ones,Nat.add_comm]

theorem shifted_numerator (x : Nat) (w : Word) :
    numerator x w = 3^ones w*x + C w + 2^w.length := by
  have k : 3^ones w + correction w = C w + 2^w.length := by
    induction w with
    | nil => decide
    | cons b w ih =>
      cases b
      · rw [ones_fall,correction,count_rises,C,List.length_cons,Nat.pow_succ]
        simp; omega
      rw [ones_rise,correction,C,List.length_cons,Nat.pow_succ,Nat.pow_succ]
      simp; omega
  rw [numerator,count_rises,Nat.mul_succ]
  omega

theorem Line.matches {w : Word} {x y : Nat} (e : Line w x y) :
    matchesWord x w := by
  rw [word_iff,shifted_numerator]
  exact ⟨y+1, by rw [Nat.mul_succ,show 2^w.length*y=_ from e]⟩

theorem Line.periods {w : Word} {x y : Nat} (e : Line w x y) (j : Nat) :
    Line w (x+2^w.length*j) (y+3^ones w*j) := by
  unfold Line at *
  rw [Nat.mul_add,Nat.mul_add (3^ones w),e,
    Nat.mul_left_comm (2^w.length) (3^ones w) j]
  omega

theorem first_and_all (w : Word) :
    ∃ x < 2^w.length, ∀ j, orbit T w.length (x+2^w.length*j) = residue w+3^ones w*j := by
  obtain ⟨x,e⟩ := (root_residue w).line
  refine ⟨x,?_,fun j => (e.periods j).orbit_eq⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3^ones w)
  have b := Nat.mul_lt_mul_of_pos_left (residue_lt w)
    (Nat.pow_pos (n:=w.length) (by decide : 0<2))
  unfold Line at e
  rw [Nat.mul_comm (3^ones w) (2^w.length)]
  omega

theorem correction_lt (w : Word) : C w < 2^w.length * 3^ones w := by
  obtain ⟨x,e⟩ := (root_residue w).line
  have b := Nat.mul_lt_mul_of_pos_left (residue_lt w) (Nat.pow_pos (n:=w.length) (by decide : 0<2))
  unfold Line at e
  omega

theorem path_word (x t : Nat) :
    ∃ w : Word, w.length=t ∧ Line w x (orbit T t x) := by
  induction t with
  | zero => exact ⟨[],rfl,by simp [Line,ones,C,orbit]⟩
  | succ t ih =>
    obtain ⟨w,l,h⟩ := ih
    rw [orbit_succ]
    rcases (preimages _ _).mp (rfl : T (orbit T t x)=T (orbit T t x)) with e|⟨m,e⟩
    · exact ⟨w++[false],by simp [l],(line_false ..).2 (e ▸ h)⟩
    exact ⟨w++[true],by simp [l],(line_true ..).2 ⟨m,e ▸ h⟩⟩

/-!
## Exact cutoff for a whole row of the inverse search

Inside the one permitted ternary residue (`ResidueProduct.Root`)
we retain $y$ precisely while
$2^i y < N3^h+C(w)$. This is a half-open interval.
The difference between its right endpoint and the simpler
$N3^h/2^i$ is less than the spacing $3^h$. Ignoring that
correction therefore changes at most one destination per word.

The word is allowed to have length zero. Its residue
condition holds everywhere and its cutoff is exactly $N$.
-/

theorem seen_word (N t y : Nat) :
    y ∈ seen T N t ↔ ∃ w : Word, w.length ≤ t ∧ Root w y ∧
      2^w.length*y < 3^ones w*N+C w := by
  rw [all_seen]
  constructor
  · rintro ⟨x,i,hx,le,rfl⟩
    obtain ⟨w,l,e⟩ := path_word x i
    refine ⟨w,l ▸ le,e.root,?_⟩
    rw [show 2^w.length*orbit T i x=_ from e]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (by decide))) _
  rintro ⟨w,ht,r,h⟩
  obtain ⟨x,e⟩ := r.line
  refine ⟨x,w.length,?_,ht,e.orbit_eq⟩
  unfold Line at e
  rw [e] at h
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h)

/-!
## The best multiplier is attained

The inverse profile (`FirstRows.profile`) compares two possible
last moves and the option to stop. We can read the winning word
out of those choices. A tie needs only one witness.

Here is the form we will use in counting. Every destination
has a word with multiplier exactly $U_t(y)$, and no word
of at most $t$ steps ending there has a larger multiplier.
The upper bound follows from `ResidueProduct.Root.profile_le`
and monotonicity of the unscaled multiplier with time.
-/

theorem profile_witness (t y : Nat) : ∃ w : Word, w.length≤t ∧ Root w y ∧
    2^t * 3^ones w = 2^w.length * profile t y := by
  induction t generalizing y with
  | zero => exact ⟨[],by decide,by simp [Root,ones,C,Nat.mod_one],by simp [ones,profile]⟩
  | succ t ih =>
    rw [profile]
    by_cases a : (profile t (2*y)) ≤ 2^(t+1) ∧
        (if y%3=2 then 3*profile t (prior y) else 0) ≤ 2^(t+1)
    · exact ⟨[],Nat.zero_le _,by simp [Root,ones,C,Nat.mod_one],by simp [ones]; omega⟩
    by_cases b : (if y%3=2 then 3*profile t (prior y) else 0) ≤ profile t (2*y)
    · obtain ⟨w,l,r,e⟩ := ih (2*y)
      obtain ⟨x,c⟩ := r.line
      refine ⟨w++[false],by simp [l],((line_false w x y).mpr c).root,?_⟩
      rw [Nat.max_eq_left b,Nat.max_eq_right (by omega)]
      simp only [ones_append,List.length_append,show ones [false]=0 by decide,Nat.add_zero,
        show [false].length=1 by decide,Nat.pow_succ',Nat.mul_assoc,e]
    have m : y%3=2 := by
      by_cases h : y%3=2
      · exact h
      simp [h] at b
    rw [ite_eq_left m] at a b ⊢
    obtain ⟨w,l,r,e⟩ := ih (prior y)
    obtain ⟨x,c⟩ := r.line
    refine ⟨w++[true],by simp [l],((line_true w x y).mpr ⟨m,c⟩).root,?_⟩
    rw [Nat.max_eq_right (by omega : profile t (2*y) ≤ 3*profile t (prior y)),
      Nat.max_eq_right (by omega)]
    simp only [ones_append,List.length_append,show ones [true]=1 by decide,
      show [true].length=1 by decide,Nat.pow_succ']
    calc
      _ = 2*3*(2^t*3^ones w) := by ac_rfl
      _ = _ := by rw [e]; ac_rfl

/-!
## When the starting cutoff and the deadline grow together

Start at $0,\ldots,15$ and follow four shortcut steps.
Which numbers in this table reach 27 or more? Only
$35,53,80$, all on the row starting at 15. Each one
counts once. Our first table therefore gives 3.
-/

theorem sixteen :
    (seen T 16 4).filter (fun y => 27≤y) = [35,53,80] ∧
    (seen T 16 4).sum = 374 := by
  decide +kernel

/-!
Now give the table $16^n$ starts and $4n$ steps. Call the
number of distinct values at least $27^n$ **the central
count** (`CollatzAnalysis.Table.central`). Why these numbers?
The line $x=\gamma t$ in the previous lesson corresponds to
a threshold of
$$
 2^t e^{\gamma t}=3^{3t/4}.
$$
Taking $t=4n$ makes everything integral.

**Theorem.** Multiply
the central count by $(27/256)^n$. The result tends to
$K/2$, where $K$ is exactly the [positive coefficient](results.html#r-two-tails)
from the inverse profile. See [the Lean theorem](results.html#r-table-center).

## Why so few starts suffice

There are $3^t$ possible residues in the inverse calculation,
many more than the $2^t$ starts we have allowed. Rounding a
count for each residue could lose everything.

Instead sort the words by their numbers of rises. A word
with $h$ rises can only affect one class modulo $3^h$.
Every previous class either contains that class or is
disjoint from it. So the old cutoff is constant there.
The word contributes at most **one new interval** of the
progression. This handles overlaps, including ties.

At length $i$ let $\lambda=3^h/2^i$. Weight each word
by $\lambda/2^i$. The weights sum to one. The weight for
a fixed number of rises is a binomial probability, at
most $2/\sqrt{i+1}$. At successive rise counts the
multipliers triple. So among words that reach our scale,
the cost of converting the weights back to counts is
bounded by a geometric series.

The [resulting estimate](results.html#r-table-error) is
uniform in the threshold. It needs no normal approximation.
For $N=2^t$, the error in the scaled count tends to zero.
The earlier limits on either side of the transition therefore
apply to this actual table, too. Inside the transition the
[binomial input](results.html#r-depth-transfer) gives the
value of the limit. At the center the preceding pairing
argument proves everything we need in Lean.

**Open question** Can one go far enough beyond the binary
precision of the starts to handle $t$ a fixed factor larger
than $\log_2 N$ at the center?
-/

end Collatz.ResidueProduct
