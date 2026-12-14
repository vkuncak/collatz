import Collatz.CarryRank

/-!
# Once a run is long, an extra rise changes no multiplicity

The digit $a$ occurs once for each rise between fall number
$a$ and the next fall. It can occur at the beginning or end
too. Remember that we read these digits backwards.

**Theorem.** With $d$ falls, if a digit already occurs
at least $(d+1)(d+2)$ times in succession, inserting one
more copy in that block leaves the number of witnesses
unchanged. The height and the time can both change.

## When no rival can finish

First suppose $q<2^a-2^s$. Then the [rank](results.html#r-carry-rank)
must decrease at every successful step and this strict
inequality survives. Even at rank zero it would have to be
strictly below a loop, which is impossible. So with enough
copies of $a$ the number of completions is zero.
-/

namespace Collatz.Fibers

theorem sum_zero {u : List Nat} {f : Nat → Nat} (p : ∀ b ∈ u, f b=0) :
    (u.map f).sum=0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.map_cons,List.sum_cons,p b (by simp),Nat.zero_add]
    exact ih (fun z h => p z (by simp [h]))

def copies (s : Nat) (q : Int) (a n : Nat) (w : List Nat) :=
  routes s q (List.replicate n a ++ w)

theorem copies_succ (s : Nat) (q : Int) (a n : Nat) (w : List Nat) :
    copies s q a (n+1) w =
      ((candidates s).map fun b => if 3 ∣ num a b q then
        copies b (num a b q/3) a n w else 0).sum := by
  simp only [copies,List.replicate_succ,List.cons_append,routes]

theorem off_loop_pos {d a s : Nat} {q : Int} (ha : a≤d) (hs : s≤d)
    (hq : q.natAbs≤2^d) (ne : q≠offset a s) : 0<rank d a s q := by
  have := twos_room ha hs hq ne
  rw [rank,ite_eq_right ne]
  omega

theorem dies {d a s n : Nat} {q : Int} (ha : a≤d) (hs : s≤d)
    (hq : q.natAbs≤2^d) (low : q<offset a s) (big : rank d a s q ≤ n)
    (w : List Nat) : copies s q a n w=0 := by
  induction n generalizing s q with
  | zero =>
    have := off_loop_pos ha hs hq (by omega)
    omega
  | succ n ih =>
    rw [copies_succ]
    apply sum_zero
    intro b e
    split
    · rename_i ok
      have le := fits.mp e
      have change : b≠s ∨ q≠offset a s := by omega
      have bs := Nat.le_trans le hs
      have lt := rank_drops ha hs hq le ok change
      exact ih bs (next_size ha bs hq) (leaving le (by omega) change) (by omega)
    · rfl

theorem same_at_loop {a s d n : Nat} (ha : a≤d) (hs : s≤d)
    (big : rank d a s (offset a s) ≤ n) (w : List Nat) :
    copies s (offset a s) a (n+1) w = copies s (offset a s) a n w := by
  rw [copies_succ,candidates,List.range_succ,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    ite_eq_left (on_loop a s).1,(on_loop a s).2]
  apply Nat.add_eq_right.mpr
  apply sum_zero
  intro b e
  split
  · rename_i ok
    have le := List.mem_range.mp e
    have change : b≠s ∨ offset a s≠offset a s := by omega
    have q := carry_size ha hs
    have bs : b≤d := by omega
    have lt := rank_drops ha hs q (by omega : b≤s) ok change
    exact dies ha bs (next_size ha bs q) (leaving (by omega) (Int.le_refl _) change)
      (by omega) w
  · rfl

/-!
## The actual count stays constant

At a loop the transition that preserves both the ceiling
and the carry adds exactly the old count. All other terms
have died out. Away from a loop each term in the sum has
smaller rank, so the result follows by induction. This keeps
track of **how many** completions exist even when there are
multiple rivals.
-/

theorem stable {d a s n : Nat} {q : Int} (ha : a≤d) (hs : s≤d)
    (hq : q.natAbs≤2^d) (big : rank d a s q ≤ n) (w : List Nat) :
    copies s q a (n+1) w = copies s q a n w := by
  induction n generalizing s q with
  | zero =>
    by_cases loop : q=offset a s
    · subst q; exact same_at_loop ha hs big w
    have := off_loop_pos ha hs hq loop
    omega
  | succ n ih =>
    by_cases loop : q=offset a s
    · subst q; exact same_at_loop ha hs big w
    rw [copies_succ,copies_succ s q a n w]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b e
    split
    · rename_i ok
      have le := fits.mp e
      have bs := Nat.le_trans le hs
      have lt := rank_drops ha hs hq le ok (Or.inr loop)
      exact ih bs (next_size ha bs hq) (by omega)
    · rfl

theorem stable_inside {d a s n : Nat} {q : Int} (ha : a≤d) (hs : s≤d)
    (hq : q.natAbs≤2^d) (big : cap d ≤ n)
    {u : List Nat} (p : ∀ j ∈ u, j≤d) (w : List Nat) :
    routes s q (u ++ (List.replicate (n+1) a ++ w)) =
      routes s q (u ++ (List.replicate n a ++ w)) := by
  induction u generalizing s q with
  | nil =>
    have := below_cap hs a q
    exact stable ha hs hq (by omega) w
  | cons j u ih =>
    have jd := p j (by simp)
    rw [List.cons_append,List.cons_append,routes,routes]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b e
    split
    · have bs := Nat.le_trans (fits.mp e) hs
      exact ih bs (next_size jd bs hq) (fun z h => p z (by simp [h]))
    · rfl

theorem long_digit {d a n : Nat} (ha : a≤d) (big : cap d ≤ n)
    {u : List Nat} (p : ∀ j ∈ u, j≤d) (w : List Nat) :
    multiplicity d (u ++ (List.replicate (n+1) a ++ w)) =
      multiplicity d (u ++ (List.replicate n a ++ w)) :=
  stable_inside ha (Nat.le_refl _) (by simp) big p w

/-!
## From blocks of digits to polynomials

Fix $d$ and let $h$ increase. Let $U_d(h)$ count distinct
heights after $h+d$ steps from the $(h+d+1)$-bit starts
with exactly $d$ falls. Let $U_{d,k}(h)$ count just those
heights with exactly $k$ witnesses in this layer.

**Theorem.** Set $H=(d+1)^2(d+2)$. For $h\ge H$ both
counts are **exact polynomials** in $h$ of degree at most
$d$. In particular $d+1$ consecutive counts starting at
$H$ suffice for all later times. The theorem also applies
to any fixed rational weight depending on the multiplicity.
See [the Lean proof with Mathlib](results.html#r-fiber-poly).

Here is a way to see why the answer must be a polynomial.
Each list is determined by the lengths of the blocks of
$d,d-1,\ldots,0$. Zero lengths are allowed. Cap each length
at $L=(d+1)(d+2)$ (`Fibers.cap`). The multiplicity depends
only on this finite record (`Fibers.long_digit`).

Suppose the record has total length $s$ and contains $j$
capped blocks, meaning $j$ entries equal to $L$. For $h\ge H$
at least one block must reach the cap. The remaining $h-s$
copies can be distributed freely among those $j$ blocks.
This gives
$$
 \binom{h-s+j-1}{j-1}
$$
lists with the given record. This is a polynomial of degree
$j-1\le d$ in $h$. If the multiplicity is $k$, each list
contributes $1/k$ of a height. Summing these contributions
counts every height once, even if its witnesses have
different records.

The formal proof uses [forward differences](results.html#r-fiber-diff).
For one digit the count becomes constant. Adding a new possible
digit at the front introduces a sum over the possible lengths
of its block. Taking one difference undoes this sum once the
long block has stabilized. After $d+1$ differences nothing remains.

## Exercise 16.3

**Statement.** Why can we not count one height for each capped
record? Use the case of two falls and two rises.

<details class="proof" markdown="1">
<summary>Solution</summary>

Here $L=12$ is larger than the total number of rises. All
six digit lists have different records. The
[carry example](results.html#r-fiber-carry) gives two pairs
and two singletons. Their contributions are four halves and
two ones, giving four distinct heights.

</details>

## An exact formula with two falls

With two falls a first difference between two digit lists must
be $2$ against $0$, since $2^a\equiv2^b\pmod 3$ at this
step. The common initial digits must all be $2$. Orient the
difference with $2$ first. The new carry is one and the
second list can only continue with zeros. The first list is
forced to continue with ones, since only $2^1-1+2$ is
divisible by three among the three choices. The carry stays one.

So for each of the $h$ possible positions of the first
difference we get exactly one pair. No list belongs to two
pairs. A list ending in zero determines its partner by the
position of its first zero. In the other list the differing
digit is its last two. Thus exactly $h$ heights occur twice.
All others occur once, proving the formula at the start of
the chapter for every $h$, even before the general threshold.
See the [formal count](results.html#r-two-falls) and the
[next lesson](results.html#r-meet-rec) on how a common final
step changes the counts.

**Open question** How does the largest number of witnesses
for any one height grow as we increase the fall budget?
The polynomial theorem holds separately for each fixed budget.
-/

end Collatz.Fibers
