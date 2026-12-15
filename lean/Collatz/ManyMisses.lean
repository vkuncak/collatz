import Collatz.RunOffsets

/-!
# A single ordinary row at many times

Fix a length $n$ and take a winning word with multiplier
cap $K$. Try its representative $x$ with
$2^n\le x<2^{n+1}$. The **same** starting number realizes
all prefixes through $n$. What happens in the table with
rows $0,\ldots,x$?

Every prefix wins and $x\ge 2^i$ at each time $i\le n$.
Thus the height $T^i(x)$ occurs only at that one cell
in the table through $i$ (`Multiplier.OwnRow`). Its
least start is $x$. Nevertheless the estimate is at
least $x+\lfloor i/(4K)\rfloor$. At every time
$4K\le i\le n$ the inverse test misses a distinct
new height at the table's very last row.

The heights stay between $x+\lfloor i/(4K)\rfloor$
and $K(x+i)$. A large mistake in determining where
a path started need not require a large multiplicative
excursion. These heights are first appearances, with
no assertion that they are records.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {w u v : Word} {x y n K i : Nat}

theorem CreditCap.prefix (g : CreditCap K (u++v)) : CreditCap K u := by
  rintro p q rfl
  exact g p (q++v) (List.append_assoc ..)

theorem capped_height (a : Line w x y) (p : Live w) (g : CreditCap K w) :
    y≤K*(x+w.length) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos w.length)
  have e := g w [] (List.append_nil _).symm
  rw [show 2^w.length*y=_ from a]
  calc
    _ ≤ 3^ones w*x+w.length*3^ones w := Nat.add_le_add_left p.ballot.correction _
    _ = 3^ones w*(x+w.length) := by rw [Nat.mul_add,Nat.mul_comm w.length]
    _ ≤ K*2^w.length*(x+w.length) := Nat.mul_le_mul_right _ e
    _ = _ := by ac_rfl

def MissRow (K x i : Nat) :=
  let y := walk i x
  OwnRow x i ∧ leastInput i y=x ∧ AtProfile i y x i ∧
    x+i/(4*K)≤y ∧ y≤K*(x+i) ∧
    ∀ N, x<N → N≤x+i/(4*K) → Miss i y N

theorem one_miss_row (a : Line w x y) (p : Live w) (g : CreditCap K w)
    (l : 2^w.length≤x) : MissRow K x w.length := by
  have e : walk w.length x=y := a.orbit_eq
  have h := (live_iff a).mp p
  have q := credit_tag p g
  have pos : 0<4*K := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) q)
  rw [Nat.mul_comm] at q
  have t := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr q)
  refine ⟨winner_large l h,large_input l h,winner_profile h,?_,e.symm ▸ capped_height a p g,?_⟩
  · rw [e]
    have j := estimate_le (Nat.zero_le w.length) (v:=y) (y:=y) rfl
    rw [estimate_tag a (passes_of_survives h)] at j
    omega
  intro N u v
  rw [e,live_miss a p l]
  exact ⟨u,by omega⟩

theorem whole_miss_row (a : Line w x y) (p : Live w) (g : CreditCap K w)
    (l : 2^w.length≤x) (h : i≤w.length) : MissRow K x i := by
  have e := List.take_append_drop i w
  have f : Line (w.take i++w.drop i) x y := by rwa [e]
  have t : Live (w.take i++w.drop i) := by rwa [e]
  have b : CreditCap K (w.take i++w.drop i) := by rwa [e]
  obtain ⟨_,r,_⟩ := f.split
  have v : (w.take i).length=i := by rw [List.length_take,Nat.min_eq_left h]
  have u := one_miss_row r t.prefix b.prefix
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show (w.take i).length≤w.length by omega)) l)
  rwa [v] at u

theorem row_each_time (a : BoundedWinners K) (n : Nat) :
    ∃ x, 2^n≤x ∧ x<2^(n+1) ∧ ∀ i≤n, MissRow K x i := by
  obtain ⟨w,rfl,p,g⟩ := a n
  have r := (source_path w).periods 1
  have t := source_lt w
  refine ⟨firstSource w+2^w.length*1,by omega,by rw [Nat.pow_succ];omega,
    fun _ h => whole_miss_row r p g (by omega) h⟩

theorem MissRow.unique (g : MissRow K x i) {s v : Nat}
    (a : v≤x) (l : s≤i) (e : walk s v=walk i x) : s=i ∧ v=x := by
  obtain ⟨b,h⟩ := g.1.2 s l v (by omega) e
  exact ⟨b,Nat.le_antisymm a h⟩

theorem missed_interval (p : BoundedWinners K) (n : Nat) :
    ∃ x, 2^n≤x ∧ x<2^(n+1) ∧
      (∀ i≤n, ∀ N, x<N → 4*K*(N-x)≤i → Miss i (walk i x) N) ∧
      ∀ i j, i<j → j≤n → walk i x≠walk j x := by
  obtain ⟨x,b,e,h⟩ := row_each_time p n
  obtain ⟨w,_,_,g⟩ := p n
  have z : 1≤K := by simpa [ones] using g [] w rfl
  refine ⟨x,b,e,?_,?_⟩
  · intro i l N u v
    have f := (Nat.le_div_iff_mul_le (show 0<4*K by omega)).mpr
      (by rw [Nat.mul_comm];exact v)
    exact (h i l).2.2.2.2.2 N u (by omega)
  intro i j l d q
  exact Nat.ne_of_lt l ((h j d).unique (Nat.le_refl x) (Nat.le_of_lt l) q).1

/-!
## Exercise 31.2

**Statement.** Suppose a word as above exists through
time $16K$. Which table sizes are guaranteed to miss
the height of row $x$ at time $12K$? How many different
heights is the table of size $x+2$ guaranteed to miss
at their respective deadlines?

<details class="proof" markdown="1">
<summary>Solution</summary>

At $12K$ the estimate is at least $x+3$, so all sizes
$x+1,x+2,x+3$ miss this visit. Size $x+2$ misses the
visits at every deadline from $8K$ through $16K$.
These $8K+1$ heights are distinct. A height missing at
one deadline might be predicted at a later one.
</details>
-/

/-!
# An infinite family with linear error [NoLean]

**Theorem [NoLean].** There is a fixed $K$ for which
every length admits a winning word with all prefix
multipliers at most $K$ (`Multiplier.BoundedWinners`).
In fact we can choose one infinite sequence of bits
whose every prefix has these properties. The [written
proof](results.html#r-bounded-winners) uses the
arithmetic in the preceding sections. Here is the idea.

A word with a fraction $\alpha=\log_3 2$ of rises
has neutral log growth. Take a long winning beginning
with slightly more rises. Then, in blocks of a large
fixed size, keep the total number of further rises
within one of the neutral count at each boundary.
Allow fluctuations inside each block. This keeps the
multiplier above one and below a fixed cap forever.
We still have to stop other paths from beating us.

At the first loss, a shortest beating path has nearly
the same multiplier. Align its end with ours. Here are
three ways to show that a comparison is unlikely to
beat the chosen path.

1. A short rival saves many steps. Comparing at the
   **same rise count** makes those extra falls expensive
   in the probability of our suffix.
2. If there are many disagreements, each is predictable
   before the next original bit is read. Since 1 is more
   likely, a flip tends to give the rival fewer rises.
   The [weighted estimate](results.html#r-predict-flips)
   bounds how often it can keep up.
3. On long comparisons we can ignore entire blocks of
   agreements at equal remaining counts. Agreements at
   unequal counts are [restricted backwards](results.html#r-agreed-block).
   There are [few exits](results.html#r-run-exit) to
   start the backwards calculation from.

We cannot just sum a small fixed chance of failure over
infinitely many positions. Use the Lovász local lemma
on the independent block choices. Each comparison is
charged only for the blocks it actually needs. In
particular the ignored blocks do not contribute to
dependence between comparisons. The full proof treats
the change of law at the end of the beginning separately.

This yields a positive lower rate for the **largest**
error $F_n$ at each large $n$, and the simultaneous
misses proved conditionally above. There are even
[as many such paths in Hausdorff dimension](results.html#r-winner-dimension)
as the elementary count of possible rise totals allows.
Dimension concerns binary residues that remain compatible
as the length grows. It gives no positive integer whose
whole orbit has those bits.

**Open question** Does $F_n/n$ tend to $1/(6\ln3)$?
The construction gives a large $K$ and a correspondingly
small positive rate. The [greedy test](Chapter28.html)
would reach the upper rate if it kept succeeding.
-/

end Collatz.Multiplier
