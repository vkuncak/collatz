import Collatz.FirstRun
import Collatz.Realize
import Collatz.SharedPrefix

/-!
# How often do the misses occur?

Start with an odd number $m$ of rows. Repeatedly
double the table. The exponent $a$ counts the doublings,
so $N=2^a m$. Keep $r$ fixed by $2^r\le m<2^{r+1}$.
We still look for a run starting two steps past the
last complete block. Its first date now moves with $a$.

**Theorem.** The only eligible $m$ have
$$
            3m\ge2^{r+2},\qquad m\bmod 8\in\{5,7\}.
$$
For each such $m$ and any $L\ge0$, **exactly one** in
every $2^{r+L}$ consecutive exponents $a\ge2$ gives
at least $L+1$ missed records in a row.

The two possible residues come from $3^a$ alternating
between 1 and 3 modulo eight. To get all the extra
binary digits we can reuse the [construction for
coordinated climbs](Chapter03.html). For existence
we choose one bit of the exponent at a time
(`Coordinated.lift_sum`). For uniqueness, if two
exponents work, their difference $d$ must have
$3^d\equiv1\pmod{2^{r+2+L}}$. The order of three
(`SharedPrefix.order`) then forces $2^{r+L}\mid d$.
-/

namespace Collatz.Multiplier

open WordGrowth

variable {a r m L C j : Nat}

def EligibleRows (m r : Nat) :=
  2^(r+2)≤3*m ∧ (m%8=5 ∨ m%8=7)

theorem three_eight (a : Nat) : 3^a%8=1 ∨ 3^a%8=3 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem run_eligible (b : m%2=1) (l : 2^r≤m) (h : m<2^(r+1))
    (p : MissedRun (2^a*m) (a+r+2) L) : EligibleRows m r := by
  obtain ⟨_,g,d⟩ := (run_test rfl b l h).mp p
  have q : 1≤r := by
    by_cases u : r=0
    · subst r;omega
    omega
  have u : 8 ∣ 3^a*m+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3≤r+2+L by omega)) d
  have z := Nat.mod_eq_zero_of_dvd u
  rw [Nat.add_mod,Nat.mul_mod] at z
  refine ⟨g,?_⟩
  rcases three_eight a with e|e <;> rw [e] at z <;> omega

theorem run_digit (e : m%8=5 ∨ m%8=7) (c : 2≤C) (j : Nat) :
    ∃ a, C≤a ∧ a<C+2^(j+1) ∧ 2^(j+3) ∣ 3^a*m+1 := by
  rcases e with u|u
  · obtain ⟨a,d,g,z⟩ := Coordinated.lift_sum (A:=m) (B:=1) (by omega) (by omega) j C
    exact ⟨a,d,g,by rwa [Nat.mul_comm]⟩
  obtain ⟨a,d,g,z⟩ := Coordinated.lift_sum (A:=3*m) (B:=1) (by omega) (by omega) j (C-1)
  refine ⟨a+1,by omega,by omega,?_⟩
  rw [Nat.pow_succ 3,Nat.mul_assoc,Nat.mul_comm (3^a)]
  exact z

theorem run_spacing {u v : Nat} (p : u≤v)
    (f : 2^(j+3) ∣ 3^u*m+1) (g : 2^(j+3) ∣ 3^v*m+1) :
    2^(j+1) ∣ v-u := by
  have a := Nat.dvd_mul_left_of_dvd f (3^(v-u))
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel p,Nat.mul_one] at a
  have d := Nat.dvd_sub a g
  rw [Nat.add_sub_add_left] at d
  apply SharedPrefix.order j
  have h := Nat.pow_pos (n:=v-u) (by decide : 0<3)
  have l : 1<2^(j+3) := Nat.one_lt_two_pow (by omega)
  calc
    _ = (3^(v-u)-1+1)%2^(j+3) := by rw [Nat.sub_add_cancel h]
    _ = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt l]

theorem run_frequency (b : m%2=1) (l : 2^r≤m) (h : m<2^(r+1))
    (e : EligibleRows m r) (c : 2≤C) (L : Nat) :
    ∃ a, C≤a ∧ a<C+2^(r+L) ∧ MissedRun (2^a*m) (a+r+2) L ∧
      ∀ v, C≤v → v<C+2^(r+L) → MissedRun (2^v*m) (v+r+2) L → v=a := by
  have q : 1≤r := by
    have := e.1
    by_cases p : r=0
    · subst r;omega
    omega
  let j := r+L-1
  have u : j+1=r+L := by unfold j;omega
  have w : j+3=r+2+L := by omega
  obtain ⟨a,f,g,d⟩ := run_digit e.2 c j
  rw [u] at g
  refine ⟨a,f,g,(run_test rfl b l h).mpr ⟨by omega,e.1,by rwa [← w]⟩,?_⟩
  intro v i z s
  have t := ((run_test rfl b l h).mp s).2.2
  rw [← w] at t
  by_cases p : v=a
  · exact p
  rcases Nat.le_total a v with k|k
  · have := Nat.le_of_dvd (by omega : 0<v-a) (run_spacing k d t)
    rw [u] at this
    omega
  have := Nat.le_of_dvd (by omega : 0<a-v) (run_spacing k t d)
  rw [u] at this
  omega

/-!
# Half the runs stop at each length

In a window twice as long, exactly two exponents give
a run of at least $L+1$ missed records. Exactly one
continues for at least $L+2$. Thus exactly one gives
a run of length **exactly** $L+1$. This is a count
over table sizes along a doubling sequence. It is not
an independence assumption on parities in an orbit.
-/

def RunEnds (m r a L : Nat) :=
  MissedRun (2^a*m) (a+r+2) L ∧ ¬MissedRun (2^a*m) (a+r+2) (L+1)

theorem run_ends (b : m%2=1) (l : 2^r≤m) (h : m<2^(r+1))
    (e : EligibleRows m r) (c : 2≤C) (L : Nat) :
    ∃ a, C≤a ∧ a<C+2^(r+L+1) ∧ RunEnds m r a L ∧
      ∀ v, C≤v → v<C+2^(r+L+1) → RunEnds m r v L → v=a := by
  obtain ⟨x,i,j,s,f⟩ := run_frequency b l h e c L
  obtain ⟨y,k,p,q,g⟩ := run_frequency b l h e (show 2≤C+2^(r+L) by omega) L
  obtain ⟨z,a,d,t,u⟩ := run_frequency b l h e c (L+1)
  rw [← Nat.add_assoc r,Nat.pow_succ 2 (r+L)] at u d
  rw [Nat.pow_succ 2 (r+L)]
  have both (v) (w : C≤v) (o : v<C+2^(r+L)*2) (m' : MissedRun (2^v*m) (v+r+2) L) :
      v=x ∨ v=y := by
    by_cases m : v<C+2^(r+L)
    · exact .inl (f v w m m')
    exact .inr (g v (by omega) (by omega) m')
  have eq := both z a d (fun i b => t i (by omega))
  have end_neq (v) (v' : RunEnds m r v L) : v≠z := by
    intro w
    subst v
    exact v'.2 t
  rcases eq with rfl | rfl
  · refine ⟨y,by omega,by omega,⟨q,fun m => ?_⟩,?_⟩
    · have := u y (by omega) (by omega) m
      omega
    intro v o o' m
    exact (both v o o' m.1).resolve_left (end_neq v m)
  refine ⟨x,i,by omega,⟨s,fun m => ?_⟩,?_⟩
  · have := u x (by omega) (by omega) m
    omega
  intro v o o' m
  exact (both v o o' m.1).resolve_right (end_neq v m)

/-!
# The seven-row family

Take $m=7$, so $r=2$. Every four consecutive
exponents $a\ge2$ contain one with a missed record
at the first possible date $a+4$. For two consecutive
misses the interval has length eight. For three it
has length sixteen. We can ask for **any** positive
run length, and for any lower bound on $a$.

| Doublings $a$ | Rows | First date tested | Initial run length |
| ---: | ---: | ---: | ---: |
| 2 | 28 | 6 | 3 |
| 6 | 448 | 10 | 1 |
| 10 | 7,168 | 14 | 2 |
| 18 | 1,835,008 | 22 | 5 |

A run can arise from the same last row all the way
through. A one-row enlargement in the estimate repairs
**every** record in it. The result concerns the error
at each discovery date. Permanence is a separate
question, settled for these three records at 28 rows
in [Chapter 21](Chapter21.html).

## Exercise 41.2

**Statement.** Could a table of exactly $2^k$ rows
miss the first possible record at $k+2$? Does this
rule out missed records in such tables?

<details class="proof" markdown="1">
<summary>Solution</summary>

Here $m=1$ and $r=0$. The size test would require
$3\ge4$. So there is no miss of a strict new peak
at $k+2$. But [the 32-row table](Chapter38.html)
misses the later record 4616 on its first date.

</details>
-/

theorem seven_runs (L B : Nat) :
    ∃ a, B≤a ∧ RunEnds 7 2 a L := by
  obtain ⟨a,c,_,h,_⟩ := run_ends (m:=7) (r:=2) (by decide) (by decide) (by decide)
    (by unfold EligibleRows;decide) (show 2≤B+2 by omega) L
  exact ⟨a,by omega,h⟩

theorem seven_test {a L : Nat} (l : 2≤a) :
    MissedRun (2^a*7) (a+4) L ↔ 2^(4+L) ∣ 3^a*7+1 := by
  rw [show a+4=a+2+2 by omega,
    run_test (a:=a) (m:=7) (r:=2) rfl (by decide) (by decide) (by decide)]
  exact ⟨fun h => h.2.2,fun h => ⟨l,by decide,h⟩⟩

theorem seven_examples :
    RunEnds 7 2 2 2 ∧ RunEnds 7 2 6 0 ∧ RunEnds 7 2 10 1 ∧ RunEnds 7 2 18 4 := by
  unfold RunEnds
  simp only [show ∀ a, a+2+2=a+4 by intro a;omega]
  simp only [seven_test (a:=2) (by decide),seven_test (a:=6) (by decide),
    seven_test (a:=10) (by decide),seven_test (a:=18) (by decide)]
  decide +kernel

theorem no_first_dyadic (k : Nat) : ¬MissedPeak (2^k) (k+2) := by
  intro p
  have e : MissedRun (2^k*1) (k+0+2) 0 := by
    intro j h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simpa using p
  have := (run_eligible (m:=1) (r:=0) (by decide) (by decide) (by decide) e).1
  contradiction

end Collatz.Multiplier
