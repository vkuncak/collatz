import Collatz.DropInverse
import Collatz.DropWitness

/-!
# Five ways to reach one peak

The smallest input credited with this height in
[Kontorovich and Lagarias, Table 3](https://arxiv.org/pdf/0910.1944#page=13)
is $1\,410\,123\,943$. Our fastest input is larger.
Both answers fit the same table. Read each row as a deadline
for visiting $H$ (`DropScan.pair32`). The steps used equal
the first date in each range. The third column counts odd inputs.

| By step | Least start | Odd | Error |
|---|---:|---:|---:|
| 189 | 4,015,548,263 | 138 | 1 |
| 190–192 | 2,677,032,175 | 139 | 1 |
| 193–195 | 2,379,584,155 | 141 | 1 |
| 196 | 2,115,185,915 | 143 | 2 |
| 197+ | 1,410,123,943 | 144 | 1 |

In every row the least start also gives the best multiplier
$p$. The last column subtracts that start from $\lfloor H/p\rfloor$
(`Multiplier.profileStart`). The additions alone account for
the entire error. This quantity can **increase** when the
deadline grows, then decrease again.

The kernel checks the comparisons for deadlines 189 through
197. After 197 the eligible list is unchanged. The proof
uses the bound on all maximizing starts from the previous
section. We never enumerate the inverse tree of depth 197.
-/

namespace Collatz.DropScan

open Multiplier

variable {n x t : Nat}

def pair32 (n : Nat) : Nat × Nat :=
  if 197 ≤ n then (1410123943,197)
  else if 196 ≤ n then (2115185915,196)
  else if 193 ≤ n then (2379584155,193)
  else if 190 ≤ n then (2677032175,190)
  else (4015548263,189)

def gap32 (n : Nat) : Nat := if n = 196 then 2 else 1

theorem finite32 : ∀ n ∈ (List.range 9).map (· + 189),
    let v := pair32 n
    v ∈ goal32.visits ∧ v.2 ≤ n ∧ v.1+v.2/3 ≤ 2^32 ∧
    (∀ u ∈ goal32.visits, u.2 ≤ n → v.1 ≤ u.1 ∧
      3^oddCount u.2 u.1*2^v.2 ≤ 3^oddCount v.2 v.1*2^u.2) ∧
    2^v.2*goal32.high/3^oddCount v.2 v.1 = v.1+gap32 n := by
  decide +kernel

theorem table32 (late : 189 ≤ n) :
    let v := pair32 n
    v ∈ goal32.visits ∧ v.2 ≤ n ∧ v.1+v.2/3 ≤ 2^32 ∧
    Dominates goal32 n v.1 v.2 ∧
    2^v.2*goal32.high/3^oddCount v.2 v.1 = v.1+gap32 n := by
  have a : min n 197 ∈ (List.range 9).map (· + 189) :=
    List.mem_map.mpr ⟨min n 197-189,List.mem_range.mpr (by omega),by omega⟩
  have u := finite32 _ a
  have e : pair32 (min n 197) = pair32 n := by
    by_cases l : n ≤ 197
    · rw [Nat.min_eq_left l]
    rw [Nat.min_eq_right (by omega)]
    unfold pair32
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  have g : gap32 (min n 197) = gap32 n := by
    unfold gap32;split <;> split <;> omega
  rw [e,g] at u
  obtain ⟨v,l,b,f,q⟩ := u
  refine ⟨v,by omega,b,?_,q⟩
  intro z m h
  have cap : ∀ u ∈ goal32.visits, u.2 ≤ 197 := by decide
  have := cap z m
  exact f z m (by omega)

theorem Certified.table (h : Certified goal32 (2^32)) (late : 189 ≤ n) :
    leastInput n 3562942561397226080 = (pair32 n).1 ∧
    profileStart n 3562942561397226080 = (pair32 n).1 + gap32 n ∧
    AtProfile n 3562942561397226080 (pair32 n).1 (pair32 n).2 := by
  obtain ⟨m,l,b,d,e⟩ := table32 late
  obtain ⟨a,g⟩ := h.inverse (by decide) b (listed32 m) l d
  exact ⟨a,g.estimate.trans e,g⟩

/-!
## One common final path

All five listed starts are positions 0, 1, 4, 7 and 8
on the path of the smallest, in order of **decreasing**
travel time. The drop argument now applies to every
successful input through $2^{32}$. The last 189 steps
always begin at $4\,015\,548\,263$ (`DropScan.Certified.gate`).
There can still be many ways to reach that input.

## Exercise 44.2

**Statement.** A row smaller than $2\,115\,185\,915$
reaches $H$ at step 196. Which entries in the table
would this contradict?

<details class="proof" markdown="1">
<summary>Solution</summary>

Only the answer at 196 is immediately contradicted.
An arrival at 196 is too late for earlier deadlines.
For later ones the smaller input may still be above
$1\,410\,123\,943$.

</details>
-/

theorem Certified.gate (h : Certified goal32 (2^32)) (size : x ≤ 2^32) :
    walk t x = 3562942561397226080 ↔
    ∃ s, walk s x = 4015548263 ∧ s+189=t := by
  constructor
  · intro a
    obtain ⟨z,i,s,_,m,q,r,_⟩ := h.visit (by decide) size a
    obtain ⟨b,g⟩ := via_fastest _ m
    change 189 ≤ i at b
    refine ⟨s+(i-189),?_,by omega⟩
    rw [walk,orbit_add]
    change walk (i-189) (walk s x) = 4015548263
    rw [r]
    exact g
  rintro ⟨s,r,rfl⟩
  rw [walk,orbit_add]
  change walk 189 (walk s x) = _
  rw [r];exact peak32

end Collatz.DropScan
