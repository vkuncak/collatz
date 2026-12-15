import Collatz.ScreenCover

/-!
# How to certify that nothing was skipped

Choose any final deadline $D\ge t$. Check the starts
below $F$ directly, and check the selected starts.
Success is **equivalent** to every $2\le x<N$
dropping by $D$ (`DropScan.search_iff`).

Suppose someone hands us a list from a very fast
generator. What would we have to check? Require
that each entry is in range and passes the rule,
that the list has no repeats, and that its length
equals the [rank count](Chapter50.html). This is a
certificate of completeness (`DropScan.Census`).
The three checks let us use that list in any order
(`DropScan.census_deadline`).

When the strict test is exact, the selected starts
have had no earlier drop. We can continue directly
from $T^t(x)$, comparing future values to the **original**
$x$ (`DropScan.tail_only`).
-/

namespace Collatz.DropScan

variable {i h x D F t n a b : Nat} {P : Nat → Nat → Prop} [DecidableRel P]

def Search (n D F : Nat) (xs : List Nat) :=
  ∀ x, 1<x → x<n → (x<F ∨ x∈xs) → ∃ i≤D, walk i x<x

theorem search_iff (n0 : 0<n) (size : n≤2^(a+b)) (l : a+b≤D)
    (c : Covers P F (a+b)) :
    Deadline (n-1) D ↔ Search n D F (joinedRows P a b n) := by
  constructor
  · exact fun g x h k _ => g x h (by omega)
  intro g x h k
  apply Classical.byContradiction
  intro v
  have w : Waiting (a+b) x :=
    ⟨h,fun i u => Nat.le_of_not_gt fun z => v ⟨i,by omega,z⟩⟩
  apply v
  apply g x h (by omega)
  by_cases y : x<F
  · exact Or.inl y
  right
  rw [joined_exact P size,exactRows,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨by omega,c.1 x w (by omega)⟩

def Census (P : Nat → Nat → Prop) [DecidableRel P] (a b n : Nat) (xs : List Nat) :=
  xs.Nodup ∧ xs.length=ranked P a b n ∧
  ∀ x∈xs, x<n ∧ ∀ i≤a+b, 0<i → P i (oddCount i x)

theorem census_exact {xs : List Nat} (size : n≤2^(a+b)) (r : Census P a b n xs) :
    x∈xs ↔ x∈joinedRows P a b n := by
  rw [joined_exact P size]
  have sub : xs ⊆ exactRows P (a+b) n := by
    intro y h
    rw [exactRows,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact r.2.2 y h
  refine ⟨fun e => sub e,?_⟩
  intro v
  apply Classical.byContradiction
  intro m
  have g := List.nodup_cons.mpr ⟨m,r.1⟩
  have u := g.length_le_of_subset (show x::xs ⊆ exactRows P (a+b) n from by
    intro y h
    rcases List.mem_cons.mp h with rfl|p
    · exact v
    exact sub p)
  rw [List.length_cons,r.2.1,ranked_eq P size] at u
  omega

theorem census_deadline {xs : List Nat} (n0 : 0<n) (size : n≤2^(a+b)) (l : a+b≤D)
    (c : Covers P F (a+b)) (r : Census P a b n xs) :
    Deadline (n-1) D ↔ Search n D F xs := by
  rw [search_iff n0 size l c]
  simp only [Search,census_exact size r]

theorem waiting_list (size : n≤2^(a+b)) (m : 2≤a+b) (l : a+b≤447) :
    x∈joinedRows aboveLine a b n ↔ x<n ∧ Waiting (a+b) x := by
  rw [joined_exact _ size,exactRows,List.mem_filter,List.mem_range,decide_eq_true_eq,
    above_exact m l]

theorem tail_only (size : n≤2^(a+b)) (m : 2≤a+b) (l : a+b≤447)
    (h : x∈joinedRows aboveLine a b n) :
    (∃ i≤a+b+D, walk i x<x) ↔ (∃ j≤D, walk j (walk (a+b) x)<x) := by
  have walk_add (s u v : Nat) : walk (s+u) v=walk u (walk s v) := orbit_add T _ _ _
  have p := ((waiting_list size m l).mp h).2.2
  constructor
  · rintro ⟨i,u,v⟩
    have g : a+b<i := Nat.lt_of_not_ge fun z => Nat.not_lt_of_ge (p _ z) v
    refine ⟨i-(a+b),by omega,?_⟩
    rwa [← walk_add,Nat.add_sub_of_le (by omega)]
  rintro ⟨j,u,v⟩
  exact ⟨a+b+j,by omega,by rwa [walk_add]⟩

end Collatz.DropScan
