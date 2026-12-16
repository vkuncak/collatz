import Collatz.StreamNode

/-!
# The exact nodes for low bits first

Take the $k$-bit starts that are at least 2 and have never
gone below their starting value through step $k$. This is
the set left by **one specific test** for a proof by induction.
The [coefficient test](Chapter76.html) agrees exactly with it
for $2\le k\le447$ by [Chapter 4](Chapter04.html). We use
that range for actual waiting and arbitrary horizons for the
coefficient test.

Let $s$ be the last possible first failure through $k$, and
let $h$ be the number of odd inputs among the $d$ steps so
far. If we failed earlier, stop with no. If $3^h\ge 2^k$
and we have survived, stop with yes. Otherwise we must test
bit $d$. Two such nodes are equal precisely when both $h$
and the low $s-d$ bits of $T^d(x)$ agree, where $x$ is
the value of the prefix. See `Survival.state`.

A useful saving from OBDDs is skipping irrelevant variables.
Here that saving ends as soon as we remove the two kinds of
terminal. **Every undecided prefix needs the very next bit**.
-/

namespace Collatz.Obdd

open Survival Coverage DropScan

def survives (k x : Nat) := ¬Contracts k x

def needs (k d x : Nat) := survives d x ∧ 3^oddCount d x<2^k

variable {k H s d x y n : Nat}

theorem waiting (p : 2≤k) (a : k≤447) : Waiting k=survives k := by
  funext v
  apply propext
  exact (waiting_iff p fun z l i r => timely447 z l i (by omega)).trans growing

theorem merge (a : Date k H s) (l : d≤k) :
    Same (k-d) (row (survives k) d x) (row (survives k) d y) ↔
      state k s d x=state k s d y := fixed a l

theorem test (a : Date k H s) (l : d<k) :
    Test (k-(d+1)) (row (survives k) d x) ↔ needs k d x := by
  constructor
  · rintro ⟨u,_,diff⟩
    change ¬(query k d x (2*u) ↔ query k d x (2*u+1)) at diff
    by_cases f : Contracts d x
    · rw [(dead (Nat.le_of_lt l) s f).1] at diff
      exact absurd Iff.rfl diff
    refine ⟨f,Nat.lt_of_not_ge fun yes => ?_⟩
    rw [live_query (Nat.le_of_lt l) f,accept (Nat.le_of_lt l) yes] at diff
    exact diff Iff.rfl
  rintro ⟨p,q⟩
  rw [branch_at]
  exact branch a l p q

theorem actual (p : 2≤k) (a : k≤447) (b : Date k H s) (l : d<k) :
    (Same (k-d) (row (Waiting k) d x) (row (Waiting k) d y) ↔
      state k s d x=state k s d y) ∧
    (Test (k-(d+1)) (row (Waiting k) d x) ↔ needs k d x) := by
  rw [waiting p a]
  exact ⟨merge b (Nat.le_of_lt l),test b l⟩

/-!
Give each cofactor an identifier. Only identifiers of nodes
testing bit 31 must lie in the range from 0 to $n-1$.
Even with free identifiers for all other cases we need
at least **5,687,369** identifiers for that bit alone at
64 steps. This lower bound is kernel checked. The much
larger exact count below uses external programs.
-/

theorem layer64 {code : Nat → Nat}
    (sound : ∀ x, x<2^31 → ∀ y, y<2^31 → code x=code y →
      Same 33 (row (Waiting 64) 31 x) (row (Waiting 64) 31 y))
    (bound : ∀ x, x<2^31 → Test 32 (row (Waiting 64) 31 x) → code x<n) :
    5687369≤n := by
  rw [waiting (k:=64) (by decide) (by decide)] at sound bound
  have date := lastBit_spec (k:=64) (by decide)
  rw [sixty_four.1] at date
  have faith : Faithful 64 31 code := sound
  rw [← price64,← List.length_range (n:=n)]
  apply cost_le date (by decide) (by decide) faith
  intro e _ lim x hx
  obtain ⟨small,live,eq⟩ := in_pool.mp hx
  apply List.mem_range.mpr (bound x small _)
  refine (test date (show 31<64 by decide)).mpr ⟨growing.mp live,?_⟩
  have := WordGrowth.split_count 31 x
  rwa [show oddCount 31 x=31-e by omega]

end Collatz.Obdd
