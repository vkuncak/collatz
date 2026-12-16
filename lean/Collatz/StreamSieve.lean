import Collatz.StreamTrit

/-!
# A decision diagram with small layers

For the prefix ending at time $d$, the quantity
$75235h-47468d$ orders the relevant multipliers. A path
with at most $a$ odd steps ending at the same height can
score at most $R_a$, the table of [Chapter 56](Chapter56.html)
(`Competitor.reward`). If this table entry beats our score,
reject the prefix. Equality is allowed.

We test every prefix, including the last one. The predicate
`Obdd.Screen` uses the full orbit. The program `Obdd.read`
only has the time, the two fields of `Obdd.Memory` and the
next input parity. On the unique start corresponding to the
word, they give the same answer (`Obdd.at_address`).
-/

namespace Collatz.Obdd

open Competitor Coordinated DropScan

def snapshot (j d x : Nat) := record j (oddCount d x) (walk d x)

def permits (j d : Nat) (s : Memory) :=
  reward (min j s.rises) s.residue + 47468*d ≤ 75235*s.rises

def passes (j i x : Nat) := Safe (min j (oddCount i x)) i x

def Screen (j k x : Nat) := ∀ i, i≤k → passes j i x

def read (j d : Nat) (s : Memory) : List Bool → Bool
  | [] => decide (reward (min j s.rises) s.residue + 47468*d ≤ 75235*s.rises)
  | b::w => decide (reward (min j s.rises) s.residue + 47468*d ≤ 75235*s.rises) &&
      read j (d+1) (move j s b.toNat) w

variable {j d x k n : Nat} {w : List Bool}

theorem from_snapshot (j d x : Nat) :
    permits j d (snapshot j d x) ↔ passes j d x := by
  unfold permits snapshot record passes Competitor.Safe
  dsimp only
  rw [periodic (Nat.mod_mod ..)]

theorem next_snapshot (j d x : Nat) :
    move j (snapshot j d x) (walk d x%2)=snapshot j (d+1) x := by
  rw [snapshot,move_correct,snapshot,oddCount_add]
  simp only [oddCount,Nat.add_zero,walk,orbit_succ]

theorem read_iff (m : matchesWord (walk d x) w) (j : Nat) :
    read j d (snapshot j d x) w=true ↔ ∀ i, d≤i → i≤d+w.length → passes j i x := by
  induction w generalizing d with
  | nil =>
    change decide _=true ↔ _
    rw [decide_eq_true_eq]
    change permits j d (snapshot j d x) ↔ _
    rw [from_snapshot]
    simp only [List.length_nil,Nat.add_zero]
    exact ⟨fun p i l u => by rwa [show i=d by omega],fun h => h d (by omega) (by omega)⟩
  | cons b w ih =>
    obtain ⟨e,r⟩ := m
    have g : matchesWord (walk (d+1) x) w := by rwa [walk,orbit_succ]
    rw [read,Bool.and_eq_true,decide_eq_true_eq,← e,next_snapshot,ih g]
    change permits j d (snapshot j d x) ∧ _ ↔ _
    rw [from_snapshot,List.length_cons]
    constructor
    · rintro ⟨a,h⟩ i l u
      rcases Nat.eq_or_lt_of_le l with rfl|p
      · exact a
      exact h i p (by omega)
    exact fun h => ⟨h _ (by omega) (by omega),fun i l u => h i (by omega) (by omega)⟩

def accepts (j : Nat) (w : List Bool) := read j 0 ⟨0,0⟩ w

theorem on_input (h : matchesWord x w) (j : Nat) :
    accepts j w=true ↔ Screen j w.length x := by
  have u := read_iff (d:=0) (x:=x) h j
  have z : snapshot j 0 x=⟨0,0⟩ := by simp [snapshot,record,oddCount,walk,orbit,Nat.mod_one]
  rw [z] at u
  simpa only [accepts,Screen,Nat.zero_le,forall_const,Nat.zero_add] using u

theorem at_address (w : List Bool) (j : Nat) :
    accepts j w=true ↔ Screen j w.length (address w) := on_input (realizes_address w) j

end Collatz.Obdd
