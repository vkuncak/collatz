import Collatz.StreamCircuit

/-!
# A lower bound with arbitrary sharing

List the Boolean values computed by the gates on an incoming
carry and bit. We allow arbitrary functions on this list, even
ones a single gate could never implement. An output wire may
depend on just the carry, just the bit, or a single listed value,
possibly inverted (`Hardware.Feeds`). The same value may serve
many output wires. Every Boolean circuit with one output per gate
satisfies this condition by following each next-register wire
back to its source, with the machine in normal input mode.

Select one predecessor and bit leading to each carry. Two carries
that give the same vector of gate values at these selected
predecessors must have the same next register word. Therefore
$q\le 2^g$ even when $g$ counts just the gates directly driving
registers. This lower bound for the transition logic comes in
addition to the usual lower bound on memory.
-/

namespace Collatz.Hardware

def Feeds (q : Nat) (code : List Register) (gates : List Signal) :=
  ∀ f ∈ code,
    (∀ c, c<q → f (next q c 0)=f (next q c 1)) ∨
    (∃ a : Bool → Bool, ∀ c, c<q → ∀ b, b<2 → f (next q c b)=a (b==1)) ∨
    (∃ g ∈ gates, ∃ a : Bool → Bool, ∀ c, c<q → ∀ b, b<2 →
       f (next q c b)=a (g c b))

def bits {α : Type} (ev : α → Bool) : List α → Nat
  | [] => 0
  | f::fs => (ev f).toNat + 2 * bits ev fs

theorem bit_bound {α : Type} (ev : α → Bool) (l : List α) : bits ev l < 2^l.length := by
  induction l with
  | nil => simp [bits]
  | cons f fs ih =>
    rw [bits,List.length_cons,Nat.pow_succ]
    cases ev f <;> simp <;> omega

theorem bit_eq {α : Type} {ev ew : α → Bool} {l : List α}
    (eq : bits ev l=bits ew l) : ∀ f ∈ l, ev f=ew f := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    rw [bits,bits] at eq
    have h : ev g=ew g := by
      cases a : ev g <;> cases b : ew g <;> simp [a,b] at * <;> omega
    rw [h] at eq
    intro f m
    rcases List.mem_cons.mp m with rfl|mem
    · exact h
    · exact ih (by omega) _ mem

theorem packing {α : Type} (q : Nat) (l : List α) (ev : Nat → α → Bool)
    (inj : ∀ x, x<q → ∀ y, y<q → (∀ f ∈ l, ev x f=ev y f) → x=y) :
    q ≤ 2^l.length := by
  let xs := (List.range q).map (fun x => bits (ev x) l)
  have nd : xs.Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j m n lt eq
    exact Nat.ne_of_lt lt (inj i (List.mem_range.mp m) j (List.mem_range.mp n) (bit_eq eq))
  have sub : xs ⊆ List.range (2^l.length) := by
    intro v h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (bit_bound (ev x) l)
  simpa [xs] using nd.length_le_of_subset sub

theorem storage {q : Nat} {code : List Register} (inj : Separates q code) :
    q≤2^code.length := packing q code (fun x f => f x) inj

theorem gate_bound {q : Nat} {code : List Register} {gates : List Signal}
    (odd : q%2=1) (inj : Separates q code) (net : Feeds q code gates) :
    q ≤ 2^gates.length := by
  apply packing q gates (fun x g => g (predecessor q x).1 (predecessor q x).2)
  intro x lx y ly same
  apply inj _ lx _ ly
  intro f mem
  rcases net f mem with h|⟨a,h⟩|⟨g,m,a,h⟩
  · exact (ignores_input odd h lx).trans (ignores_input odd h ly).symm
  · exact (ignores_carry odd a h lx).trans (ignores_carry odd a h ly).symm
  · obtain ⟨px,bx,ex⟩ := onto lx
    obtain ⟨py,by',ey⟩ := onto ly
    rw [← ex,← ey,h _ px _ bx,h _ py _ by',same _ m]

theorem power_bound {code : List Register} {gates : List Signal}
    (slow : Bool) (k : Nat)
    (inj : Separates (3^Stream.lastRise slow k) code)
    (net : Feeds (3^Stream.lastRise slow k) code gates) :
    3^Stream.lastRise slow k ≤ 2^gates.length :=
  gate_bound (WordGrowth.odd_three_pow _) inj net

end Collatz.Hardware
