import Collatz.StreamCover

/-!
# Every regular overapproximation accepts a whole progression

Let a deterministic machine with $N$ states accept every surviving
word at **every length**. Follow the states reached on successive
ones, starting with the empty word. A state repeats among the
first $N+1$ states. At $N-1$ ones the machine is on the loop,
so the same state occurs after arbitrarily many ones.

Pick any finite suffix. At a late enough turn around that loop,
all words with this suffix survive by the preceding result.
The machine must therefore accept the same suffix already after
$N-1$ ones. In particular at every length $n\ge N-1$ it accepts
at least the fraction $2^{1-N}$ of **all** words.

A machine specialized to a single length can avoid this limitation.
The quantifier over all lengths is essential.
-/

namespace Collatz.Coverage

variable {Q : Type}

structure Reader (Q : Type) where
  initial : Q
  step : Q → Nat → Q
  accept : Q → Prop

namespace Reader

variable (m : Reader Q)

def run (s : Q) : Nat → Nat → Q
  | 0, _ => s
  | d+1, x => run (m.step s (x%2)) d (x/2)

def Covers := ∀ d x, x<2^d → ¬Contracts d x → m.accept (m.run m.initial d x)

theorem append (s : Q) (r t : Nat) {d x : Nat} (fit : x<2^d) :
    m.run s (d+r) (x+2^d*t)=m.run (m.run s d x) r t := by
  induction d generalizing s x with
  | zero =>
    have : x=0 := by simp at fit; omega
    simp [this,run]
  | succ d ih =>
    rw [Nat.succ_add,run,run,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide)]
    apply ih
    rw [Nat.pow_succ] at fit
    omega

def state (n : Nat) := m.run m.initial n (mask n)

theorem next (n : Nat) : m.state (n+1)=m.step (m.state n) 1 := by
  have := Nat.two_pow_pos n
  have e : mask (n+1)=mask n+2^n*1 := by unfold mask; rw [Nat.pow_succ]; omega
  rw [state,e,m.append _ _ _ (show mask n<2^n by unfold mask; omega)]
  rfl

theorem same_later {i j : Nat} (eq : m.state i=m.state j) (t : Nat) :
    m.state (i+t)=m.state (j+t) := by
  induction t with
  | zero => exact eq
  | succ t ih => rw [← Nat.add_assoc,← Nat.add_assoc,m.next,m.next,ih]

theorem repeats (states : List Q) (fin : ∀ i, m.state i ∈ states) :
    ∃ i j, i<j ∧ j≤states.length ∧ m.state i=m.state j := by
  apply Classical.byContradiction
  intro no
  let ns := List.range (states.length+1)
  have distinct : (ns.map m.state).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ mem l eq
    exact no ⟨i,j,l,Nat.le_of_lt_succ (List.mem_range.mp mem),eq⟩
  have sub : ns.map m.state ⊆ states := by
    intro q mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact fin i
  have s := distinct.length_le_of_subset sub
  simp [ns] at s
  omega

theorem loop (states : List Q) (fin : ∀ i, m.state i ∈ states) (d : Nat)
    (late : states.length≤d+1) (a : Nat) :
    ∃ n, a≤n ∧ m.state d=m.state n := by
  obtain ⟨i,j,l,t,e⟩ := m.repeats states fin
  induction a with
  | zero => exact ⟨d,Nat.zero_le _,rfl⟩
  | succ a ih =>
    obtain ⟨n,le,same⟩ := ih
    by_cases h : i≤n
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨j+r,by omega,same.trans (m.same_later e r)⟩
    exact ⟨d,by omega,rfl⟩

theorem cylinder (states : List Q) (fin : ∀ i, m.state i ∈ states) (cover : m.Covers)
    {d r t : Nat} (late : states.length≤d+1) (fit : t<2^r) :
    m.accept (m.run m.initial (d+r) (mask d+2^d*t)) := by
  have l (n : Nat) : mask n<2^n := by unfold mask; have := Nat.two_pow_pos n; omega
  obtain ⟨n,many,e⟩ := m.loop states fin d late (2*r)
  have c := cover _ _ (Pairs.extend (l n) fit) (accept_all many t)
  rw [m.append _ _ _ (l n)] at c
  rw [m.append _ _ _ (l d)]
  unfold state at e
  rwa [e]

end Reader
end Collatz.Coverage
