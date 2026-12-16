import Collatz.StreamUnique

/-!
# From prefixes to the complete state list

A state is available if some low bits leave that calculation to do
(`Stream.Available`). This definition uses all positive high continuations.
Given an actual input prefix, `Stream.scan` produces such a state. Conversely
the uniqueness result means an available state is reached by that
very scan.

For the transient part, take $d$ low bits and interpret them as $x$.
Write $h$ for the number of odd inputs in $d$ shortcut steps.
The cost (`Stream.spent`) is $d$ for the shortcut or $d+h$ on the ordinary
clock. If time remains, we arrive at the triple
$(k-\mathrm{cost},h,T^d(x))$. Equal heights with the same $d,h$
save states. This is exactly the [multiplicity problem](Chapter16.html)
since adding $2^d$ moves every start to the next band and translates
all these heights by the same $3^h$.
-/

namespace Collatz.Stream

def request (slow : Bool) (k d x u : Nat) :=
  orbit (rule slow) k (x+2^d*u)

def Available (slow : Bool) (k : Nat) (s : State) :=
  ∃ d x, x < 2^d ∧ Front (request slow k d x) (s.value slow)

variable {k d x : Nat} {s : State} {slow : Bool}

theorem scan_front (slow : Bool) (k d x : Nat) :
    Front (request slow k d (x%2^d)) ((scan slow k x d).dest.value slow) :=
  ⟨_,_,(scan_valid slow k x d).1,fun u _ => (scan_value slow k x d u).symm⟩

theorem available_iff :
    Available slow k s ↔ ∃ d x, (scan slow k x d).dest=s := by
  constructor
  · rintro ⟨d,x,h,f⟩
    have g := scan_front slow k d x
    rw [Nat.mod_eq_of_lt h] at g
    exact ⟨d,x,distinct (normalized g f (both_parities _ _) (both_parities _ _))⟩
  · rintro ⟨d,x,rfl⟩
    exact ⟨d,_,Nat.mod_lt _ (Nat.two_pow_pos _),scan_front slow k d x⟩

theorem available_valid (hs : Available slow k s) : s.valid := by
  obtain ⟨d,x,rfl⟩ := available_iff.mp hs
  exact (scan_valid slow k x d).2

/-- A calculation on all high parts can consume another bit. -/
theorem available_read (hs : Available slow k s) {b : Nat} (bit : b<2) :
    Available slow k (read slow s b).dest := by
  have v := read_valid slow (available_valid hs) bit
  have vs := available_valid hs
  obtain ⟨d,x,h,w,p,l,f⟩ := hs
  let e := read slow s b
  have ok : Edge.valid ⟨w,p,s⟩ := ⟨l,vs⟩
  refine ⟨d+1,x+2^d*b,?_,w+e.width,p+2^w*e.low,(then_valid ok v).1,?_⟩
  · have := Nat.mul_le_mul_left (2^d) bit
    rw [Nat.mul_succ] at this
    rw [Nat.pow_succ]; omega
  intro u pu
  have g := f (b+2*u) (by omega)
  rw [read_value] at g
  unfold request at *
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,g]
  simp [Edge.value,e,Nat.mul_add,Nat.add_assoc,Nat.pow_add,Nat.mul_assoc]

def spent (slow : Bool) (d h : Nat) := d + if slow then h else 0

theorem clocks (slow : Bool) (d x : Nat) :
    orbit (rule slow) (spent slow d (oddCount d x)) x = walk d x := by
  cases slow with
  | false => simp [spent,rule,walk]
  | true =>
    induction d generalizing x with
    | zero => simp [spent,oddCount,walk,orbit]
    | succ d ih =>
      simp only [spent,ite_true,rule] at *
      rw [oddCount]
      have next : walk (d+1) x=walk d (T x) := rfl
      rw [next,← ih (T x)]
      by_cases e : x%2=0
      · have h : ordinary x=T x := by simp [ordinary,T,e]
        rw [e,Nat.zero_add,Nat.succ_add,orbit,h]
      · have h : ordinary (ordinary x)=T x := by
          have o : (3*x+1)%2=0 := by omega
          simp [ordinary,T,e,o]
        rw [show d+1+(x%2+oddCount d (T x))=d+oddCount d (T x)+1+1 by omega,
          orbit,orbit,h]

theorem low_state (slow : Bool) (x d r : Nat) (p : x<2^d) :
    Available slow (spent slow d (oddCount d x)+r) ⟨r,oddCount d x,walk d x⟩ := by
  refine ⟨d,x,p,0,0,by decide,?_⟩
  intro u _
  have a := walk_lift d x u
  have h := clocks slow d (x+2^d*u)
  rw [a.2,a.1] at h
  unfold request
  rw [orbit_add,h]
  simp [State.value,Nat.add_comm]

end Collatz.Stream
