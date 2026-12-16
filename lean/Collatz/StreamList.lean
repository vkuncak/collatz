import Collatz.StreamStates

/-!
# Which states can occur?

There are two kinds of states (`Stream.Listed`). Before time runs out,
a state is a height with a specified number of rises (`Stream.Initial`).
Afterwards, it is a carry for a multiplier $3^h$. The allowed range
(`Stream.budget`) is $h\le k$ on the shortcut clock. On the ordinary clock
it is $2h\le k+1$, since the last rise may use just one step.
Here we check that the list is closed under both inputs.
-/

namespace Collatz.Stream

def budget (slow : Bool) (k h : Nat) : Prop := if slow then 2*h≤k+1 else h≤k

def Initial (slow : Bool) (k : Nat) (s : State) : Prop :=
  0<s.r ∧ ∃ d x, x<2^d ∧ s.h=oddCount d x ∧ s.c=walk d x ∧
    spent slow d s.h+s.r=k

def Listed (slow : Bool) (k : Nat) (s : State) : Prop :=
  Initial slow k s ∨ (s.r=0 ∧ budget slow k s.h ∧ s.valid)

variable {slow : Bool} {k b : Nat} {s : State}

theorem initial_available (h : Initial slow k s) : Available slow k s := by
  obtain ⟨r,j,c⟩ := s
  obtain ⟨_,d,x,l,e,f,g⟩ := h
  dsimp only at e f g
  subst j c k
  exact low_state _ _ _ _ l

private theorem spent_read {h r d z : Nat} (t : 0<r) (p : h≤d)
    (ck : spent slow d h+r=k) (e : s=⟨r,h,z⟩) (_bit : b<2) :
    let u := 3^h*b+z
    let n := (read slow s b).dest
    n.h=h+u%2 ∧ n.c=T u ∧ budget slow k n.h ∧
      (0<n.r → spent slow (d+1) n.h+n.r=k) := by
  subst s
  cases slow <;> simp [spent] at ck <;>
    simp [read,T,budget,spent,Nat.ne_of_gt t] <;> split <;> simp_all <;> omega

theorem listed_read (h : Listed slow k s) (bit : b<2) :
    Listed slow k (read slow s b).dest := by
  rcases h with h|⟨a,p,v⟩
  · have v := read_valid slow (available_valid (initial_available h)) bit
    obtain ⟨t,d,x,l,c,g,ck⟩ := h
    have le := WordGrowth.split_count d x
    obtain ⟨eh,ec,bud,eq⟩ := spent_read t (by omega) ck (show s=⟨s.r,s.h,s.c⟩ from rfl) bit
    by_cases p : 0<(read slow s b).dest.r
    · refine .inl ⟨p,d+1,x+2^d*b,?_,?_,?_,eq p⟩
      · have := Nat.mul_le_mul_left (2^d) bit
        rw [Nat.mul_succ] at this
        rw [Nat.pow_succ]; omega
      · rw [oddCount_add d 1,(walk_lift _ _ _).1,(walk_lift _ _ _).2,eh,c,g]
        simp [oddCount,Nat.add_comm]
      · rw [show walk (d+1) _ = T (walk d (x+2^d*b)) from orbit_succ T _ _,
          (walk_lift _ _ _).1,ec,c,g,Nat.add_comm (walk d x)]
    · exact .inr ⟨by omega,bud,v.2⟩
  · exact .inr ⟨by simp [read,a],by simpa [read,a] using p,(read_valid slow v bit).2⟩

theorem listed_start (slow : Bool) (k : Nat) : Listed slow k (start k) := by
  cases k with
  | zero => right; simp [start,budget,State.valid]
  | succ k => exact .inl ⟨Nat.succ_pos _,0,0,by decide,rfl,rfl,by simp [spent,start]⟩

theorem available_listed (hs : Available slow k s) : Listed slow k s := by
  obtain ⟨d,x,rfl⟩ := available_iff.mp hs
  clear hs
  induction d with
  | zero => exact listed_start slow k
  | succ d ih => exact listed_read ih (b:=x/2^d%2) (by omega)

end Collatz.Stream
