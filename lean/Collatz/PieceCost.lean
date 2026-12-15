import Collatz.HalfInput

/-!
# Where should we cut a word?

Why four lists? Two lists can have a convenient
product but require too much space. To make the
parts small even when their odd counts differ greatly,
charge **one per rise and two per fall**
(`DropScan.cost`). Thus a word of length $t$ with $h$
rises costs $2t-h$. A word passing the half test satisfies
$$
           2^t<2\cdot3^h,\qquad
           5t<5+8h,\qquad
           8(2t-h)<11t+5.
$$
The middle inequality uses $3^5<2^8$. Set a budget
$Q=\lceil(11t+5)/32\rceil$ (`DropScan.quota`).
The total cost is at most $4Q$.

Read letters up to the first time the running cost
reaches $Q$, or until the word ends (`DropScan.cut`).
The last letter can take us to $Q+1$, never further.
The cut is uniquely specified by this rule
(`DropScan.cut_unique`).
-/

namespace Collatz.DropScan

open ResidueProduct

variable {u v w z : Word} {i h q t n : Nat}

def cost (w : Word) := w.length+(w.length-ones w)

theorem cost_eq (u : Word) : cost u+ones u=2*u.length := by
  have p : ones u≤u.length := List.count_le_length
  unfold cost
  omega

theorem cost_join (u v : Word) : cost (u++v)=cost u+cost v := by
  have h := cost_eq (u++v)
  rw [ones_append,List.length_append] at h
  have := cost_eq u
  have := cost_eq v
  omega

theorem cost_letter (c : Bool) : cost [c]=if c then 1 else 2 := by
  cases c <;> rfl

theorem cost_cons (c : Bool) (w : Word) : cost (c::w)=cost [c]+cost w :=
  cost_join [c] w

theorem line_bound (p : halfLine i h) : 5*i<5+8*h := by
  have l := Nat.pow_lt_pow_left p (by decide : 5≠0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm h 5,Nat.pow_mul 3] at l
  have e := Nat.lt_of_lt_of_le l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by decide : 3^5≤2^8) h))
  rw [← Nat.pow_mul,← Nat.pow_add] at e
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp e
  omega

theorem cost_line (w : Word) (p : passes halfLine 0 0 w) :
    8*cost w<11*w.length+5 := by
  have a := cost_eq w
  rcases Nat.eq_zero_or_pos w.length with e|h
  · omega
  have s := p _ (Nat.le_refl _) h
  rw [List.take_length,Nat.zero_add,Nat.zero_add] at s
  have := line_bound s
  omega

def quota (t : Nat) := (11*t+36)/32

theorem quota_pos (t : Nat) : 0<quota t := by unfold quota;omega

theorem four_quota (p : passes halfLine 0 0 w) : cost w≤4*quota w.length := by
  have := cost_line w p
  unfold quota
  omega

def Early (q : Nat) (w : Word) := ∀ u v : Word, w=u++v → v≠[] → cost u<q

def Cut (q : Nat) (u v : Word) :=
  Early q u ∧ cost u≤q+1 ∧ (v≠[] → q≤cost u)

def cut (q : Nat) : Word → Word × Word
  | [] => ([],[])
  | c::w =>
    if q≤cost [c] then ([c],w)
    else
      let r := cut (q-cost [c]) w
      (c::r.1,r.2)

theorem cut_spec (w : Word) (g : 0<q) :
    (cut q w).1++(cut q w).2=w ∧ Cut q (cut q w).1 (cut q w).2 := by
  induction w generalizing q with
  | nil =>
    simp [cut,Cut,Early,cost]
  | cons c w ih =>
    rw [cut]
    split
    next p =>
      refine ⟨rfl,?_,?_,fun _ => p⟩
      · intro u v eq nv
        change [c]=u++v at eq
        have a := congrArg List.length eq
        have : 0<v.length := List.length_pos_iff.mpr nv
        simp only [List.length_singleton,List.length_append] at a
        have : u=[] := List.length_eq_zero_iff.mp (by omega)
        rw [this];exact g
      · change cost [c]≤q+1
        rw [cost_letter];split <;> omega
    next p =>
      specialize ih (q:=q-cost [c]) (by omega)
      obtain ⟨e,d,l,h⟩ := ih
      dsimp only
      refine ⟨by rw [List.cons_append,e],?_,by rw [cost_cons];omega,?_⟩
      · intro u v eq nv
        rcases List.append_eq_cons_iff.mp eq.symm with a|⟨u,rfl,b⟩
        · rw [a.1];exact g
        have := d u v b nv
        rw [cost_cons]
        omega
      intro nv
      have := h nv
      rw [cost_cons]
      omega

theorem cut_unique (a : Cut q u v) (b : Cut q w z) (e : u++v=w++z) :
    u=w ∧ v=z := by
  rcases List.append_eq_append_iff.mp e with ⟨r,rfl,rfl⟩|⟨r,rfl,rfl⟩
  · by_cases p : r=[]
    · simp [p]
    exact False.elim (Nat.not_lt_of_ge (a.2.2 (by simp [p])) (b.1 u r rfl p))
  by_cases p : r=[]
  · simp [p]
  exact False.elim (Nat.not_lt_of_ge (b.2.2 (by simp [p])) (a.1 w r rfl p))

end Collatz.DropScan
