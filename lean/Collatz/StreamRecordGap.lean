import Collatz.StreamPredecessor

/-!
# Reading a meeting instruction from an edge

Suppose the next winner adds $c+1$ steps and $r+1$
rises. These are the first successful allowances on
the two clocks. The label at the deeper node supplies
the time and source at the base. Its increment on
successive copies is exactly $2^s$, since all the
available rises have been used. The power gap enters
only to guarantee that this particular source is
already smaller on the first positive lift.
-/

namespace Collatz.Credit

open Multiplier

variable {d c r x s v : Nat}

theorem Edge.date (h : Edge d x (d+(c+1)) v)
    (a : oddCount (d+(c+1)) v=oddCount d x+(r+1)) : Calendar (c+1) (r+1) := by
  have b : Visit (walk (d+(c+1)) v) (oddCount (d+(c+1)) v) (d+(c+1)) v :=
    ⟨rfl,rfl,h.2.1⟩
  exact must_fit (h.loss a).1 h.1.1.symm a (Or.inl (h.1.beats b h.2.2.1))

theorem Edge.clocks (h : Edge d x (d+(c+1)) v)
    (a : oddCount (d+(c+1)) v=oddCount d x+(r+1)) :
    NewTrit d r x ∧ NewStep d c x :=
  ⟨h.loss a,((h.date a).same ..).mp (h.loss a)⟩

theorem Edge.instruction (h : Edge d x (d+(c+1)) v)
    (a : oddCount (d+(c+1)) v=oddCount d x+(r+1))
    (gap : PowerGap.Separation) : Ticket d (c+1) (r+1) x (d+(c+1)) v := by
  have b : Visit (walk (d+(c+1)) v) (oddCount (d+(c+1)) v) (d+(c+1)) v :=
    ⟨rfl,rfl,h.2.1⟩
  have w : Wins v (d+(c+1)) x d := Or.inl (h.1.beats b h.2.2.1)
  refine ⟨Nat.le_refl _,Nat.le_of_eq a,h.1.1.symm,w,?_⟩
  rcases (increment_order (Nat.le_of_eq a)).mp w with p|p
  · have g := margin gap p
    change d<3*(stride d (r+1)-shift d (r+1) x (d+(c+1)) v) at g
    have := base_cost (fun i l => no_loss_prefix h.1.2.2 (Nat.le_of_lt l)) h.1.1.symm w
    omega
  omega

theorem Edge.source (h : Edge d x s v)
    (a : oddCount s v=oddCount d x+(r+1)) :
    x<stride d (r+1) ↔ v<2^s := by
  constructor
  · intro b
    have e := block_ceiling b
    rw [← Nat.pow_add,h.1.1,← a] at e
    exact Visit.small (y:=walk s v) ⟨rfl,rfl,h.2.1⟩ e
  intro b
  have g := block_ceiling (t:=s) (n:=1) (x:=v) (by simpa)
  rw [Nat.mul_one,a,Nat.pow_add] at g
  have e := TwoSided.backward d x
  rw [h.1.1] at e
  have z := Nat.lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos d))
  rw [Nat.mul_left_comm (2^d)] at z
  exact Nat.lt_of_mul_lt_mul_left z

def Change (d r x : Nat) := x<stride d (r+1) ∧ NewTrit d r x

theorem Change.child (p : Change d r x) :
    ∃ c v, Calendar (c+1) (r+1) ∧ Edge d x (d+(c+1)) v ∧
      oddCount (d+(c+1)) v=oddCount d x+(r+1) ∧ v<2^(d+(c+1)) := by
  obtain ⟨c,v,g,f⟩ := p.2.pick
  have h := edge_of_change p.2 f
  exact ⟨c,v,g,h,f.2.1,(h.source f.2.1).mp p.1⟩

theorem Edge.cell (h : Edge d x s v) (b : v<2^s) :
    ∃ r, Change d r x ∧ oddCount s v=oddCount d x+(r+1) := by
  have := h.2.2.1
  have a : oddCount s v=oddCount d x+((oddCount s v-oddCount d x-1)+1) := by omega
  exact ⟨_,⟨(h.source a).mpr b,h.loss a⟩,a⟩

end Collatz.Credit
