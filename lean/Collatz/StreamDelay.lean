import Collatz.StreamBatch

/-!
# Why the answer cannot start early

On a stream of low bits, no deterministic machine for $T^k$ can
write even one bit before it knows the bit at position $k$ or has
seen the end of the input. Every prefix of width $d\le k$ allows
positive high continuations giving opposite first output digits.
Indeed we can choose complete numbers differing by just $2^k$,
so the answers differ by an odd power of three.

The direct machine reaches this bound. On inputs that continue
past $k$ bits, it forwards one bit per step after the first $k$.
Extra register stages may be useful to shorten a hardware cycle,
but these have their own latency.
-/

namespace Collatz.Fusion

open Collatz.Stream

theorem delayed {d k : Nat} (le : d≤k) (x : Nat) :
    Mixed (request false k d x) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨1,1+2^m,by decide,Nat.add_pos_left (by decide) _,?_⟩
  have e : x+2^d*(1+2^m)=x+2^d*1+2^(d+m) := by
    rw [Nat.mul_add,Nat.pow_add,Nat.add_assoc]
  have l := (walk_lift (d+m) (x+2^d*1) 1).1
  simp only [Nat.mul_one] at l
  simp only [request,e,show rule false=T from rfl,Nat.mul_one]
  unfold walk at l
  rw [l]
  have := WordGrowth.odd_three_pow (oddCount (d+m) (x+2^d))
  omega

theorem no_early {d k w p : Nat} (le : d≤k) {x : Nat} {g : Nat → Nat}
    (works : ∀ u, 0<u → request false k d x u=p+2^w*g u) : w=0 := by
  obtain ⟨u,v,hu,hv,h⟩ := delayed le x
  cases w with
  | zero => rfl
  | succ w =>
    rw [works u hu,works v hv,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at h
    omega

theorem exact_delay (k x d : Nat) :
    (scan false k x d).width=d-k ∧ (scan false k x d).dest.r=k-d := by
  induction d with
  | zero => simp [scan,start]
  | succ d ih =>
    simp only [scan,Edge.thenEdge,Stream.read,ih]
    split
    · simp; omega
    split <;> simp <;> omega

end Collatz.Fusion
