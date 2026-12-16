import Collatz.StreamFirstGap
import Collatz.SyracuseCost
import Collatz.StreamRotation

/-!
# Chapter overview

How small can the backwards graphs from
[Chapter 78](Chapter78.html) be? Even for a single final bit
of information, **does this start reach 1 by the deadline**,
the number of states has to grow exponentially.

At deadline $n\ge 36k$ we will find $2^k$ different low
prefixes of one common length. Each prefix has a matching
high part. Combining them reaches 1 at time $n$. But for
each pair, at least one of the two crossed combinations
cannot have visited 1 by then. Such pairs are called a
**fooling set**. They give a lower bound even for machines
that can guess which path to take (`Basin.Cover`).

The two ingredients are quite different. Working backwards
prescribes the remainder of a height modulo a power of three
(`Basin.realize`). Working forwards shows that certain large
multiples of a power of two are isolated among all starts
meeting a deadline. This argument assumes nothing about
what happens after that deadline.
-/

/-!
# All ternary columns occur

Read $d$ low bits of value $x$. Suppose they give $h$ odd
steps and $c=T^d(x)$. Whatever high digits follow, the
height at time $d$ is $c+3^h q$, with $q$ the unread
integer. We call this arithmetic progression a column.

If $h=0$ the prefix is all zeros and the column consists of
all integers. For $h>0$ the remainder $c$ is below $3^h$
and prime to three. Indeed an odd step ends at $2\bmod 3$
and halving preserves being prime to three.

Conversely **every** such $c$ occurs at **every** depth
$d\ge4h$. Use the [inverse bound](results.html#r-inverse-min)
to reach $c$ with exactly $h$ rises. Add initial halvings to
make the length exactly $d$. Since $3^h x\le2^d c$, this
start actually fits into the $d$ low bits.
-/

namespace Collatz.Basin

open InverseTime

def Column (h c : Nat) := (h=0 ∧ c=0) ∨ (0<h ∧ c<3^h ∧ c%3≠0)

variable {d x h c : Nat}

theorem after_unit (p : x%3≠0) : (T x)%3≠0 := by unfold T;split <;> omega

theorem no_rises (t x : Nat) (z : walk t x%3=0) : oddCount t x=0 ∧ x%3=0 := by
  induction t generalizing x with
  | zero => exact ⟨rfl,z⟩
  | succ t ih =>
    obtain ⟨e,l⟩ := ih (T x) z
    rw [oddCount,e]
    unfold T at l
    split at l <;> omega

theorem column (small : x<2^d) : Column (oddCount d x) (walk d x) := by
  have a : walk d x<3^oddCount d x :=
    Stream.available_valid (Stream.low_state false x d 0 small)
  by_cases z : oddCount d x=0
  · rw [z] at a ⊢
    exact .inl ⟨rfl,by simpa using a⟩
  exact .inr ⟨by omega,a,fun t => z (no_rises _ _ t).1⟩

theorem realize (ok : Column h c) (time : 4*h≤d) :
    ∃ x, x<2^d ∧ oddCount d x=h ∧ walk d x=c := by
  rcases ok with ⟨rfl,rfl⟩|⟨positive,small,unit⟩
  · have e := skip_halves d 0
    simp only [Nat.mul_zero] at e
    exact ⟨0,Nat.two_pow_pos _,e.2,e.1⟩
  obtain ⟨t,l,p⟩ := unit_bound unit positive
  obtain ⟨x,e,r⟩ := p.odd.any.later (show t≤d by omega)
  have b := TwoSided.backward d x
  rw [e,r] at b
  have s := Nat.lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d))
  rw [Nat.mul_comm (2^d)] at s
  exact ⟨x,Nat.lt_of_mul_lt_mul_left s,r,e⟩

theorem all_columns (ok : Column h c) (time : 4*h≤d) :
    ∃ x, x<2^d ∧ ∀ q, walk d (x+2^d*q)=c+3^h*q ∧ oddCount d (x+2^d*q)=h := by
  obtain ⟨x,fit,r,e⟩ := realize ok time
  refine ⟨x,fit,fun q => ?_⟩
  simpa [e,r] using walk_lift d x q

theorem at_level (ok : Column h c) (time : 4*h≤d) {n : Nat} (p : 0<n) :
    ∃ x, x<2^d ∧ sectionAt (Within (d+n)) 2 d x=sectionAt (Within n) 3 h c ∧
        sectionAt (Exact (d+n)) 2 d x=sectionAt (Exact n) 3 h c := by
  obtain ⟨x,fit,e⟩ := all_columns ok time
  refine ⟨x,fit,?_,?_⟩ <;> funext q
  · exact propext ((consume d p _).trans (by rw [(e q).1]; rfl))
  · simp only [sectionAt,Exact,walk,orbit_add]
    rw [show orbit T d (x+2^d*q)=_ from (e q).1]

end Collatz.Basin
