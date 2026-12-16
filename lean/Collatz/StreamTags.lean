import Collatz.StreamApply
import Collatz.RecordCount

/-!
# How many bits must a streaming decision keep?

We can prove a lower bound even for a machine equipped with
a free external clock. At a chosen depth $d$ different prefixes
may have the same stored code only if their answers agree on
every unread suffix. This is the only requirement we impose
on a code (see `Survival.Faithful` below).

Consider surviving prefixes $x<2^d$ with $h$ rises and
$3^h<2^k$. They still have a decision to make. The code
determines the low $s-d$ bits of the carry $c=T^d(x)$.
How many prefixes can share a code?

* The full carry is below $3^h$. It takes at most
  $\lceil 3^h/2^{s-d}\rceil$ choices for the high part.
* For one full carry the
  [overshoot estimate](Chapter74.html) puts every possible
  $x$ in an interval of length $h/3$.
* If $d\ge2$, the first two steps have to be rises.
  Thus $x$ ends in the binary digits $11$. The quotient
  $\lfloor x/4\rfloor$ has at most $1+\lfloor h/12\rfloor$
  consecutive possibilities. Its residue modulo that number
  identifies the correct one.

The two pieces of extra information are the tag (`Survival.tag`).
If we can recover the original prefix from the code and the
tag, the number of possible codes times the number of tags
must be at least the number of prefixes.
-/

namespace Collatz.Survival

open Coverage BandRecord WordGrowth

def Faithful (k d : Nat) (code : Nat → Nat) : Prop :=
  ∀ x, x<2^d → ∀ y, y<2^d → code x=code y →
    ∀ u, u<2^(k-d) → (query k d x u ↔ query k d y u)

def lifts (s d h : Nat) := (3^h-1)/2^(s-d)+1

def slots (h : Nat) := h/12+1

def tag (s d h x : Nat) := (walk d x/2^(s-d), x/4%slots h)

variable {k H d s h x y m a b : Nat}

theorem last_two (l : 2≤d) (g : Growing d x) : x%4=3 := by
  have first := g 1 (by omega) (by decide)
  have second := g 2 l (by decide)
  change 2<3^(x%2+0) at first
  change 4<3^(x%2+(T x%2+0)) at second
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [e] at first; contradiction
  rcases Nat.mod_two_eq_zero_or_one (T x) with f|f
  · rw [e,f] at second; contradiction
  unfold T at f
  split at f <;> omega

theorem nearby (g : Growing d x) (a : oddCount d x=h) (b : oddCount d y=h)
    (same : walk d x=walk d y) : 3*y≤3*x+h := by
  have p := Overshoot.correction (x:=x) (i:=d) (fun j l =>
    Nat.le_of_not_gt (fun q => (Coverage.growing.mp g) ⟨j,by omega,q⟩))
  have q := TwoSided.backward d y
  rw [a,same] at p
  rw [b] at q
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=h))
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left 3 q) (by rwa [Nat.mul_left_comm 3])

theorem same_mod (e : a%m=b%m) (lt : b<a+m) : b≤a := by
  have u := Nat.mod_add_div a m
  have v := Nat.mod_add_div b m
  by_cases le : b/m≤a/m
  · have := Nat.mul_le_mul_left m le; omega
  · have f := Nat.mul_le_mul_left m (show a/m+1≤b/m by omega)
    rw [Nat.mul_add,Nat.mul_one] at f; omega

theorem tag_range (small : x<2^d) (a : oddCount d x=h) (s : Nat) :
    (tag s d h x).1<lifts s d h ∧ (tag s d h x).2<slots h := by
  have below : walk d x<3^oddCount d x := Stream.available_valid (Stream.low_state false x d 0 small)
  rw [a] at below
  exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem recover (l : 2≤d) (gx : Growing d x) (gy : Growing d y)
    (a : oddCount d x=h) (b : oddCount d y=h)
    (low : walk d x%2^(s-d)=walk d y%2^(s-d)) (t : tag s d h x=tag s d h y) : x=y := by
  obtain ⟨high,part⟩ := Prod.mk.inj t
  have e : walk d x=walk d y := by
    have u := Nat.mod_add_div (walk d x) (2^(s-d))
    rwa [low,high,Nat.mod_add_div,eq_comm] at u
  have r := last_two l gx
  have u := last_two l gy
  have f := nearby gx a b e
  have g := nearby gy b a e.symm
  have v := same_mod part (by unfold slots;omega)
  have w := same_mod part.symm (by unfold slots;omega)
  omega

end Collatz.Survival
