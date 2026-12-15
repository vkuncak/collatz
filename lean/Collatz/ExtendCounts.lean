import Collatz.WaitCount
import Collatz.AboveBand

/-!
# Prescribe the next rises and falls

To see whether the score can fail, we need real
integers with specified parity words. Starting with
$x$ modulo $2^d$, consider $v=x+2^d m$
(`DropScan.Lifted`). At each new bit, the two
choices give opposite parities at the next step.
Thus we can prescribe $h$ rises followed by falls
and start as high as we please (`DropScan.extend`).

If at time $i$ the multiplier is below one, each
such start $v>3^i$ has actually dropped by that time.
Indeed [the word bound](results.html#r-fall-envelope)
gives
$$2^i(T^i v+1)\le 3^{h_i}v+3^i.$$
The contracting multiplier has an integer
numerator at least one below the denominator.
The spare copy of $v$ absorbs the whole correction.
-/

namespace Collatz.DropScan

open WordGrowth WordComparison BandRecord Modification

variable {x v i d h t n B k : Nat}

def Lifted (d x v : Nat) := ∃ m, v=x+2^d*m

theorem Lifted.counts (u : Lifted d x v) (e : i≤d) : oddCount i v = oddCount i x := by
  obtain ⟨m,rfl⟩ := u
  have z := (walk_lift i x (2^(d-i)*m)).2
  rwa [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le e] at z

theorem Lifted.trans (u : Lifted d x v) (l : d≤t) (m : Nat) :
    Lifted d x (v+2^t*m) := by
  obtain ⟨a,rfl⟩ := u
  exact ⟨a+2^(t-d)*m,by rw [Nat.mul_add,← Nat.mul_assoc (2^d),← Nat.pow_add,
    Nat.add_sub_of_le l,Nat.add_assoc]⟩

theorem extend (d x n h B : Nat) : ∃ v, B≤v ∧ Lifted d x v ∧
    ∀ i≤n, oddCount (d+i) v=oddCount d x+min i h := by
  induction n with
  | zero =>
    refine ⟨x+2^d*B,?_,⟨B,rfl⟩,?_⟩
    · have := Nat.le_mul_of_pos_left B (Nat.two_pow_pos d)
      omega
    intro i l
    simpa [show i=0 by omega] using (walk_lift d x B).2
  | succ n ih =>
    obtain ⟨v,a,r,e⟩ := ih
    have c := e n (Nat.le_refl _)
    obtain ⟨u,w⟩ := binary_lifts (d+n) v
    by_cases p : oddCount (d+n+1) v=oddCount d x+min (n+1) h
    · refine ⟨v,a,r,?_⟩
      intro i l
      by_cases z : i=n+1
      · rwa [z,← Nat.add_assoc]
      exact e i (by omega)
    refine ⟨v+2^(d+n),Nat.le_trans a (Nat.le_add_right ..),by simpa using r.trans (show d≤d+n by omega) 1,?_⟩
    intro i l
    by_cases z : i=n+1
    · rw [z,← Nat.add_assoc,w]
      omega
    rw [Nat.add_comm v,lift_counts v (by omega),e i (by omega)]

theorem large_drop (s : 3^i<x) (c : 3^oddCount i x<2^i) : walk i x<x := by
  have a := envelope i x
  rw [Nat.mul_add] at a
  have b : 3^oddCount i x*2^falls i x≤3^i := by
    simpa only [← Nat.pow_add,split_count] using Nat.mul_le_mul_left (3^oddCount i x)
      (Nat.pow_le_pow_left (by decide : 2≤3) (falls i x))
  have f := Nat.mul_le_mul_right x c
  rw [Nat.succ_mul] at f
  apply Nat.lt_of_mul_lt_mul_left _ (a:=2^i)
  rw [Nat.mul_add,Nat.mul_one] at a
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) a)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt b s) _) f)

theorem high_word (t h : Nat) (B : Nat) : ∃ x, B≤x ∧ ∀ i≤t, oddCount i x=min i h := by
  obtain ⟨v,a,_,p⟩ := extend 0 0 t h B
  exact ⟨v,a,fun i l => by simpa [oddCount] using p i l⟩

end Collatz.DropScan
