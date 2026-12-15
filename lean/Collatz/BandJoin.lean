import Collatz.BandCover

/-!
# Looking up a whole progression at once

Suppose a group of midpoints has the form
$z=x+Dk$ for $0\le k<n$, with corresponding values
$y+pk$ after 33 steps. The key of $z$ is
$$
             (s+k)\bmod P,\qquad s=xD^{-1}\bmod P
$$
(`Band.aligned`). Thus one consecutive range of
buckets suffices. If the range passes the end,
continue at the beginning. For example modulo 9,
a range starting at 7 of length four visits
$7,8,0,1$.

From any stored key $r$ recover the offset as
$(r+P-s)\bmod P$. There is no ambiguity since
$Dk<L$ gives $k<2^{30}<P$. For an actual missed
start, neither the three-step exit test nor the
backward reconstruction can pass. Its bucket
makes the combined test fail (`Band.join_impossible`).
-/

namespace Collatz.Band

variable {x y p n s k r lo i : Nat} {A : Table}

theorem aligned (x k : Nat) :
    (x+D*k)*unit%P = (x*unit%P+k)%P := by
  rw [Nat.add_mul,Nat.mul_right_comm D,Nat.add_mod,Nat.mul_mod (D*unit),
    show D*unit%P=1 by decide,Nat.one_mul,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_mod_mod]

theorem along (s k : Nat) (l : s<P) (b : k<P) :
    ((s+k)%P+P-s)%P=k := by
  unfold P at *
  omega

theorem blocks (all : range A x y p n s lo i=true) (lo' : lo≤r) (hi : r<lo+i) :
    ∀ v ∈ A.getD (r%bins) [], checkKey x y p n s v = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [range,Bool.and_eq_true,List.all_eq_true] at all
    by_cases b : r=lo+i
    · rw [b]
      exact all.1
    exact ih all.2 (by omega)

theorem join_impossible (m : Hit A (x+D*k)) (b : k<n) (d : Tall 3 (y+p*k)) :
    join A x y p n=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let s := x*unit%P
  have sl : s<P := Nat.mod_lt _ (by decide)
  have kl : k<P := by
    have h := m.2.1.start.2
    unfold D P L at *
    omega
  have lo : s/G ≤ (s+k)/G := Nat.div_le_div_right (by omega)
  have hi : (s+k)/G < s/G+((s+n)/G+1-s/G) := by
    have h : (s+k)/G ≤ (s+n)/G := Nat.div_le_div_right (by omega)
    omega
  have h := blocks (s:=s) (lo:=s/G) (i:=(s+n)/G+1-s/G) (A:=A)
    (x:=x) (y:=y) (p:=p) (n:=n) yes lo hi
  have f := m.2.2.2
  unfold Stored at f
  rw [aligned] at f
  have q : (s+k)%P/G=(s+k)/G%bins := Nat.mod_mul_right_div_self _ G bins
  specialize h ((s+k)%P) (by rw [← q];exact f)
  simp only [checkKey,along s k sl kl,b,↓reduceIte,below_false d,m.2.2.1] at h
  contradiction

end Collatz.Band
