import Collatz.BandJoin

/-!
# Following a progression across an overflow

To obtain the groups, start with all odd midpoints
in the interval. Represent a group of inputs as
$x+d j$ and their current images as $y+p j$.
Split the index $j$ into $2k$ and $2k+1$. In each
part the current parity is fixed. For instance,

$$
                  T(y+2pk)=T(y)+qk .
$$

Here $q=p$ if $y$ is even and $q=3p$ otherwise.
This is an exact calculation before taking the
remainder (`Band.affine`).

Write the result as $f+qk$. We want an unsigned
value in $[H,L)$. The **only** intervals to keep
are $[H,L)$ and $[L+H,2L)$ before reduction because
the input is below $L$. Subtract $L$ in the second
case. Integer division finds the first index at
each cut (`Band.cut_iff`). Reindex each surviving
part starting at zero. These operations preserve
any possible missed start (`Band.branch_complete`).
-/

namespace Collatz.Band

open Wrap

def Complete (A : Table) (i d : Nat) (rest : Test) : Prop :=
  ∀ {x y p n k : Nat}, 0<p → k<n → Hit A (x+d*k) → Tall (i+3) (y+p*k) →
    rest x y d p n=false

variable {A : Table} {rest : Test} {x y d p n k i f v a b q : Nat}

theorem cut_iff (pos : 0<q) : cut v f q ≤ k ↔ v≤f+q*k := by
  rw [cut]
  split
  · rw [Nat.add_comm,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul pos,Nat.mul_comm k]
    omega
  omega

theorem trim (h : Complete A i d rest) (pos : 0<q) (lo : a≤k) (hi : k<b)
    (m : Hit A (x+d*k)) (t : Tall (i+3) (f+q*k-v)) (l : v≤f+q*a) :
    rest (x+d*a) (f+q*a-v) d q (b-a)=false := by
  apply h (k:=k-a) pos (by omega)
  · rwa [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le lo]
  have r : f+q*a+q*(k-a) = f+q*k := by
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le lo]
  rwa [show f+q*a-v+q*(k-a)=f+q*k-v by omega]

theorem affine (y p k : Nat) :
    T (y+2*p*k)=T y+(if y%2=0 then p else 3*p)*k := by
  unfold T
  rw [Nat.mul_assoc]
  by_cases b : y%2=0
  · simp only [b,↓reduceIte]
    split <;> omega
  simp only [b,↓reduceIte,Nat.mul_assoc]
  split <;> omega

theorem branch_complete (h : Complete A i d rest) (pos : 0<p) (b : k<n)
    (m : Hit A (x+d*k)) (t : Tall (i+3+1) (y+2*p*k)) :
    branch rest x y d p n=false := by
  dsimp only [branch]
  have e := affine y p k
  unfold T at e
  generalize (if y%2=0 then y/2 else (3*y+1)/2) = f at e ⊢
  generalize eq : (if y%2=0 then p else 3*p) = q at e ⊢
  have positive : 0<q := by rw [← eq];split <;> omega
  change T (y+2*p*k)=f+q*k at e
  have u := t.next (i:=i+3) (Nat.le_refl _)
  have r : step 64 (y+2*p*k)=(f+q*k)%L := by rw [step,e]
  rw [r] at u
  have s := u.start.1
  by_cases z : f+q*k<L
  · rw [Nat.mod_eq_of_lt z] at u s
    have lo := (cut_iff positive).mpr s
    have hi : k<min n (cut L f q) :=
      Nat.lt_min.mpr ⟨b,Nat.lt_of_not_ge (fun l => Nat.not_le_of_lt z ((cut_iff positive).mp l))⟩
    have ok := Nat.lt_of_le_of_lt lo hi
    have ans := trim h (v:=0) positive lo hi m u (Nat.zero_le _)
    simp only [Nat.sub_zero] at ans
    simp only [ok,↓reduceIte,ans,Bool.false_and]
  have w : f+q*k-L<L := by
    have r' := t.start.2
    rw [← e]
    unfold L at r' ⊢
    unfold T
    split <;> omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt z),Nat.mod_eq_of_lt w] at u s
  have enter := (cut_iff positive).mpr (Nat.le_of_not_lt z)
  have c : min n (cut L f q)<n := by omega
  have lo : cut (L+H) f q ≤ k := (cut_iff positive).mpr (by omega)
  have j : L+H ≤ f+q*cut (L+H) f q := (cut_iff positive).mp (Nat.le_refl _)
  have ans := trim h (v:=L) positive lo b m u (by omega)
  simp only [c,Nat.lt_of_le_of_lt lo b,↓reduceIte,ans,Bool.and_false]

end Collatz.Band
