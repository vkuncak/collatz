import Collatz.StreamRowCount

/-!
# Paying for all the groups together

For a list of $d$ natural numbers $x_i$ the square of the
sum is at most $d$ times the sum of the squares. This is
Cauchy–Schwarz with the all-ones vector. Here is a proof
without division. Use $2uv\le u^2+v^2$ with $u=\sum x_i$
and $v=d x_i$, then sum and cancel.
-/

namespace Collatz.Obdd

theorem twice_le (u v : Nat) : 2*u*v≤u*u+v*v := by
  have h (x y : Nat) (l : x≤y) : 2*x*y≤x*x+y*y := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm a x, Nat.mul_assoc]
    omega
  rcases Nat.le_total u v with l|l
  · exact h u v l
  rw [Nat.mul_right_comm,Nat.add_comm]
  exact h v u l

theorem sum_twice_le (u d : Nat) (xs : List Nat) :
    2*u*d*xs.sum≤xs.length*(u*u)+d*d*(xs.map (fun x => x*x)).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have p := twice_le u (d*y)
    rw [← Nat.mul_assoc,show d*y*(d*y)=d*d*(y*y) from by ac_rfl] at p
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul ys.length,Nat.mul_add,
      Nat.mul_add (d*d)]
    omega

theorem list_cauchy (xs : List Nat) :
    xs.sum*xs.sum≤xs.length*(xs.map (fun x => x*x)).sum := by
  by_cases b : xs=[]
  · simp [b]
  have e := sum_twice_le xs.sum xs.length xs
  rw [show 2*xs.sum*xs.length*xs.sum=2*(xs.length*(xs.sum*xs.sum)) from by ac_rfl,
    Nat.mul_assoc xs.length xs.length] at e
  exact Nat.le_of_mul_le_mul_left (by omega : xs.length*(xs.sum*xs.sum)≤_)
    (List.length_pos_iff.mpr b)

end Collatz.Obdd
