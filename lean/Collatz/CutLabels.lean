import Collatz.LowStrip

/-!
# How many pairs of starting values?

Write $X$ for the value just after the cut and $Z$ for
the rival start. We do not need either value to run the
comparison. The rival has one extra rise in the aligned
part. Subtract the two path equations and divide by the
smaller power of three. All that remains of the inputs
is the integer
$$
 c=X-3Z=3A(v)-A(u).
$$
It is 2 modulo 3 because the cut follows a rise.

How large can it be? We first give a useful version of
the rise charge. Suppose the multiplier on entering a word
is $Q/P$ and stays at least one throughout. Each rise
of that word adds at most $Q/(3P)$ to the cost measured
at the new start. In particular a word whose prefixes
all have multiplier at least one (`Multiplier.Ballot`)
has cost at most one third the number of rises.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {P Q n x y z : Nat} {p q u v w : Word}

theorem AboveOne.cost (a : AboveOne P Q w) :
    3*P*C w≤Q*3^ones w*ones w := by
  induction w generalizing P Q with
  | nil => simp [C]
  | cons b w ih =>
    rw [above_cons] at a
    have g := ih a.2
    cases b
    · change 3*(2*P)*C w≤Q*3^ones w*ones w at g
      simp only [C,before_fall,Bool.false_eq_true,ite_false,Nat.zero_add]
      rwa [show 3*P*(2*C w)=3*(2*P)*C w by ac_rfl]
    change 3*(2*P)*C w≤3*Q*3^ones w*ones w at g
    have h := Nat.mul_le_mul_right (3^ones w) (Nat.mul_le_mul_left 3 a.1)
    simp only [before_rise,Nat.pow_succ,C,ite_true]
    rw [Nat.mul_add,Nat.mul_succ,show 3*P*(2*C w)=3*(2*P)*C w by ac_rfl,
      show Q*(3^ones w*3)=3*Q*3^ones w by ac_rfl,Nat.add_comm]
    exact Nat.add_le_add g h

theorem Ballot.rise_cost (a : Ballot w) : 3*C w≤3^ones w*ones w := by
  simpa using ((above_ballot _).mpr a).cost

theorem Ballot.after (a : Ballot (p++u)) : AboveOne (2^p.length) (3^ones p) u := by
  rintro q v rfl
  have g := a (p++q) v (List.append_assoc ..).symm
  rwa [List.length_append,ones_append,Nat.pow_add,Nat.pow_add] at g

theorem after_bound (a : Ballot (p++u)) (h : 3^ones p≤3*2^p.length) :
    C u≤3^ones u*ones u := by
  have b := a.after.cost
  have g := Nat.mul_le_mul_right (ones u) (Nat.mul_le_mul_right (3^ones u) h)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans b
    (by rwa [← Nat.mul_assoc])) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))

/-!
# A linear list for each cut

The rival $v$ is ballot, so $3A(v)\le h(v)$.
On our side we enter $u$ with multiplier below three,
so $A(u)\le h(u)$. Since $h(u)+1=h(v)$, both terms
are at most $h(v)$. We can start with all integers of
absolute value at most the length of the suffix and
residue 2 modulo 3. The program can include labels
that no actual pair realizes.
-/

theorem input_diff (a : Line u x y) (b : Line v z y) (l : u.length=v.length)
    (g : ones v=ones u+1) (s : C u≤3^ones u*ones u) (r : Ballot v) :
    (x:Int)-3*z≤ones v ∧ -(ones u:Int)≤(x:Int)-3*z := by
  have h := r.rise_cost
  rw [Line,l] at a
  rw [Line,g,Nat.pow_succ, Nat.mul_assoc (3^ones u) 3] at b
  rw [g,Nat.pow_succ, Nat.mul_right_comm (3^ones u) 3] at h
  have u1 : x≤3*z+ones v := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=ones u) (by decide))
    rw [Nat.mul_add,g]
    omega
  have u2 : 3*z≤x+ones u := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=ones u) (by decide))
    rw [Nat.mul_add]
    omega
  omega

def Label (s : Nat) (c : Int) : Prop := c.natAbs≤s ∧ c%3=2

theorem initial_label (b : ShortRival v (lowWord n++[true]) y)
    (e : lowWord n++[true]=p++u) (l : u.length=v.length) :
    ∃ x z, Line u x y ∧ Line v z y ∧ Label u.length ((x:Int)-3*z) := by
  obtain ⟨f,_,g,r,rfl⟩ := short_cut b e l
  have h : 3^ones (r++[true])≤3*2^(r++[true]).length := by
    have k := (low_strip (r++[true]).length).2.2
    rw [← f] at k
    omega
  have a := (errorWord_spec (n+1)).2
  rw [last_low,e] at a
  have m := after_bound a h
  rw [e] at b
  obtain ⟨⟨_,_,lv,k,z,t,s,_⟩,_⟩ := b
  obtain ⟨x,d,c⟩ := t.split
  have j := ((line_true ..).mp d).1
  have i := input_diff c s l g m lv.ballot
  have uv : ones v≤v.length := List.count_le_length
  exact ⟨x,z,c,s,by unfold Label;omega⟩

end Collatz.Multiplier
