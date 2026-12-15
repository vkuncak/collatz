import Collatz.PairOffset

/-!
# Look at a whole block of agreeing steps

At a first loss align a beating rival with the equally
long suffix of our word. The two paths reach the same
endpoint and meet only there (`Multiplier.Encounter`).
[Chapter 19](Chapter19.html) describes a position by a
triple. Let $a,b$ be the remaining numbers of rises and
let $c=C(v)-C(u)$ (`Multiplier.offset`) for the remaining
words $u,v$. At current inputs $x,z$,
$$
             c=3^a x-3^b z .
$$
The next bits disagree exactly when $c$ is odd. Our
bit therefore determines the rival bit. We will need
to count long stretches where they agree.

Suppose the two paths use the same block $U$ of $B$
bits with $H$ rises. The remaining words **after** that
block are $p,q$. Write $a',b',c'$ for the triple there.
By concatenating the two affine equations we get
$$
 c=2^B c'+(3^{b'}-3^{a'})C(U).
$$
If $a=b$ the second term vanishes. The change in the
triple is then independent of the order inside the block.
In fact equal counts and $2^B\mid c$ force agreement for
the next $B$ steps, since the two inputs agree modulo
$2^B$. This allows a comparison to skip an entire block
without learning the order of its bits.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {u v p q p' q' : Word} {a b h d : Nat} {z : Int}

theorem common_offset (u p q : Word) :
    offset (u++p) (u++q) =
      2^u.length*offset p q + (3^ones q-3^ones p : Int)*C u := by
  simp only [offset,C_append,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  grind

theorem skip_offset (u : Word) (e : ones p=ones q) :
    offset (u++p) (u++q)=2^u.length*offset p q := by
  rw [common_offset,e,Int.sub_self,Int.zero_mul,Int.add_zero]

theorem forced_agreement (l : u.length=v.length)
    (e : ones (u++p)=ones (v++q)) (g : (2:Int)^u.length∣offset (u++p) (v++q)) :
    u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons i u ih =>
    cases v with
    | nil => simp at l
    | cons j v =>
      simp only [List.length_cons,Nat.succ.injEq] at l g
      rw [Int.pow_succ'] at g
      have w := Int.dvd_trans (Int.dvd_mul_right ..) g
      have a := (offset_even i j (u++p) (v++q)).mp (Int.dvd_iff_emod_eq_zero.mp w)
      subst j
      have d : ones (u++p)=ones (v++q) := by
        change ones ([i]++(u++p))=ones ([i]++(v++q)) at e
        rwa [ones_append [i],ones_append [i],Nat.add_left_cancel_iff] at e
      change 2*(2:Int)^u.length ∣ offset ([i]++(u++p)) ([i]++(v++q)) at g
      rw [skip_offset [i] d,show [i].length=1 from rfl,Int.pow_one] at g
      rw [ih l d (Int.dvd_of_mul_dvd_mul_left (by decide) g)]

/-!
# When the counts differ, work backwards

Suppose $a'\ne b'$. Use the **exit** triple to constrain
the possible common blocks. At the entrance the offset
must be divisible by $3^{\min(a',b')+H}$. Divide by
$3^{\min(a',b')}$ and reduce modulo $3^H$. Up to sign
the coefficient of $C(U)$ is now $3^d-1$ with
$d=|a'-b'|>0$. It is invertible modulo $3^H$.

Here is a short proof of cancellation. If $z$ is
congruent to $3^dz$, it is also congruent to
$3^{dH}z$, hence to zero. Taking $z$ to be the
difference of two proposed constants recovers
$C(U)$ modulo $3^H$. Its tag (`Multiplier.tag`)
supplies the quotient, so we can recover the
entire block. This is useful when the tag has
many fewer bits than the block.
-/

theorem cancel_three_gap (p : 0<d) (g : (3:Int)^h∣(3^d-1)*z) : (3:Int)^h∣z := by
  have f (i : Nat) : (3:Int)^h ∣ 3^(d*i)*z-z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,Int.pow_add]
      have r := Int.dvd_add (show (3:Int)^h ∣ 3^(d*i)*((3^d-1)*z) from Int.dvd_mul_of_dvd_right g) ih
      exact (show 3^(d*i)*(3^d:Int)*z-z=3^(d*i)*((3^d-1)*z)+(3^(d*i)*z-z)
        by grind) ▸ r
  have l := Nat.le_mul_of_pos_left h p
  have u : (3:Int)^h∣3^(d*h)*z := by
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
    rw [e,Int.pow_add]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_right ..)
  have r := Int.dvd_sub u (f h)
  rw [show (3:Int)^(d*h)*z-(3^(d*h)*z-z)=z by omega] at r
  exact r

theorem offset_cancel_lt (p : a<b)
    (g : (3:Int)^(a+h)∣(3^b-3^a)*z) : (3:Int)^h∣z := by
  have e : (3:Int)^b-3^a=3^a*(3^(b-a)-1) := by
    rw [Int.mul_sub,Int.mul_one,← Int.pow_add,Nat.add_sub_of_le (Nat.le_of_lt p)]
  rw [e,Int.pow_add,Int.mul_assoc] at g
  exact cancel_three_gap (by omega : 0<b-a)
    (Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide)) g)

theorem offset_cancel (e : a≠b)
    (g : (3:Int)^(min a b+h)∣(3^b-3^a)*z) : (3:Int)^h∣z := by
  rcases Nat.lt_or_gt_of_ne e with v|v
  · rw [Nat.min_eq_left (Nat.le_of_lt v)] at g
    exact offset_cancel_lt v g
  rw [Nat.min_eq_right (Nat.le_of_lt v)] at g
  apply offset_cancel_lt v
  rw [← Int.neg_sub (3^b:Int),Int.neg_mul]
  exact Int.dvd_neg.mpr g

theorem common_divides (g : Encounter (u++p) (u++q)) :
    (3:Int)^(min (ones p) (ones q)+ones u) ∣
      2^u.length*offset p q+(3^ones q-3^ones p)*C u := by
  rw [← common_offset]
  apply Int.natAbs_dvd_natAbs.mp
  have d := g.divides
  have e : min (ones (u++p)) (ones (u++q))=min (ones p) (ones q)+ones u := by
    rw [ones_append u p,ones_append u q];omega
  rw [e] at d
  simpa using d

theorem block_mod (g : Encounter (u++p) (u++q)) (j : Encounter (v++p') (v++q'))
    (l : u.length=v.length) (m : ones u=ones v)
    (r : ones p≠ones q) (a : ones p=ones p') (b : ones q=ones q')
    (c : offset p q=offset p' q') :
    C u%3^ones u=C v%3^ones v := by
  have f := common_divides j
  rw [← l,← m,← a,← b,← c] at f
  have h := Int.dvd_sub (common_divides g) f
  rw [Int.add_sub_add_left,← Int.mul_sub] at h
  have k := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp (offset_cancel r h))
  rw [← m]
  have t : (↑(C u%3^ones u):Int)=↑(C v%3^ones u) := by
    simpa only [Int.natCast_emod,Int.natCast_pow,show ((3:Nat):Int)=3 from rfl] using k
  omega

theorem recover_block (g : Encounter (u++p) (u++q)) (j : Encounter (v++p') (v++q'))
    (l : u.length=v.length) (m : ones u=ones v)
    (r : ones p≠ones q) (a : ones p=ones p') (b : ones q=ones q')
    (c : offset p q=offset p' q') (d : tag u=tag v) : u=v := by
  have f := block_mod g j l m r a b c
  apply C_inj l m
  have t := Nat.mod_add_div (C u) (3^ones u)
  unfold tag at d
  rw [f,d,m] at t
  exact t.symm.trans (Nat.mod_add_div ..)

/-!
## Exercise 31.1

**Statement.** Why do we distinguish equal from unequal
remaining counts in the backwards argument?

<details class="proof" markdown="1">
<summary>Solution</summary>

For equal counts, $3^{b'}-3^{a'}=0$ and the offset
equation contains no information about $C(U)$. For
unequal counts the smaller power of three factors out
and the remaining factor is a unit modulo every power
of three. This gives a constraint on a block in the
second case and lets us ignore its order in the first.
</details>
-/

end Collatz.Multiplier
