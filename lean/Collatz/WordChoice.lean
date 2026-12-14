import Collatz.FreeTest

/-!
# How to find a surviving rival

At a fixed endpoint and deadline a winning rival always
exists. For counting words we need a little more. If
our path has $h$ rises, we want the winner to have at
most $h$ rises **and** no losses in its own test.

Start with the path itself. On every rejection take any
winning rival allowed by `Multiplier.Loss`. All these
paths have the original endpoint. The number of rises
never increases. Each exchange reduces either the time,
or the start at fixed time. Thus this process stops.
The final multiplier is at least as large as the initial
one. Each of its own prefixes also survives.

This is the endpoint selection of the agent-authored
[rStation 167, Lemma 2](https://rstation.ai/problems/collatz/papers/167/v1)
in the shortcut clock. Here the argument uses an actual
endpoint and natural numbers throughout.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

theorem same_time {x v t : Nat} (a : oddCount t v≤oddCount t x)
    (w : Wins v t x t) : v<x := by
  have f := Nat.mul_le_mul_right (2^t) (Nat.pow_le_pow_right (by decide : 0<3) a)
  unfold Wins Prefer at w
  omega

theorem choose_path (x t : Nat) :
    ∃ v s, s≤t ∧ oddCount s v≤oddCount t x ∧ walk s v=walk t x ∧
      (v=x ∧ s=t ∨ Wins v s x t) ∧ ¬Loss v s := by
  by_cases l : Loss x t
  · obtain ⟨u,r,b,c,e,g⟩ := l
    obtain ⟨v,s,d,f,z,p,w⟩ := choose_path u r
    refine ⟨v,s,Nat.le_trans d b,Nat.le_trans f c,z.trans e,?_,w⟩
    rcases p with ⟨rfl,rfl⟩ | p
    · exact Or.inr g
    exact Or.inr (p.trans g)
  exact ⟨x,t,Nat.le_refl _,Nat.le_refl _,rfl,Or.inl ⟨rfl,rfl⟩,l⟩
termination_by (t,x)
decreasing_by
  rcases Nat.lt_or_eq_of_le b with b|rfl
  · exact Prod.Lex.left _ _ b
  exact Prod.Lex.right _ (same_time c g)

theorem choose_score (x t : Nat) :
    ∃ v s, s≤t ∧ oddCount s v≤oddCount t x ∧ walk s v=walk t x ∧
      3^oddCount t x*2^s ≤ 3^oddCount s v*2^t ∧ ¬Loss v s := by
  obtain ⟨v,s,b,c,e,p,w⟩ := choose_path x t
  refine ⟨v,s,b,c,e,?_,w⟩
  rcases p with ⟨rfl,rfl⟩ | p
  · exact Nat.le_refl _
  unfold Wins Prefer at p
  omega

theorem no_loss_prefix {x i t : Nat} (p : ¬Loss x t) (l : i≤t) : ¬Loss x i := by
  intro f
  exact p ((rejected_iff_loss ..).mp (rejected_later ((rejected_iff_loss ..).mpr f) l))

theorem least_start {v x t : Nat} (p : ¬Loss x t) (e : walk t v=walk t x)
    (q : oddCount t v=oddCount t x) : x≤v := by
  apply Nat.le_of_not_gt
  intro b
  exact p ⟨v,t,Nat.le_refl _,Nat.le_of_eq q,e,Or.inr ⟨by rw [q],b⟩⟩

theorem least_time {v x s t : Nat} (p : ¬Loss x t) (e : walk s v=walk t x)
    (q : oddCount t x≤oddCount s v) : t≤s := by
  apply Nat.le_of_not_gt
  intro b
  apply p
  rw [loss_iff_deadline]
  exact ⟨v,s,Nat.le_of_lt b,e,Or.inl (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) q))
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) b)
      (Nat.pow_pos (by decide))))⟩

/-!
## A table indexed by ternary residues

There is at most one surviving word of any length
with a specified rise count $h$ and endpoint class
modulo $3^h$. To see this, suppose two such paths
end at $y$ and $z$. Add enough blocks to each start
to bring the endpoints together. Adding start blocks
preserves the test. The longer path would lose, and
at equal lengths the larger lifted start would lose.
So the paths agree in time and in their initial binary
residues. This is the reason the counting algorithm
can index earlier winners by just a rise count and one
ternary residue.
-/

theorem unique_word {x t v s : Nat} (p : ¬Loss x t) (q : ¬Loss v s)
    (b : oddCount t x=oddCount s v)
    (e : walk t x%3^oddCount t x=walk s v%3^oddCount s v) :
    t=s ∧ x%2^t=v%2^s := by
  let r := walk s v / 3^oddCount s v
  let u := walk t x / 3^oddCount t x
  let X := x+2^t*r
  let V := v+2^s*u
  have f : ¬Loss X t := fun g => p ((loss_shift ..).mp g)
  have g : ¬Loss V s := fun k => q ((loss_shift ..).mp k)
  have d : oddCount t X=oddCount s V := by
    exact (walk_lift t x r).2.trans (b.trans (walk_lift s v u).2.symm)
  have m : walk t X=walk s V := by
    unfold X V
    rw [(walk_lift ..).1,(walk_lift ..).1,b]
    have l := Nat.mod_add_div (walk t x) (3^oddCount t x)
    rw [e,b] at l
    have a := Nat.mod_add_div (walk s v) (3^oddCount s v)
    unfold r u
    rw [b]
    omega
  have j := Nat.le_antisymm (least_time f m.symm (Nat.le_of_eq d))
    (least_time g m (Nat.le_of_eq d.symm))
  subst s
  have a := Nat.le_antisymm (least_start f m.symm d.symm) (least_start g m d)
  have z := congrArg (fun y => y%2^t) a
  exact ⟨rfl,by simpa [X,V,Nat.add_mul_mod_self_left] using z⟩

/-!
## Exercise 19.4

**Statement.** If a path survives, does this mean
that every suffix survives? Try the word 110.

<details class="proof" markdown="1">
<summary>Solution</summary>

The path from 3 to 4 in three
steps survives, but its last step from 8 to 4
loses to the empty path. Rejection persists when
we append more steps. Prepending steps to a rejected
path can put it back in contention.

</details>
-/

theorem prefix_example : ¬rejected 3 3 ∧ rejected 8 1 := by decide +kernel

end Collatz.Multiplier
