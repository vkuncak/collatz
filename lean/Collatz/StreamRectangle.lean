import Collatz.StreamSectors

/-!
# A rectangle at a fixed rise count

Take a rule $P(i,h)$ to be checked at every positive time
$i$ with $h$ rises to date. For survival take $2^i<3^h$.
We first impose the rule, then insist that the address
is below $N$ (`Obdd.windowTest`).

Cut after $a$ steps with $b$ left. Group passing prefixes
by $h$. Every passing prefix in a group can be followed
by **every** suffix passing from $(a,h)$. This is a
rectangle. By the [address formula](Chapter50.html), with
$m=2^{a+b}$, its remaining test is
$$
 (p(u)+s(v))\bmod m<N,\qquad
 p(u)=-3^{-h}C(u),\qquad
 s(v)=-2^a 3^{-h-h(v)}C(v) \pmod m .
$$
Here $u$ is the prefix and $v$ the suffix. In particular
the list of suffix keys (`Obdd.rights`) is shared by the
whole group. Two prefixes in the same sector have the
same remaining decision on **every** suffix.
-/

namespace Collatz.Obdd

open DropScan ResidueProduct

def windowTest (P : Nat → Nat → Prop) (t N : Nat) (w : Word) :=
  w.length=t ∧ DropScan.passes P 0 0 w ∧ address w<N

def Differs (F : Word → Prop) (u w : Word) :=
  ∃ v, ¬ (F (u++v) ↔ F (w++v))

def Rows (F : Word → Prop) (a : Nat) (us : List Word) :=
  us.Pairwise (Differs F) ∧ ∀ u∈us, u.length=a ∧ ∃ v, F (u++v)

variable {a b h N : Nat} {u v w : Word} {us : List Word}

theorem Rows.nodup {F : Word → Prop} (r : Rows F a us) : us.Nodup := by
  apply List.Pairwise.imp _ r.1
  rintro u w ⟨v,d⟩ rfl
  exact d Iff.rfl

variable (P : Nat → Nat → Prop) [DecidableRel P]

def rights (a h b : Nat) :=
  (tails P a h b).map (rightTerm (a+b) a h)

def region (a h b N : Nat) (u : Word) :=
  sector (2^(a+b)) N (rights P a h b) (leftTerm (a+b) u)

theorem rectangle (p : u∈heads P a h) :
    windowTest P (a+b) N (u++v) ↔
      v∈tails P a h b ∧ (leftTerm (a+b) u+rightTerm (a+b) a h v)%2^(a+b)<N := by
  obtain ⟨l,o,e⟩ := (head_iff P).mp p
  rw [windowTest,List.length_append,pass_pair,tail_iff,l,o,Nat.zero_add,Nat.zero_add]
  by_cases z : v.length=b
  · simp [z,e,pair_address u v l z o]
  simp [z]

theorem in_group (l : u.length=a) (p : windowTest P (a+b) N (u++v)) :
    u∈heads P a (ones u) ∧ v∈tails P a (ones u) b := by
  have q := ((pass_pair P 0 0 u v).mp p.2.1).1
  have r := (head_iff P).mpr ⟨l,rfl,q⟩
  exact ⟨r,((rectangle P r).mp p).1⟩

theorem same_region (r : N≤2^(a+b)) (p : u∈heads P a h) (q : w∈heads P a h)
    (e : region P a h b N u=region P a h b N w) (v : Word) :
    windowTest P (a+b) N (u++v) ↔ windowTest P (a+b) N (w++v) := by
  rw [rectangle P p,rectangle P q]
  refine and_congr_right fun l => sectors_agree ?_ ?_ ?_ r ?_ e
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact List.mem_map.mpr ⟨v,l,rfl⟩

end Collatz.Obdd
