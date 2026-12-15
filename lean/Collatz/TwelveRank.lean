import Collatz.TwelveHeight

/-!
# How far up must we look for the next missing bit?

Ask for $n\ge2$ positions in $0,\ldots,B$ to stay
zero during arbitrarily large exact gains. We may
even choose a different set of positions each time
(`Twelve.Room`).

**Theorem.** This is possible precisely for
$$
                    B\ge\lfloor25n/2\rfloor
$$
(`Twelve.capacity`). For the upper limit on omissions,
put the positions in increasing order. The second is
at least 25 (`Twelve.second`). Indeed, if it were
smaller, the first would be below 13 by spacing,
and the small traces of [Chapter 62](Chapter62.html)
exclude every such pair. The third is at least
37. Every two places further along the list add
at least 25. This proves the formula by induction.

For equality take the positions $\lfloor25i/2\rfloor$
for $i=1,\ldots,n$. These are exactly the positive
positions with the two permitted residues, up to the
requested limit.

## Exercise 63.1

**Statement.** How many of the low 256 positions
can stay clear for arbitrarily large gains?

<details class="proof" markdown="1">
<summary>Solution</summary>

The indices stop at 255. Position number 20 in the
list is 250, while number 21 is 262. Hence the
answer is 20. At least 236 positions appear for
sufficiently large gains. The proof gives a very
large sufficient gain. The much smaller bound
$2^{128}$ for the low 64 positions uses extra
information from Chapter 62.

</details>

**Open question.** Can we decide whether a 64-bit
machine lap overflows when all 63 usable positions
appear on it? Then there is no missing lower
position at which to begin the smaller search.
-/

namespace Collatz.Twelve

open Digit Wrap Overflow Width ResidueProduct

def Room (B n : Nat) : Prop :=
  ∀ K, ∃ x>0, ∃ t, K*x<walk t x ∧ ∃ f : Nat → Nat,
    (∀ i j, 0<i → i<j → j≤n → f i<f j) ∧ f n≤B ∧
      ∀ i, 0<i → i≤n → ZeroRun (f i) t x

variable {a b B n x t : Nat} {u : Word} {f : Nat → Nat}

theorem second (g : scale u<mult u) (d : a<b) (r : Lap a u) (s : Lap b u) : 25≤b := by
  have v := spacing d g r s
  apply Nat.le_of_not_gt
  intro h
  have q : Common b (fun w => w=b) u := ⟨g,fun _ _ e => e.symm ▸ s⟩
  obtain ⟨x,p,t,w,m⟩ := realize (S:=fun w => w=b) rfl q (2^128)
  have e := Five.small_column p w (by omega : a<16)
    ((m _ (Nat.le_of_lt d)).mpr r) ((m _ (Nat.le_refl _)).mpr s) (by omega)
  unfold Five.selected at e
  omega

theorem rank (l : 2≤n) (g : scale u<mult u) (ord : ∀ i j, 0<i → i<j → j≤n → f i<f j)
    (z : ∀ i, 0<i → i≤n → Lap (f i) u) : 25*n/2≤f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have d := second g (ord 1 2 (by decide) (by decide) l)
      (z _ (by decide) (by omega)) (z _ (by decide) l)
    by_cases t : n=2
    · subst n
      exact d
    by_cases r : n=3
    · subst n
      have w := spacing (ord 2 3 (by decide) (by decide) (by decide))
        g (z _ (by decide) l) (z _ (by decide) (by decide))
      omega
    have q := ih (n-2) (by omega) (by omega)
      (fun i j a b c => ord i j a b (by omega)) (fun i a b => z i a (by omega))
    have v := three g (ord (n-2) (n-1) (by omega) (by omega) (by omega))
      (ord (n-1) n (by omega) (by omega) (by omega))
      (z _ (by omega) (by omega)) (z _ (by omega) (by omega)) (z _ (by omega) (by omega))
    omega

theorem capacity (l : 2≤n) : Room B n ↔ 25*n/2≤B := by
  constructor
  · intro h
    obtain ⟨x,s,t,v,f,o,k,r⟩ := h (3^(2^B))
    have e := Nat.pow_le_pow_right (by decide : 0<3)
      (Nat.pow_le_pow_right (by decide : 0<2) k)
    obtain ⟨u,_,g,z⟩ := extract s (r n (by omega) (by omega))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ e) v)
    refine Nat.le_trans (rank l g o (fun i a b => z _ ?_ (r i a b))) k
    rcases Nat.eq_or_lt_of_le b with rfl|q
    · exact Nat.le_refl _
    exact Nat.le_of_lt (o _ _ a q (Nat.le_refl _))
  intro d K
  obtain ⟨x,s,t,g,h⟩ := every_limit B K
  refine ⟨x,s,t,g,fun i => 25*i/2,fun i j _ q _ => by dsimp;omega,d,?_⟩
  intro i a b
  refine (h (25*i/2) (by omega)).mpr ⟨by omega,?_⟩
  rcases (show 25*i/2 = 25*(i/2) ∨ 25*i/2=25*(i/2)+12 by
    by_cases q : i%2=0 <;> omega) with r|r
  · exact .inl (by rw [r];omega)
  exact .inr (by rw [r];omega)

end Collatz.Twelve
