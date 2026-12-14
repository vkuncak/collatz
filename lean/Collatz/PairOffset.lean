import Collatz.NewRival

/-!
# Three numbers for a meeting

Let $u,v$ be equal-length words taking $U,V$ to
the same endpoint. Keep their rise counts $a,b$
and one signed integer $c$ (`Multiplier.offset`).
Subtract the affine equations to obtain
$$
 c=C(v)-C(u)=3^a U-3^b V .
$$
In particular $3^{\min(a,b)}$ divides $c$.
For equal rise counts, two paths that meet for the
first time at a positive clock must have $|c|\ge 3^a$.

We now remove one input from each path. What can we
know about the next pair of parities **before** looking
at those inputs? Since both coefficients are odd, the
parities differ precisely when $c$ is odd.
-/

namespace Collatz.Multiplier

open ResidueProduct Neighbors

def offset (u v : Word) : Int := (C v : Int)-C u

theorem Encounter.tail {u v : Word} {i j : Bool}
    (p : Encounter (i::u) (j::v)) : Encounter u v := by
  obtain ⟨l,⟨x,y,z,s,t⟩,g⟩ := p
  change Line ([i]++u) x z at s
  change Line ([j]++v) y z at t
  obtain ⟨a,_,h⟩ := s.split
  obtain ⟨b,_,e⟩ := t.split
  simp only [List.length_cons,Nat.succ.injEq] at l
  refine ⟨l,⟨a,b,z,h,e⟩,?_⟩
  rcases u with _|⟨i,u⟩
  · exact Or.inl rfl
  cases v
  · simp at l
  exact Or.inr (by simpa using g)

theorem Encounter.affine {u v : Word} (p : Encounter u v) :
    ∃ x y : Nat, offset u v=(3:Int)^ones u*x-3^ones v*y := by
  obtain ⟨l,⟨x,y,_,s,t⟩,_⟩ := p
  refine ⟨x,y,?_⟩
  rw [Line,l,t] at s
  unfold offset
  simp only [← show ((3:Nat):Int)=3 by rfl,← Int.natCast_pow,← Int.natCast_mul]
  omega

theorem Encounter.divides {u v : Word} (p : Encounter u v) :
    3^min (ones u) (ones v) ∣ (offset u v).natAbs := by
  obtain ⟨x,y,e⟩ := p.affine
  have divides {m n : Nat} (a : m≤n) : (3:Int)^m ∣ (3:Int)^n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    exact ⟨3^k,Int.pow_add ..⟩
  have d : (3:Int)^min (ones u) (ones v) ∣ offset u v := by
    rw [e]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left (divides (Nat.min_le_left ..)))
      (Int.dvd_mul_of_dvd_left (divides (Nat.min_le_right ..)))
  simpa using Int.natAbs_dvd_natAbs.mpr d

theorem Encounter.separation {u v : Word} (p : Encounter u v)
    (h : u≠[]) (e : ones u=ones v) : 3^ones u≤(offset u v).natAbs := by
  have d := p.divides
  rw [← e,Nat.min_self] at d
  apply Nat.le_of_dvd _ d
  apply Int.natAbs_pos.mpr
  intro g
  have b : C u=C v := by unfold offset at g;omega
  exact (p.2.2.resolve_left h) (congrArg _ (C_inj p.1 e b))

theorem offset_cons (i j : Bool) (u v : Word) :
    2*offset u v=offset (i::u) (j::v) +
      (if i then (3:Int)^ones u else 0) - (if j then (3:Int)^ones v else 0) := by
  cases i <;> cases j <;> simp [offset,C] <;> omega

theorem offset_even (i j : Bool) (u v : Word) :
    offset (i::u) (j::v)%2=0 ↔ i=j := by
  have f (t : Nat) : (3:Int)^t%2=1 := by
    induction t with
    | zero => decide
    | succ t ih => rw [Int.pow_succ];omega
  have a := f (ones u)
  have b := f (ones v)
  have d := offset_cons i j u v
  cases i <;> cases j <;> simp at d ⊢ <;> omega

/-!
## How many different offsets?

Recall that the winning path saves $d$ steps. We have
$w=Pu$, $|P|=d$, $|u|=|v|$. Assume the original word
$w$ passes the ballot test. Then $C(w)\le n3^{h(w)}$
by the preceding exercise. Since $v$ is at least as
good, $3^{h(w)}\le 2^d3^b$. Also $2^d C(u)\le C(w)$.
Consequently $C(u)$ and $C(v)$ are each at most $n3^b$.

Thus $c/3^{\min(a,b)}$ is an integer between $-n3^d$
and $n3^d$, because $b\le a+d$. At fixed $d$ there
are only linearly many choices for this integer, even
when $a$ and $b$ are very large.
-/

theorem Outruns.cap {p u v : Word} {y : Nat}
    (b : Outruns v (p++u) y) (l : u.length=v.length)
    (e : Ballot (p++u)) : (offset u v).natAbs≤(p++u).length*3^ones v := by
  have h := b.score
  rw [List.length_append,l,Nat.pow_add,← Nat.mul_assoc] at h
  have f := Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos _)
  have g := b.2.2.1.ballot.correction
  have z := Nat.le_trans g (Nat.mul_le_mul_right _ b.1)
  have a : C u≤(p++u).length*3^ones v := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos p.length)
    calc
      2^p.length*C u ≤ C (p++u) := by rw [C_append];omega
      _ ≤ (p++u).length*3^ones (p++u) := e.correction
      _ ≤ (p++u).length*(3^ones v*2^p.length) := Nat.mul_le_mul_left _ f
      _ = _ := by ac_rfl
  unfold offset
  omega

theorem Outruns.codes {p u v : Word} {y : Nat}
    (b : Outruns v (p++u) y) (m : Encounter u v)
    (e : Ballot (p++u)) :
    ∃ c : Int, c.natAbs≤(p++u).length*3^p.length ∧
      offset u v=3^min (ones u) (ones v)*c := by
  let k := min (ones u) (ones v)
  have f : (3:Int)^k ∣ offset u v :=
    Int.natAbs_dvd_natAbs.mp (by simpa [k] using m.divides)
  obtain ⟨c,d⟩ := f
  refine ⟨c,?_,d⟩
  have a := b.cap m.1 e
  rw [d,Int.natAbs_mul,Int.natAbs_pow,show (3:Int).natAbs=3 by rfl] at a
  have g := (b.gap m.1).2
  have n : ones v ≤ k+p.length := by unfold k;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (by decide : 0<3))
  refine Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0<3) n)) ?_)
  rw [Nat.pow_add,Nat.mul_left_comm]; exact Nat.le_refl _

/-!
## Exercise 19.8

**Statement.** Consider the earlier race from 15 and 7.
Delete the first rise of the longer path. Compute the
initial triple $(a,b,c)$ of the two five-step paths.
Which parity pairs are possible on their first step?

<details class="proof" markdown="1">
<summary>Solution</summary>

The aligned starts are 23 and 7 and their words are
11100 and 11101. We have $a=3$, $b=4$ and
$c=27\cdot23-81\cdot7=54$. The even offset forces
agreement. The test permits 00 or 11. Both inputs are
odd in this example.

</details>
-/

theorem aligned_example :
    let u := [true,true,true,false,false]
    let v := [true,true,true,false,true]
    Line u 23 20 ∧ Line v 7 20 ∧ ones u=3 ∧ ones v=4 ∧ offset u v=54 := by
  unfold Line
  decide +kernel

/-!
## How a local test gives an exponential bound

Write $p$ for the chance of a rise and $q=1-p$.
Give two words the geometric mean of their probabilities.
If their next parities must differ, the two possible
pairs cost $\sqrt{pq}$ each. The total $2\sqrt{pq}$ is
strictly less than one for biased bits. When they must
agree, the total is $p+q=1$. How do we obtain a loss
in that case too?

Keep the normalized coordinates
$$
 X=\frac{c}{3^a+3^b},\qquad
 D=\frac{3^a-3^b}{3^a+3^b}.
$$
Here $D$ measures the imbalance of the **remaining**
counts. A match leaves it unchanged. Two falls send
$X$ to $X/2$. Two rises send $X+D$ to $3(X+D)/2$.
When $p>\log_3 2$ the typical multiplicative change
favors growth. The [Mathlib argument](results.html#r-pair-barrier)
makes a large $|X|$ cheap by weighting it with a small
negative power.

For small $|X|$ one can force growth in a bounded
number of matches. If the counts agree, we have
$|X|\ge1/2$ until the meeting, so prescribe rises.
If the counts differ, then $|D|\ge1/2$. First prescribe
falls until $|X|\le1/4$, then rises. A prescribed
match that is impossible already costs some of the
available mass. The proof converts this finite plan
into a weight decreasing on average at each step.

**Theorem.** For any fixed triple $(a,b,c)$, the sum
of geometric means over pairs meeting for the first
time after $s$ aligned steps is at most $2\rho^s$,
where $\rho<1$ depends only on $p>\log_3 2$.
The precise statement is [here](results.html#r-first-meet-exp).

The [application](results.html#r-late-loss) splits the
possible rivals into two groups. For small time savings
there are few enough triples to use this theorem.
For large savings the earlier count by discarded
prefixes suffices. Together the two estimates control
the error made in stopping the word test early.
-/

end Collatz.Multiplier
