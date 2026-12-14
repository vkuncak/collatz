import Collatz.FirstBand

/-!
# Chapter overview

Suppose two shortcut paths arrive at the same number.
For example, $T^6(15)=T^5(7)=20$ (`walk`). Such a
meeting (`FirstRows.Meet`) allows unequal times. [Chapter 18](Chapter18.html)
asked for the shortest time with a fixed number of rises.
Now let **both counts vary**. We compare the multipliers
$$
  q(x,t)=\frac{3^{h_t(x)}}{2^t},
$$
where $h_t(x)$ is the number of odd inputs in the first
$t$ steps (`oddCount`). This is the slope of the affine
formula for the path. It leaves out the additive terms.

**Main result.** If a trajectory escapes to infinity,
among all starts whose paths meet it there is a unique
start with the following property (`Multiplier.Best`).
At every meeting with a different start it
has the larger multiplier, or ties and is the smaller
start. The comparison permits arbitrarily long paths on both sides.

Conversely a start with this property must escape.
There is also a version in which every finite prefix
can be checked by a finite calculation. This chapter
concerns escape. It leaves the possibility of nontrivial
cycles as a separate question.

**Prior work.** The comparison comes from
[Alhawarat and Schimmelpfennig, §4 and Proposition 6.8](https://doi.org/10.5281/zenodo.24998185).
They minimize a charge built from a convergent product
along the odd trajectory. Here we give a finite comparison
proof on shortcut paths, resolve possible ties and derive
a test on binary words. See the [literature discussion](related-work.html#lit-inverse)
for the precise overlap.
-/

/-!
# Comparing paths at a meeting

We start with the algebra. Keep all comparisons in
the natural numbers by multiplying out the denominators.
`Multiplier.Prefer` compares two integer scores, breaking
ties by the smaller initial value. `Multiplier.Wins`
applies it to the two slopes. For example, 2 reaches
1 in one step and 1 reaches 1 in two steps. The scores
are $1/2$ and $3/4$, so the longer path wins. The
empty path at 1 beats both of them.

Multiplying both slopes by the same positive factor
preserves the result. Thus once two paths meet we can
append any common continuation. For transitivity, two
meetings involving the middle path may be at different
times. Extend both comparisons until the middle path
is at the same time in each.
-/

namespace Collatz.Multiplier

open FirstRows

def Prefer (a x b y : Nat) := b<a ∨ b=a ∧ x<y

def Wins (x i y j : Nat) :=
  Prefer (3^oddCount i x * 2^j) x (3^oddCount j y * 2^i) y

def Better (x y : Nat) := ∃ i j, walk i x=walk j y ∧ Wins x i y j

def Best (x : Nat) := ∀ y, ¬Better y x

theorem Prefer.trans {a x b y c z : Nat} (p : Prefer a x b y)
    (q : Prefer b y c z) : Prefer a x c z := by
  unfold Prefer at *
  omega

theorem scale {a x b y k : Nat} (p : 0<k) : Prefer (a*k) x (b*k) y ↔ Prefer a x b y := by
  rw [Prefer,Prefer,Nat.mul_lt_mul_right p,Nat.mul_right_cancel_iff p]

theorem Wins.trans {x y z i j k : Nat} (p : Wins x i y j) (q : Wins y j z k) :
    Wins x i z k := by
  have a := (scale (Nat.two_pow_pos k)).mpr p
  have b := (scale (Nat.two_pow_pos i)).mpr q
  rw [Nat.mul_right_comm _ (2^i) (2^k)] at a
  rw [Nat.mul_right_comm _ (2^j) (2^i)] at b
  apply (scale (Nat.two_pow_pos j)).mp
  change Prefer (3^oddCount i x * 2^k * 2^j) _ (3^oddCount k z * 2^i * 2^j) _
  rw [Nat.mul_right_comm _ (2^k) (2^j)]
  exact a.trans b

theorem Wins.extend {x y i j : Nat} (p : Wins x i y j) (e : walk i x=walk j y) (s : Nat) :
    Wins x (i+s) y (j+s) := by
  rw [Wins,oddCount_add,oddCount_add,e,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add,
    Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (3^oddCount j y)]
  exact (scale (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos s))).mpr p

theorem Better.meet {x y : Nat} (p : Better x y) : Meet T x y := by
  obtain ⟨i,j,e,_⟩ := p
  exact ⟨i,j,e⟩

theorem Better.trans {x y z : Nat} (p : Better x y) (q : Better y z) : Better x z := by
  obtain ⟨a,b,u,g⟩ := p
  obtain ⟨c,d,v,h⟩ := q
  have r := g.extend u c
  have s := h.extend v b
  rw [Nat.add_comm c b] at s
  refine ⟨a+c,d+b,?_,r.trans s⟩
  unfold walk at *
  rw [orbit_add,orbit_add,u,← v,← orbit_add,← orbit_add,Nat.add_comm b]

theorem no_self {x : Nat} (e : Escapes T x) : ¬Better x x := by
  rintro ⟨i,j,p,q⟩
  have d := (escapes_iff_no_repeat T x).mp e
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact d ⟨i,j,h,p⟩
  · simp [Wins,Prefer] at q
  exact d ⟨j,i,h,p.symm⟩

theorem Best.unique {x y : Nat} (p : Best x) (q : Best y) (m : Meet T x y) : x=y := by
  obtain ⟨i,j,e⟩ := m
  have a : ¬Wins x i y j := fun w => q x ⟨i,j,e,w⟩
  have b : ¬Wins y j x i := fun w => p y ⟨j,i,e.symm,w⟩
  unfold Wins Prefer at *
  omega

/-!
## Empty paths and competing starts

A path that wins strictly at a meeting (`Multiplier.Better`)
is preferred even after the common suffix is restored.
The desired representative admits no such rival
(`Multiplier.Best`). It must beat even the empty path
at its endpoint, whose multiplier is one. In particular
zero cannot qualify.
-/

theorem Best.compare {x y i j : Nat} (p : Best x) (e : walk j y=walk i x) :
    3^oddCount j y * 2^i ≤ 3^oddCount i x * 2^j := by
  apply Nat.le_of_not_gt
  exact fun h => p y ⟨j,i,e,Or.inl h⟩

theorem Best.tie {x y i j : Nat} (p : Best x) (e : walk j y=walk i x)
    (b : 3^oddCount j y * 2^i = 3^oddCount i x * 2^j) : x≤y := by
  apply Nat.le_of_not_gt
  exact fun h => p y ⟨j,i,e,Or.inr ⟨b.symm,h⟩⟩

theorem Best.above_one {x : Nat} (p : Best x) (i : Nat) :
    2^i ≤ 3^oddCount i x := by
  simpa [oddCount] using p.compare (show walk 0 (walk i x)=walk i x from rfl)

theorem Best.positive {x : Nat} (p : Best x) : 0<x := by
  cases x with
  | zero => have := p.above_one 1;contradiction
  | succ => omega

/-!
## No multiplier above one forever on a bounded row

Suppose the path from a positive $x$ is bounded by $B$.
The [height argument from Chapter 3](Chapter03.html)
adds up the contributions of the $+1$ terms. In symbols
(`FallClock.height_cost`),
$$
 (3B+h)3^h x\le3B\cdot2^t T^t(x).
$$
If $2^t\le3^h$ for every prefix, this would bound
$h=h_t(x)$ by $3B^2$. Then $2^t$ would be bounded
by a fixed power of three. Thus the row is unbounded.
A deterministic map on the naturals has only two
possibilities. A repeated value gives a bounded row,
and a row without repetitions eventually leaves every
finite set.
-/

theorem above_one_escape {x : Nat} (pos : 0<x) (h : ∀ t, 2^t≤3^oddCount t x) :
    Escapes T x := by
  rw [escapes_iff_no_repeat]
  intro r
  obtain ⟨B,b⟩ := FallClock.repeat_bounded r
  have bound (t : Nat) : oddCount t x ≤ 3*B*B := by
    have g := FallClock.height_cost (x:=x) (t:=t) (B:=B) (fun i _ => b i)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=oddCount t x) (by decide : 0<3))
    calc
      _ ≤ (3*B+oddCount t x)*(3^oddCount t x*x) :=
        Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ pos)
      _ ≤ 3*B*(2^t*walk t x) := g
      _ ≤ 3*B*(3^oddCount t x*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (h t) (b t))
      _ = _ := by ac_rfl
  let t := 2*(3*B*B)+1
  have p := Nat.le_trans (h t) (Nat.pow_le_pow_left (by decide : 3≤2^2) (oddCount t x))
  rw [← Nat.pow_mul] at p
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp p
  have := bound t
  unfold t at *
  omega

theorem Best.escapes {x : Nat} (p : Best x) : Escapes T x :=
  above_one_escape p.positive p.above_one

end Collatz.Multiplier
