import Collatz.FallLag

/-!
# A wide table and a smaller prediction cutoff

Use $0\le v<N$ for the real table. For the
inverse test ask if there is a visit to $y$ by $t$
with $y/p<D$, where $p$ is that visit's multiplier.
With $D=N$ this is exactly the usual question.
With $D<N$ a failure only says that the estimate
does not put a source **below the smaller cutoff**.

Define `Multiplier.clearRivals` as follows. For
$2^k\le N<2^{k+1}$ require $t\ge k+2$, $y\ge3^k$
and $2^ty\ge3^{t-b}D$ (`Multiplier.floorTest`).
Consider only rivals $v\equiv3\bmod4$ with
$3v+1\ge2N$. This is forced by the first two
steps outside the table. Make two comparisons.

* With $a<b$ falls at $k+2\le i\le t$, require
  $T^i v<y$ if $t-i<3(b-a)$ (`Multiplier.lagRivals`).
* With $b$ falls at $t$, require $T^t v\le y$
  if $2D\le2v+b+1$ (`Multiplier.edgeRivals`).

Why the different treatment of equality? A tie at
$t$ with fewer falls would give such a large multiplier
that the inverse test succeeds even below $D$
(`Multiplier.ceiling_fewer`). A tie with the same
number of falls leaves the estimate unchanged.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {D N x v t i a b y z k L : Nat}

def floorTest (N t b y : Nat) := 3^(t-b)*N≤2^t*y

def edgeRivals (D N t b y : Nat) :=
  ∀ v<N, v%4=3 → 2*N≤3*v+1 → 2*D≤2*v+b+1 → falls t v=b → walk t v ≤ y

def lagRivals (N k t b y : Nat) :=
  ∀ v<N, v%4=3 → 2*N≤3*v+1 → ∀ i, k+2≤i → i≤t →
    falls i v<b → t<i+3*(b-falls i v) → walk i v<y

def clearRivals (D N k t b y : Nat) :=
  k+2≤t ∧ 3^k≤y ∧ floorTest D t b y ∧ lagRivals N k t b y ∧ edgeRivals D N t b y

theorem edge_source (p : StaysOut N t v) (h : v<N) (l : 2≤t) :
    v%4=3 ∧ 2*N≤3*v+1 := by
  have u : N≤T v := p 1 (by decide) (by omega)
  have w : N≤T (T v) := p 2 (by decide) l
  unfold T at u w
  split at u <;> split at w <;> split at w <;> omega

theorem floorTest.excludes (p : floorTest N t b y)
    (a : 2^t*(z+1)≤3^(t-b)*N) : z<y :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans a p) (Nat.two_pow_pos t)

theorem floor_edge (p : StaysOut N t v) (w : D≤N)
    (c : falls t v=b) (f : floorTest D t b (walk t v)) :
    2*D≤2*v+b+1 := by
  apply Nat.le_of_not_gt
  intro u
  have a := outside_credit p (by omega)
  have e := split_count t v
  rw [show oddCount t v=t-b by omega] at a
  have s := Nat.le_trans a
    (Nat.mul_le_mul_right _ (show 2*(v+1)+falls t v≤2*D by omega))
  rw [Nat.mul_assoc 2 D,Nat.mul_comm D] at s
  exact Nat.lt_irrefl _ (f.excludes (Nat.le_of_mul_le_mul_left s (by decide : 0<2)))

theorem ceiling_fewer (p : StaysOut N t x) (h : x<N) (c : falls t x=b)
    (w : D≤N) (d : 2*(N+b)≤3*D) (r : falls t v<b) :
    2^t*walk t x<D*3^oddCount t v := by
  have z := linear_credit p h (Nat.le_of_eq c.symm) (by omega)
  have e := split_count t v
  have m := split_count t x
  have u := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_self _) (Nat.two_pow_pos _)) z
  have g := Nat.lt_of_lt_of_le u
    (Nat.mul_le_mul_left _ (show x+1+b≤3*D by omega))
  rw [← Nat.mul_assoc,← Nat.pow_succ,Nat.mul_comm _ D] at g
  exact Nat.lt_of_lt_of_le g (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) (by omega)))

theorem record_late (l : 2^k≤N) (h : N<2^(k+1)) (e : x<N)
    (p : TableRecord N t (walk t x)) (u : 0<falls t x) :
    k+2≤t ∧ 3^k≤walk t x := by
  have r : k<t := by
    apply Nat.lt_of_not_ge
    intro c
    have j := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) c) l
    have := split_count t x
    exact Nat.not_lt_of_ge (p.2.1 _ (complete_peak j).1) (incomplete_lower j e (by omega))
  have f := p.2.2 k r _ (complete_peak l).1
  rw [(first_incomplete l h).1] at f
  refine ⟨?_,by omega⟩
  apply Nat.le_of_not_gt
  intro c
  have g := (first_incomplete l h).2 _ (by
    rw [show k+1=t by omega]
    exact p.1 : walk t x ∈ seen T N (k+1))
  rw [(first_incomplete l h).1] at g
  omega

theorem missed_clear (l : 2^k≤N) (h : N<2^(k+1)) (e : x<N)
    (c : falls t x=b) (pos : 0<b) (w : D≤N) (d : 2*(N+b)≤3*D)
    (p : TableRecord N t (walk t x)) (u : ¬Predicted D t (walk t x)) :
    clearRivals D N k t b (walk t x) := by
  obtain ⟨g,m⟩ := record_late l h e p (by omega)
  refine ⟨g,m,?_,?_,?_⟩
  · have := split_count t x
    unfold Predicted at u
    unfold floorTest
    rw [Nat.mul_comm _ D,show t-b=oddCount t x by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (profile_ge x t)) (Nat.le_of_not_gt u)
  · intro v hv _ _ i _ hi f _
    rcases Nat.lt_or_eq_of_le hi with r|rfl
    · exact p.2.2 i r _ (all_seen.mpr ⟨v,i,hv,Nat.le_refl _,rfl⟩)
    apply Nat.lt_of_le_of_ne (p.2.1 _ (all_seen.mpr ⟨v,i,hv,Nat.le_refl _,rfl⟩))
    intro eq
    have r := profile_ge v i
    change walk i v=walk i x at eq
    rw [eq] at r
    exact u (Nat.lt_of_lt_of_le (ceiling_fewer p.early.stays e c w d f)
      (Nat.mul_le_mul_left _ r))
  · intro v q _ _ _ _
    exact p.2.1 _ (all_seen.mpr ⟨v,t,q,Nat.le_refl _,rfl⟩)

end Collatz.Multiplier
