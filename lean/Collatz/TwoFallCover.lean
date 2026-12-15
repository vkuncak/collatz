import Collatz.ResiduePairs

/-!
# Why we cut two dates before the proposed record

Take $2^k\le N<2^{k+1}$ and propose a record $y$ at
$t\ge k+2$ from $x=D-1$ with $D\le N$. Require
$8(N+1)\le9D$, $y\ge3^k$ and $2^t y\ge3^{t-2}D$.
The first inequality also gives $2(N+2)\le3D$.

Check a single date, $s=t-2$. Every row must have
at least two falls then. Every row with exactly two
must start below $D$ (`FallResidue.twoCut`). Why
does that suffice?

* The [date comparison](results.html#r-fall-lag)
  leaves only the final three columns for a one-fall
  rival. Those are ruled out at once by the cut.
* A two-fall rival at $t$ must already have two falls
  at $s$, hence start below $D$. To compete it must
  also satisfy $2D\le2v+3$. This forces $v=D-1$.

Consequently the record is unique. The inverse test
misses it at cutoff $D$ (`FallResidue.two_max`).
-/

namespace Collatz.FallResidue

open FirstRows WordGrowth Multiplier

variable {r x t i j n v D N k y : Nat}

theorem falls_mono (e : i≤t) (x : Nat) : falls i x≤falls t x := by
  have f := falls_add i (t-i) x
  rw [Nat.add_sub_of_le e] at f
  omega

def twoCut (D N t : Nat) :=
  ∀ v<N, 2≤falls (t-2) v ∧ (falls (t-2) v=2 → v<D)

theorem fewer_cut {s : Nat} (h : 3*r=1+2^(t-2)*s) (p : N<2^(t-2))
    (u : noSingle (t-2) r N) (a : noPair (t-2) r D N) : twoCut D N t :=
  fun _ e => ⟨no_single h p u e,
    no_pair h (Nat.le_of_lt p) a e⟩

theorem two_clear (h : N<2^(k+1)) (e : x+1=D)
    (cut : twoCut D N t) (u : k+2≤t) (high : 3^k≤y) (floor : 3^(t-2)*D≤2^t*y)
    (z : walk t x=y) : clearRivals D N k t 2 y := by
  refine ⟨u,high,floor,?_,?_⟩
  · intro v q _ _ i g s c a
    have f := compulsory (Nat.lt_trans q h) (by omega : k+1<i)
    have d := falls_mono (by omega : t-2≤i) v
    have := (cut v q).1
    omega
  intro v q _ _ d c
  have f := falls_mono (by omega : t-2≤t) v
  obtain ⟨g,p⟩ := cut v q
  have w := p (by omega)
  rw [show v=x by omega,z]
  exact Nat.le_refl _

theorem two_max (l : 2^k≤N) (h : N<2^(k+1)) (e : x+1=D) (m : D≤N)
    (d : 8*(N+1)≤9*D) (cut : twoCut D N t)
    (u : k+2≤t) (high : 3^k≤y) (floor : 3^(t-2)*D≤2^t*y) (z : walk t x=y) :
    TableRecord N t y ∧ ¬Predicted D t y ∧
      ∀ v<N, ∀ j≤t, walk j v=y → v=x ∧ j=t := by
  have b : x<N := by omega
  have r := two_clear h e cut u high floor z
  have q : 2*(N+2)≤3*D := by omega
  obtain ⟨a,s⟩ := clear_missed l h m q (by omega) r b z
  refine ⟨a,s,?_⟩
  intro v f j p w
  obtain ⟨g,c,_⟩ := visit_key l h m q (by omega) r f p (Nat.le_of_eq w.symm)
  subst j
  have r' : UnseenBefore N t (walk t v) := w.symm ▸ a.early
  have d' := floor_edge r'.stays m c (by rw [w];exact r.2.2.1)
  have u' := (cut v f).2
  have l' := (cut v f).1
  have t' := falls_mono (by omega : t-2≤t) v
  have j' := u' (by omega)
  exact ⟨by omega,rfl⟩

end Collatz.FallResidue
