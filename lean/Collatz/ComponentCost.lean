import Collatz.TwoTables
import Collatz.BestSource

/-!
# Chapter overview

[Chapter 38](Chapter38.html) fixed the number of rows.
Now let that number vary. Start with one hypothetical
escaping component. A path escapes if it eventually
stays above each given bound (`Escapes`). Two paths
are in the same component
if they meet (`FirstRows.Meet`). They may take different
times to reach a common height.

Let $a$ be the least starting number in the component.
A table of size $N$ contains such a start exactly when
$a<N$. Predict a height when its inverse estimate
is below $N$ (`Multiplier.Predicted`). We will find
a second integer $D>a$ so that
the component supplies arbitrarily high predictions
exactly when $D<N$. Thus this component makes the
number of missed heights grow by one per step at
precisely the cutoffs
$$
                              a<N\le D .
$$
We will also interpret this statement in terms of the
actual maximum height and boundedness.
-/

/-!
# Which representative decides the second threshold?

Among starts meeting our path there is a unique winner
$b$ of the multiplier comparison **without** a deadline
(`Multiplier.Best`). This uses the
[earlier existence proof](Chapter19.html). Break ties
in favor of the smaller starting value.

For each $s$, the path from $b$ to $T^s(b)$ wins
against every visit, however long. So once we can
afford $s$ steps, giving more time cannot change the
rounded estimate or the preferred start at this height.
The estimate there is just
$$
                    \left\lfloor\frac{2^s T^s(b)}
                          {3^{h_s(b)}}\right\rfloor .
$$
Here $h_s(b)$ counts odd inputs. By [eventual
constancy on escape](results.html#r-escape-constants)
this integer is constant, say $D$, for all large $s$.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x a b D i n N y v t : Nat}

theorem Best.any_date (h : Best b) (l : i≤t) :
    AtProfile t (walk i b) b i :=
  at_profile_of_bounds l rfl (fun _ _ _ e => h.compare e)

theorem Best.any_winner (h : Best b) (l : i≤t) :
    Preferred t (walk i b) b := by
  have q := h.any_date l
  refine ⟨⟨i,q⟩,fun v s p => ?_⟩
  exact h.tie p.2.1 (Nat.le_antisymm (q.comparison p.1 p.2.1)
    (p.comparison l rfl))

theorem Best.any_estimate (h : Best b) (l : i≤t) :
    profileStart t (walk i b)=estimateAt b i :=
  (h.any_date l).estimate.trans (h.any_date (Nat.le_refl i)).estimate.symm

structure ComponentCost (x a b D : Nat) : Prop where
  least : Meet T x a
  minimum : ∀ v, Meet T x v → a≤v
  same : Meet T x b
  best : Best b
  cost : ∃ s, ∀ i, s≤i → estimateAt b i=D

theorem cost_exists (h : Escapes T x) : ∃ a b D, ComponentCost x a b D := by
  obtain ⟨a,u,w⟩ := least_nat (P:=Meet T x) ⟨x,Meet.refl ..⟩
  obtain ⟨b,g,p,_⟩ := best_source h
  obtain ⟨_,_,D,s,e⟩ := steady_escape p.escapes
  exact ⟨a,b,D,u,w,g,p,s,fun n l => (e n l).estimate⟩

theorem ComponentCost.strict (h : ComponentCost x a b D) : a≤b ∧ b<D := by
  obtain ⟨a',v,F,u⟩ := steady_escape h.best.escapes
  have l := u.strict h.best.escapes
  obtain ⟨m,f⟩ := u
  obtain ⟨n,g⟩ := h.cost
  have p := f (m+n) (by omega)
  have q := p.win.unique (h.best.any_winner (Nat.le_refl _))
  have := (g _ (by omega : n≤m+n)).symm.trans p.estimate
  exact ⟨h.minimum _ h.same,by omega⟩

theorem ComponentCost.change (h : ComponentCost x a b D) (m : Meet T x v) :
    ComponentCost v a b D :=
  ⟨m.symm.trans h.least,fun _ p => h.minimum _ (m.trans p),m.symm.trans h.same,h.best,h.cost⟩

theorem ComponentCost.unique {c w F : Nat} (h : ComponentCost x a b D)
    (g : ComponentCost x c w F) : a=c ∧ b=w ∧ D=F := by
  have e := h.best.unique g.best (h.same.symm.trans g.same)
  subst w
  obtain ⟨i,u⟩ := h.cost
  obtain ⟨j,p⟩ := g.cost
  exact ⟨Nat.le_antisymm (h.minimum c g.least) (g.minimum a h.least),rfl,
    (u (i+j) (by omega)).symm.trans (p _ (by omega))⟩

/-!
# One allowance covers the whole tail

Take the original path from $x$. After some date it
shares a suffix with both $a$ and $b$. Each of those
visits needs a fixed number of steps more or fewer
than the one from $x$. Give the inverse search enough
extra steps to include both. From then on it chooses
the triple $(a,b,D)$ at **every** larger deadline.
The same constants work on every path in the component
(`Multiplier.ComponentCost`), although the waiting time
and the required allowance can depend on that path.
-/

theorem ComponentCost.full (h : ComponentCost x a b D) :
    ∃ L, ∀ n, L≤n → ∀ t, n+L≤t →
      LeastBy t (walk n x) a ∧ Preferred t (walk n x) b ∧ profileStart t (walk n x)=D := by
  obtain ⟨i,j,g⟩ := h.least
  obtain ⟨k,l,w⟩ := h.same
  obtain ⟨m,u⟩ := h.cost
  refine ⟨i+j+k+l+m,fun n f t p => ?_⟩
  have joinA : walk (j+(n-i)) a=walk n x := by
    have z := extend_visit (show walk j a=walk i x from g.symm) (n-i)
    rwa [Nat.add_sub_of_le (by omega : i≤n)] at z
  have joinB : walk (l+(n-k)) b=walk n x := by
    have z := extend_visit (show walk l b=walk k x from w.symm) (n-k)
    rwa [Nat.add_sub_of_le (by omega : k≤n)] at z
  refine ⟨⟨⟨_,by omega,joinA⟩,fun v s _ e => h.minimum v ⟨n,s,e.symm⟩⟩,?_⟩
  have c : l+(n-k)≤t := by omega
  rw [← joinB]
  exact ⟨h.best.any_winner c,(h.best.any_estimate c).trans (u _ (by omega))⟩

/-!
# How close are the two thresholds?

At any sufficiently late common height, allow enough
time to include both sources. We recover $D$ as the
estimate for a genuine visit from $a$. So the
[uniform relative bound](results.html#r-least-relative)
applies directly to the difference between the two
component thresholds. This gives $D-a=o(a)$ as $a$
increases. We state this without requiring infinitely
many components. Given any positive integer $q$, every
component whose least row is sufficiently large satisfies
$q(D-a)\le a$.
-/

theorem ComponentCost.cap (h : ComponentCost x a b D) : D≤fixedCap a := by
  obtain ⟨L,f⟩ := h.full
  obtain ⟨⟨⟨s,l,e⟩,_⟩,_,u⟩ := f L (Nat.le_refl _) (L+L) (Nat.le_refl _)
  rw [← u]
  exact cap_prediction l e

theorem relative_threshold (q : Nat) :
    ∃ A, ∀ {x a b D}, ComponentCost x a b D → A≤a → q*(D-a)≤a := by
  obtain ⟨A,g⟩ := relative_approx q
  refine ⟨A,?_⟩
  intro x a b D h l
  obtain ⟨L,f⟩ := h.full
  obtain ⟨u,_,e⟩ := f L (Nat.le_refl _) (L+L) (Nat.le_refl _)
  rw [← e]
  exact (g l u).2

end Collatz.Multiplier
