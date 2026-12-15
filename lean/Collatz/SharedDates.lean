import Collatz.SlidingEdge

/-!
# Keep one target, vary the deadline

We have ordered the rows of different pairs. Can we
see all these disagreements at a **single** height?
Yes. Keep following the path from $x$. Write $y=T^n(x)$.
At every sufficiently late time, every pair will already
have joined our path.

Measure the arrivals in steps saved relative to $n$.
For the pair $z<v$ write these savings as $a,b$. We
have $a+L<b$. At deadline $i=n-a$, the first row $z$
is the least actual start for $y$ and loses the multiplier
comparison. By [Chapter 33](results.html#r-binary-ternary),
the inverse error (`Multiplier.excess`) decreases strictly
under the shift $y\mapsto y+3^i$.

With several pairs the arrival at $v$ is later than
the arrival of the next first row. We thus get distinct
deadlines with a strict decrease, all at the same
unshifted target. The periods $3^i$ differ.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x z v k L a b n r : Nat}

def BreakAt (y i : Nat) := excess i (y+3^i)<excess i y

structure AtHeight (x z v a b n : Nat) : Prop where
  long : b≤n
  least : leastInput (n-a) (walk n x)=z
  win : Preferred (n-b) (walk n x) v
  earlier : walk (n-b) v=walk n x
  later : walk (n-a) z=walk n x
  drop : BreakAt (walk n x) (n-a)

theorem Reversal.after (u : Reversal x z v L) (h : Leads x z a) (g : Leads x v b) :
    ∃ N, ∀ n, N≤n → AtHeight x z v a b n := by
  obtain ⟨i,_,_,loss,_⟩ := u.date
  obtain ⟨t,f⟩ := h.after
  obtain ⟨s,w⟩ := g.after
  refine ⟨t+s+i+a,fun n l => ?_⟩
  obtain ⟨j,p,e⟩ := f n (by omega)
  obtain ⟨m,c,d⟩ := w n (by omega)
  rw [show j=n-a by omega] at e
  rw [show m=n-b by omega] at d
  refine ⟨by omega,?_,?_,d,e,?_⟩
  · rw [← e]
    exact (least_spec ..).unique (u.first _).least
  · rw [← d]
    exact winner_preferred (u.wins _)
  · rw [← e]
    exact breaks_on_row (fun q => q.mpr (u.first _) (loss.later_date (by omega)))

def OrderedDates (x k r L : Nat) :=
  ∃ z v a b : Fin r → Nat,
    (∀ j, 2^k≤z j ∧ v j<2^(k+1) ∧ Reversal x (z j) (v j) L ∧
      0<a j ∧ a j+L<b j) ∧
    (∀ j l, j<l → v j<z l ∧ b j<a l) ∧
    ∃ N, ∀ n, N≤n → ∀ j, AtHeight x (z j) (v j) (a j) (b j) n

theorem common_date (P : Fin r → Nat → Prop)
    (u : ∀ j, ∃ N, ∀ n, N≤n → P j n) :
    ∃ N, ∀ n, N≤n → ∀ j, P j n := by
  let f := fun m => if h : m<r then Classical.choose (u ⟨m,h⟩) else 0
  obtain ⟨B,w⟩ := finite_bound f r
  refine ⟨B,fun n l j => Classical.choose_spec (u j) n ?_⟩
  have a := w j.val j.isLt
  simp only [f,dite_eq_left j.isLt] at a
  omega

theorem Reversals.dates (u : Reversals x k r L) (p : x<2^k) :
    OrderedDates x k r L := by
  obtain ⟨z,v,t,h⟩ := u
  have a := fun j => (t j).2.2.leads (Nat.lt_of_lt_of_le p (t j).1)
  let i := fun j => Classical.choose (a j)
  have m := fun j => Classical.choose_spec (a j)
  let s := fun j => Classical.choose (m j)
  have g := fun j => Classical.choose_spec (m j)
  refine ⟨z,v,i,s,fun j => ⟨(t j).1,(t j).2.1,(t j).2.2,(g j).2.2⟩,?_,?_⟩
  · intro j l d
    have e := h j l d
    exact ⟨e,before_leads e (t l).2.2.first (g j).2.1 (g l).1⟩
  exact common_date _ (fun j => (t j).2.2.after (g j).1 (g j).2.1)

/-!
# What if a trajectory sees few such deadlines?

Fix $x$. Suppose that on an unbounded sequence of
dates $n$ the target $T^n(x)$ exhibits only a bounded
number of strict decreases among the deadlines up to $n$.
If $x$ escapes, its component then contains a **joint**
winner in every sufficiently large bit length
(`Multiplier.few_breaks_force_joint`).

We only need a bound on the number of distinct deadlines
at that one target. The exceptional dates may depend on
the target. We have no such bound so far.
-/

def ManyBreaks (n y r : Nat) :=
  ∃ f : Fin r → Nat, (∀ j, f j≤n ∧ BreakAt y (f j)) ∧
      ∀ j l, j<l → f l<f j

theorem OrderedDates.breaks (h : OrderedDates x k r L) :
    ∃ N, ∀ n, N≤n → ManyBreaks n (walk n x) r := by
  obtain ⟨z,v,a,b,u,w,N,g⟩ := h
  refine ⟨N,fun n l => ⟨fun j => n-a j,fun j => ⟨Nat.sub_le ..,(g n l j).drop⟩,?_⟩⟩
  intro i j s
  change n-a j<n-a i
  have := (w i j s).2
  have := (g n l i).long
  have := (u i).2.2.2.2
  omega

theorem ManyBreaks.fewer {y t : Nat} (h : ManyBreaks n y r) (u : t≤r) :
    ManyBreaks n y t := by
  obtain ⟨f,p,l⟩ := h
  let e := fun j : Fin t => (⟨j.val,Nat.lt_of_lt_of_le j.isLt u⟩ : Fin r)
  exact ⟨fun j => f (e j),fun j => p (e j),fun i j g => l _ _ g⟩

def FewBreaks (x : Nat) :=
  ∃ r, ∀ N, ∃ n, N≤n ∧ ¬ManyBreaks n (walk n x) r

theorem few_breaks_force_joint (e : Escapes T x) (p : FewBreaks x) :
    ∃ K, ∀ k, K≤k → JointIn x k := by
  obtain ⟨r,f⟩ := p
  refine ⟨40*r+642+x,fun k b => ?_⟩
  have u := Nat.lt_of_le_of_lt (by omega : x≤k) Nat.lt_two_pow_self
  rcases every_band (by omega : 40*r+642≤k) u e with h|h
  · exact h
  obtain ⟨N,g⟩ := (h.dates u).breaks
  obtain ⟨n,l,v⟩ := f N
  exact (v ((g n l).fewer (Nat.le_of_lt Nat.lt_two_pow_self))).elim

/-!
## Exercise 35.1

**Statement.** Two pairs save $a_1,b_1$ and $a_2,b_2$
steps relative to the same target at time $n$. Suppose
$a_1+L<b_1<a_2$ and $a_2+L<b_2$. How far apart are
the two deadlines that exhibit a drop?

<details class="proof" markdown="1">
<summary>Solution</summary>

The deadlines are $n-a_1$ and $n-a_2$. Their difference
is $a_2-a_1\ge L+2$. One strict inequality accounts
for the lead within the pair, the other for the order
between pairs.

</details>

## The size of the lead

[The Mathlib proof](results.html#r-large-leads)
uses the earlier power-gap estimates. At arbitrarily
large scales we may take $L=2^d$, with the same number
of pairs $2^d$. This needs no external assumptions.
It uses the existence of arbitrarily good lengths
for comparison of powers, not a uniform gap of that
strength at every scale.

**Open question** Can we exclude these many changes
of the inverse error along one escaping path? Even a
proof of `Multiplier.FewBreaks` would still leave the
case of a row that wins both contests forever.
-/

end Collatz.Multiplier
