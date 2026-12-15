import Collatz.FixedTarget

/-!
# Will a whole column of errors settle?

Take the finite table of rows $0\le x<N$. A discovery
at time $n$ is a height seen for the first time in the
table. Break ties by smaller source
(`FirstRows.First`). [Chapter 22](results.html#r-discovery-mean)
counts discoveries in growing tables. Here $N$ is
**fixed** while $n$ increases.

First there is a uniform limit on when a discovery
can have zero error. The row $x$ winning first arrival
is also the least source by the deadline. An exact
visit on that row must therefore have length exactly
$n$. For a positive row the duration bound of
[Chapter 36](results.html#r-exact-short) gives
$n<2r(x)+3$, where $r(x)$ counts trailing binary
ones. In particular every discovery at $n\ge2k+3$
in a table of at most $2^k$ rows has positive error.
Even the last row with all $k$ low digits equal
to one obeys this bound.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x n N k t : Nat}

theorem first_answer (h : First T N n x) : rowAt x n=x := by
  have u : OwnRow x n := by
    refine ⟨Nat.lt_succ_self _,fun i l v b e => ?_⟩
    have := h.1
    exact h.2 i l v (by omega) e
  exact (least_spec ..).unique u.least

theorem first_exact_length (h : First T N n x) (z : errorAt x n=0) :
    n<rowCost x := by
  by_cases p : 0<n
  · have l := h.1
    have e : leastInput n (walk n x)=x := first_answer h
    have q : 0<x := by
      rw [← e]
      exact least_positive _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le l (h.outside p)))
    obtain ⟨s,b,u,v⟩ := (zero_iff_exact (least_spec n (walk n x))).mp z
    rw [e] at u v
    have eq := (h.2 s b x l u).1
    subst s
    exact v.row_cost q (Nat.le_trans (Nat.le_of_lt l) (h.outside p))
  unfold rowCost
  omega

theorem first_late_error (h : First T N n x) (cut : N≤2^k) (l : 2*k+3≤n) :
    0<errorAt x n := by
  apply Nat.pos_of_ne_zero
  intro e
  have b := Nat.lt_of_lt_of_le h.1 cut
  have w := (final_iff x _).mp (Nat.le_refl _)
  have m : finalOnes x≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans (Nat.le_of_dvd (Nat.succ_pos x) w) b)
  have f := first_exact_length h e
  unfold rowCost at f
  omega

/-!
# One entry per escaping component

For each new height, write down the triple $(x,u,v)$ in
increasing order of the first source $x$. Here $u$
is the error at the new height and $v$ the error
after adding $3^n$ to that height. This finite list
(`Multiplier.discoveryErrors`) can be computed directly.

The list of sources eventually stops changing. It then
contains one representative per escaping component in
the table, by `FirstRows.representative` and
`FirstRows.Permanent.unique`. On each representative
the two errors become constant with $0<v\le u$.
Therefore the **entire ordered list** is eventually
constant. Its length can be zero, in which case all
the starts in this particular table have bounded paths.
-/

def readingAt (n x : Nat) := (x,errorAt x n,shiftedAt x n 1)

def discoveryErrors (N n : Nat) := (rows T N n).map (readingAt n)

theorem discovery_size (N n : Nat) : (discoveryErrors N n).length=width T N n := by
  simp [discoveryErrors,width]

theorem discovery_mem {a b : Nat} :
    (x,a,b) ∈ discoveryErrors N n ↔
      First T N n x ∧ errorAt x n=a ∧ shiftedAt x n 1=b := by
  simp [discoveryErrors,readingAt,mem_rows]
  constructor
  · rintro ⟨z,h,rfl,w⟩
    exact ⟨h,w⟩
  exact fun h => ⟨x,h.1,rfl,h.2⟩

theorem late_reading (e : Escapes T x) :
    ∃ a b s, 0<b ∧ b≤a ∧ ∀ n, s≤n → readingAt n x=(x,a,b) := by
  obtain ⟨a,b,s,q,u,g⟩ := escape_constants e
  exact ⟨a,b,s,q,u,fun n l => by
    have := g n l
    exact congrArg (fun p => (x,p)) (Prod.ext this.1 (this.2 0))⟩

theorem stable_reading (N : Nat) :
    ∃ s, ∀ n, s≤n → ∀ x, x<N → Permanent T N x →
      readingAt n x=readingAt s x ∧ 0<shiftedAt x n 1 ∧ shiftedAt x n 1≤errorAt x n := by
  let P := fun (v : Fin N) n => Permanent T N v.val →
    ∀ t, n≤t → readingAt t v.val=readingAt n v.val ∧
      0<shiftedAt v.val t 1 ∧ shiftedAt v.val t 1≤errorAt v.val t
  have h (v) : ∃ s, ∀ n, s≤n → P v n := by
    by_cases p : Permanent T N v.val
    · obtain ⟨a,b,s,q,u,g⟩ := late_reading p.escapes
      refine ⟨s,fun n l _ t d => ?_⟩
      have w := g t (by omega)
      refine ⟨w.trans (g n l).symm,?_⟩
      simp only [readingAt,Prod.mk.injEq] at w
      omega
    exact ⟨0,fun _ _ e => (p e).elim⟩
  obtain ⟨s,f⟩ := common_date P h
  exact ⟨s,fun n l v b p => f s (Nat.le_refl _) ⟨v,b⟩ p n l⟩

theorem stable_list (N : Nat) :
    ∃ s, ∀ n, s≤n → discoveryErrors N n=discoveryErrors N s ∧
      ∀ x a b, (x,a,b) ∈ discoveryErrors N n → Permanent T N x ∧ 0<b ∧ b≤a := by
  obtain ⟨i,f⟩ := stable T N
  obtain ⟨j,g⟩ := stable_reading N
  refine ⟨i+j,fun n l => ⟨?_,?_⟩⟩
  · have u : rows T N n=rows T N (i+j) := by
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq,f _ (by omega : i≤n),f _ (by omega : i≤i+j)]
    unfold discoveryErrors
    rw [← u]
    apply List.map_congr_left
    intro x h
    have a := mem_rows.mp h
    have p := (f n (by omega) x).mp a
    exact (g n (by omega) x a.1 p).1.trans (g _ (by omega : j≤i+j) x a.1 p).1.symm
  intro x a b h
  obtain ⟨u,rfl,rfl⟩ := discovery_mem.mp h
  have p := (f n (by omega) x).mp u
  exact ⟨p,(g n (by omega) x u.1 p).2⟩

theorem empty_list_iff (N : Nat) :
    (∃ n, discoveryErrors N n=[]) ↔ ∀ x, x<N → ¬Escapes T x := by
  rw [← none_iff]
  constructor
  · rintro ⟨n,e⟩
    refine ⟨n,fun x h => ?_⟩
    have v := discovery_mem.mpr (And.intro h (And.intro rfl rfl))
    rw [e] at v
    contradiction
  rintro ⟨n,h⟩
  refine ⟨n,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  rintro ⟨x,a,b⟩ e
  exact h x (discovery_mem.mp e).1

/-!
# What information does the list contain?

At the discovered height $y$, the true least row by
date $n$ is $x$. Thus $D=x+u$ and the selected best
multiplier starts at $B=x+u-v$. The inverse prediction
misses this height at the same deadline for precisely
the cutoffs $x<M\le x+u$ (`Multiplier.Miss`). The
error list for the original table thus describes these
intervals for **every** cutoff $M$. A different cutoff
may of course change the actual discovery date.

For the original cutoff $N$, one component could
therefore lose all sufficiently late discoveries at
the moment they are made, another none of them.
What happens if we give a missed prediction more time?
-/

theorem reading_miss {a b M : Nat} (h : (x,a,b) ∈ discoveryErrors N n) :
    Miss n (walk n x) M ↔ x<M ∧ M≤x+a := by
  obtain ⟨f,eq,_⟩ := discovery_mem.mp h
  have e : leastInput n (walk n x)=x := first_answer f
  have := (input_bounds n (walk n x)).1
  unfold errorAt excess at eq
  rw [miss_iff]
  omega

theorem reading_winner {a b v : Nat} (h : (x,a,b) ∈ discoveryErrors N n)
    (p : Preferred n (walk n x) v) : v+b=x+a := by
  obtain ⟨f,g,w⟩ := discovery_mem.mp h
  have e : leastInput n (walk n x)=x := first_answer f
  obtain ⟨s,q⟩ := p.1
  have := q.le_start
  have := input_le q.1 q.2.1
  unfold errorAt excess at g
  rw [shiftedAt,Nat.mul_one,p.excess_step] at w
  omega

/-!
## Exercise 37.2

**Statement.** At date five the list for $N=28$
contains $(27,1,1)$ from the visit to 71. Which
start attains the best multiplier? Does this table
miss the discovery? Would a table of size 32 miss
the same height at date five?

<details class="proof" markdown="1">
<summary>Solution</summary>

The estimate is 28 and the selected source is 27.
Only cutoff 28 is missed. Both tables contain the
winning source. Only the larger one contains the
estimated source as well.

</details>

**Open question** Could an escaping component give
infinitely many new running maxima that the inverse
search misses at every deadline, for a table whose
size is a power of two?
-/

end Collatz.Multiplier
