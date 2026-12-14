import Collatz.PowerRows
import Collatz.NewStates

/-!
# Chapter overview

In the table of 16 starts the paths from $7,11,15$
win at step four (`Multiplier.rejected`). Their heights
are $13,20,80$. Yet the only **new** height at step four
is $80$ (`FirstRows.layer`). The initial column already
contains $13$ and a single step from $13$ gives $20$.

When do the two questions agree? Keep all starts below
$M2^n$ and observe the column at time $n$. A first
appearance always has a winning path. For the converse
we need one extra piece of information, the best multiplier
available strictly earlier. Its gap from the winning
multiplier tells us how many full binary periods $M$
are sufficient to realize any particular winning word as
a genuine discovery. This connects the sums in
[Chapter 20](Chapter20.html) with the clock in
[Chapter 14](Chapter14.html).
-/

/-!
# A first appearance must win the multiplier comparison

Two selection rules have appeared in the book.
[Chapter 13](Chapter13.html) chooses the earliest arrival
at a height, breaking ties by the least start
(`FirstRows.First`). [Chapter 19](Chapter19.html) chooses
the best multiplier by the deadline, with the same tie rule
(`Multiplier.Loss` tests for a defeat).

Take $M2^n$ starts. A better rival to a row at time $n$
is necessarily inside this same range. There is room for
any number $M$ of complete periods. This is the key to
comparing the two rules without rounding errors.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {M x v s n : Nat}

theorem rival_in_periods (p : x<M*2^n) (e : walk s v=walk n x)
    (w : Wins v s x n) : v<M*2^n := by
  have a := block_ceiling (show x<2^n*M by rw [Nat.mul_comm];exact p)
  have d : 3^oddCount n x*2^s≤3^oddCount s v*2^n := by unfold Wins Prefer at w;omega
  apply Nat.lt_of_mul_lt_mul_left
  calc
    3^oddCount s v*v ≤ 2^s*walk s v := TwoSided.backward s v
    _ < 2^s*(3^oddCount n x*M) := e ▸ Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)
    _ = 3^oddCount n x*2^s*M := by ac_rfl
    _ ≤ 3^oddCount s v*2^n*M := Nat.mul_le_mul_right M d
    _ = 3^oddCount s v*(M*2^n) := by ac_rfl

theorem first_wins (a : First T (M*2^n) n x) : ¬Loss x n := by
  rintro ⟨v,s,l,p,e,w⟩
  obtain ⟨rfl,b⟩ := a.2 s l v (rival_in_periods a.1 e w) e
  exact Nat.not_lt_of_ge b (same_time p w)

def UnseenBefore (N n y : Nat) :=
  ∀ i<n, ∀ u<N, walk i u≠y

theorem first_unseen {N : Nat} (h : First T N n x) :
    UnseenBefore N n (walk n x) := by
  intro i hi u hu e
  exact Nat.ne_of_lt hi (h.2 i (Nat.le_of_lt hi) u hu e).1

theorem first_count_le (p : x<M*2^n) (fresh : UnseenBefore (M*2^n) n (walk n x))
    (e : walk n v=walk n x) : oddCount n v≤oddCount n x := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨u,i,l,q,g⟩ := trim h
  have b : Wins u i x n := by
    unfold Wins
    rw [q]
    exact Or.inl (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) l)
      (Nat.pow_pos (by decide)))
  exact fresh i l u (rival_in_periods p (g.trans e) b) (g.trans e)

theorem first_counts (p : x<M*2^n) (r : v<M*2^n)
    (fresh : UnseenBefore (M*2^n) n (walk n x)) (e : walk n v=walk n x) :
    oddCount n v=oddCount n x :=
  Nat.le_antisymm (first_count_le p fresh e) (first_count_le r (e.symm ▸ fresh) e.symm)

theorem first_iff_winner :
    First T (M*2^n) n x ↔ x<M*2^n ∧ ¬Loss x n ∧ UnseenBefore (M*2^n) n (walk n x) := by
  refine ⟨fun a => ⟨a.1,first_wins a,first_unseen a⟩,?_⟩
  rintro ⟨p,a,f⟩
  refine ⟨p,?_⟩
  intro i l v r e
  have j : i=n := Nat.le_antisymm l (Nat.le_of_not_gt (fun h => f i h v r e))
  subst i
  refine ⟨rfl,Nat.le_of_not_gt (fun b => a ?_)⟩
  have h := first_counts p r f e
  exact ⟨v,n,Nat.le_refl _,Nat.le_of_eq h,e,Or.inr ⟨by rw [h],b⟩⟩

/-!
## The test for a previous appearance

If two rows arrive together at a new height they have
the same rise count (`Multiplier.first_counts`). Otherwise
remove enough initial steps of the path with more rises to
match the smaller count. It reaches the same height sooner.
The previous lemma puts the shortened path's start in range.

The best multiplier **strictly before** step $n$ is the
old inverse profile with one fewer step. Use units of
$2^{-n}$ as for the path itself. This doubles the old
profile. At $n=0$ put the old value at zero.
-/

def previous : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, y => 2*profile n y

theorem unseen_iff (M n y : Nat) :
    UnseenBefore (M*2^n) n y ↔ M*previous n y ≤ y := by
  cases n with
  | zero => simp [UnseenBefore,previous]
  | succ n =>
    rw [previous,Nat.pow_succ',← Nat.mul_assoc,← Nat.mul_assoc,
      ← Nat.not_lt,← profile_exact,all_seen]
    constructor
    · rintro h ⟨u,i,p,q,e⟩
      exact h i (Nat.lt_succ_of_le q) u p e
    intro h i hi u hu e
    exact h ⟨u,i,hu,Nat.le_of_lt_succ hi,e⟩

theorem first_profile_iff :
    First T (M*2^n) n x ↔ x<M*2^n ∧ ¬rejected x n ∧ M*previous n (walk n x) ≤ walk n x := by
  rw [first_iff_winner,unseen_iff,rejected_iff_loss]

theorem layer_winners (M n y : Nat) :
    y ∈ layer T (M*2^n) n ↔ M*previous n y≤y ∧
      ∃ x, x<M*2^n ∧ ¬rejected x n ∧ walk n x=y := by
  rw [mem_layer]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨a,b,c⟩ := first_profile_iff.mp h
    exact ⟨c,x,a,b,rfl⟩
  rintro ⟨c,x,a,b,rfl⟩
  exact ⟨x,first_profile_iff.mpr ⟨a,b,c⟩,rfl⟩

theorem winner_example :
    ((List.range 16).filter fun x => decide (¬rejected x 4)).map (walk 4)=[13,20,80] ∧
    [13,20,80].map (previous 4)=[18,24,54] ∧ layer T 16 4=[80] := by decide +kernel

/-!
For $M=1$ the old bounds at $13,20,80$ are $18,24,54$.
Only $80$ is at or above its bound. In particular the
first appearance of a height in a finite table is a
stronger condition than winning the comparison against
all multipliers.

The previous profile is even. On a winning row the
current profile is $3^h$, which is odd. Thus the ratio
of the two profiles is strictly less than one.
-/

theorem previous_lt (p : ¬Loss x n) : previous n (walk n x)<3^oddCount n x := by
  have h : profile n (walk n x)=3^oddCount n x := passes_of_survives p
  cases n with
  | zero => simp [previous,oddCount]
  | succ k =>
    have t := profile_next k (walk (k+1) x)
    rw [h] at t
    have a (j : Nat) : 3^j%2=1 := by
      induction j with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
    rw [previous]
    have := a (oddCount (k+1) x)
    omega

theorem before_bound {y : Nat} (a : s<n) (e : walk s v=y) :
    2^n * 3^oddCount s v ≤ 2^s * previous n y := by
  cases n with
  | zero => omega
  | succ n =>
    have q := profile_dom (x:=v) (Nat.le_of_lt_succ a)
    rw [e] at q
    rw [previous,Nat.pow_succ']
    calc
      _ = 2*(3^oddCount s v*2^n) := by ac_rfl
      _ ≤ 2*(profile n y*2^s) := Nat.mul_le_mul_left 2 q
      _ = _ := by ac_rfl

theorem before_witness {y : Nat} (a : 0<n) :
    ∃ v s, s<n ∧ walk s v=y ∧ 2^n * 3^oddCount s v=2^s*previous n y := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨v,s,b,e,q⟩ := profile_attained n y
    refine ⟨v,s,Nat.lt_succ_of_le b,e,?_⟩
    rw [previous,Nat.pow_succ',Nat.mul_assoc,q]
    ac_rfl

theorem previous_step (p : ¬Loss x n) :
    previous n (walk n (x+2^n))=previous n (walk n x) := by
  by_cases a : n=0
  · simp [a,previous]
  have b := Nat.pos_of_ne_zero a
  have t := walk_lift n x 1
  rw [Nat.mul_one,Nat.mul_one] at t
  have r : ¬Loss (x+2^n) n := fun l => p ((loss_step ..).mp l)
  apply Nat.le_antisymm
  · obtain ⟨v,s,l,e,q⟩ := before_witness (y:=walk n (x+2^n)) b
    have h := Nat.le_of_lt (later_rises l r e)
    rw [t.2] at h
    rw [t.1] at e
    obtain ⟨u,_,f,g⟩ := rival_down h e
    have d := before_bound l f
    rw [g,q] at d
    exact Nat.le_of_mul_le_mul_left d (Nat.two_pow_pos _)
  obtain ⟨v,s,l,e,q⟩ := before_witness (y:=walk n x) b
  obtain ⟨g,j⟩ := rival_lift (Nat.le_of_lt (later_rises l p e)) e
  have d := before_bound l (g.trans t.1.symm)
  rw [j,q] at d
  exact Nat.le_of_mul_le_mul_left d (Nat.two_pow_pos _)

theorem previous_period (p : ¬Loss x n) (j : Nat) :
    previous n (walk n (x+2^n*j))=previous n (walk n x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have b : ¬Loss (x+2^n*j) n := fun a => p ((loss_shift ..).mp a)
    rw [Nat.mul_succ,← Nat.add_assoc,previous_step b,ih]

theorem earlier_grid (p : ¬Loss x n) (l : x<2^n) {j : Nat} (h : j<M) :
    First T (M*2^n) n (x+2^n*j) ↔
      M*previous n (walk n x) ≤ walk n x+3^oddCount n x*j := by
  have b : x+2^n*j<M*2^n := by
    rw [Nat.mul_comm M]
    calc
      x+2^n*j < 2^n + 2^n*j := Nat.add_lt_add_right l _
      _ = 2^n*(j+1) := by rw [Nat.mul_succ,Nat.add_comm]
      _ ≤ 2^n*M := Nat.mul_le_mul_left _ h
  rw [first_profile_iff,previous_period p,(walk_lift n x j).1,rejected_iff_loss,loss_shift]
  simp only [b,p,not_false_eq_true,true_and]

/-!
## Can every winner make a first appearance?

Keep a winning word and add $2^n j$ to its least start.
The endpoint moves by $3^h j$, while the old profile
is unchanged (`Multiplier.previous_period`).
In a table of $M$ full periods the eligible indices
$j=0,\ldots,M-1$ therefore form a final interval.

Take the last copy, $j=M-1$. Since the old bound $B$
is strictly smaller than $3^h$, it suffices to have
$M\ge3^h$. Thus **every winning word** can be realized
as a first appearance. A single table of $6^n$ rows
works for every word of length $n$. Its last $2^n$ rows
contain the desired copies. Other rows can make first
appearances too.
-/

def finalCopy (M n x : Nat) := x+2^n*(M-1)

theorem last_copy_iff (l : x<2^n) (m : 0<M) :
    First T (M*2^n) n (finalCopy M n x) ↔ ¬Loss x n ∧
      3^oddCount n x ≤ M*(3^oddCount n x-previous n (walk n x))+walk n x := by
  by_cases a : Loss x n
  · constructor
    · intro h
      exact (first_wins h ((loss_shift ..).mpr a)).elim
    exact fun h => (h.1 a).elim
  rw [finalCopy,earlier_grid a l (show M-1<M by omega),and_iff_right a,
    Nat.mul_sub, Nat.mul_one,Nat.mul_sub,Nat.mul_comm (3^oddCount n x)]
  have t := Nat.mul_le_mul_left M (Nat.le_of_lt (previous_lt a))
  have b : 3^oddCount n x ≤ M*3^oddCount n x := by
    simpa using Nat.mul_le_mul_right (3^oddCount n x) (show 1≤M from m)
  omega

theorem last_copy (l : x<2^n) (h : 3^oddCount n x≤M) :
    First T (M*2^n) n (finalCopy M n x) ↔ ¬Loss x n := by
  rw [last_copy_iff l (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h)]
  constructor
  · exact And.left
  intro a
  have t : 1≤3^oddCount n x-previous n (walk n x) := by have := previous_lt a;omega
  have j := Nat.mul_le_mul_left M t
  rw [Nat.mul_one] at j
  exact ⟨a,by omega⟩

theorem universal_copy (l : x<2^n) :
    First T (6^n) n (finalCopy (3^n) n x) ↔ ¬rejected x n := by
  rw [show 6^n=3^n*2^n by rw [← Nat.mul_pow],rejected_iff_loss]
  obtain ⟨w,rfl,p⟩ := path_word x n
  apply last_copy l
  rw [path_count p]
  exact Nat.pow_le_pow_right (by decide) List.count_le_length

/-!
It matters which quantifier is first. For each $n$
many rows make a first appearance. To express boundedness
of all shortcut orbits we follow **one fixed** positive
integer $x$ through the tables. At each $n$ take the last
row below $6^n$ congruent to $x$ modulo $2^n$. Each such
sequence must eventually fail the first-arrival test.
This is the earlier criterion `Multiplier.word_criterion`
in a different set of tables. The particular row varies
with $n$. We have not proved the required failures.
-/

def topRow (x n : Nat) := finalCopy (3^n) n (x%2^n)

theorem topRow_iff (x n : Nat) :
    First T (6^n) n (topRow x n) ↔ ¬rejected x n := by
  rw [topRow,universal_copy (Nat.mod_lt x (Nat.two_pow_pos n)),rejected_iff_loss,
    rejected_iff_loss,← loss_word]

theorem topRow_bound :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
      ∀ x, 0<x → ∃ n, ∀ i, n≤i → ¬First T (6^i) i (topRow x i) := by
  rw [word_criterion]
  constructor
  · intro h x p
    obtain ⟨n,e⟩ := h x p
    exact ⟨n,fun i b q => (topRow_iff x i).mp q (rejected_later e b)⟩
  intro h x p
  obtain ⟨n,e⟩ := h x p
  exact ⟨n,Classical.byContradiction (fun a =>
    e n (Nat.le_refl _) ((topRow_iff x n).mpr a))⟩

end Collatz.Multiplier
