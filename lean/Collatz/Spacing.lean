import Collatz.SharedPrefix

/-!
# Local rules that guarantee records

How do we guarantee record heights without checking every intermediate value?
Build the word from $1$ and $01^q$ (`Spacing.Blocks`). Each fall is followed
by at least $q$ rises, even the last fall. For $q=2$ we already have
$3^2>2^3$. We shall prove that every peak and the endpoint beat **every
earlier value** (`Spacing.Records`).

It helps to prove a little more. Count from any step $i$ up to an even input
$j$ or the endpoint. Every fall in this interval brings its own $q$ rises with
it. Thus the number of steps is at least $q+1$ times the number of falls, even
when $i$ is in the middle of a block (`Spacing.Paid`). This numerical
condition composes at a cut.
-/

namespace Collatz.Spacing

open Coordinated WordGrowth

/-- Each fall in this word is followed by at least $q$ rises before the end or the next fall. -/
inductive Blocks (q : Nat) : List Bool → Prop
  | nil : Blocks q []
  | up {w} : Blocks q w → Blocks q (true :: w)
  | down {w} : Blocks q w → Blocks q (false :: (List.replicate q true ++ w))

/-- In every interval ending at a fall or at the cutoff, the number of steps pays
at least $q+1$ per earlier fall in the interval. -/
def Paid (q t x : Nat) : Prop :=
  ∀ i j : Nat, i ≤ j → j ≤ t → (j = t ∨ walk j x % 2 = 0) →
    i+(q+1)*falls j x ≤ j+(q+1)*falls i x

/-- Each input about to fall and the last state are strictly higher than every earlier state. -/
def Records (t x : Nat) : Prop :=
  ∀ i j : Nat, i < j → j ≤ t → (j = t ∨ walk j x % 2 = 0) →
    walk i x < walk j x

theorem join {q s t x : Nat} (a : Paid q s x) (b : Paid q t (walk s x)) :
    Paid q (s+t) x := by
  intro i j le last stop
  by_cases hj : j ≤ s
  · exact a i j le hj (by rcases stop with h|h; exact .inl (by omega); exact .inr h)
  let v := j-s
  have eq : j = s+v := by unfold v; omega
  have inTail : v=t ∨ walk v (walk s x) % 2 = 0 := by
    rcases stop with h|h
    · exact .inl (by omega)
    · rw [eq,walk,orbit_add] at h
      exact .inr h
  rw [eq,falls_add,Nat.mul_add]
  by_cases hi : i ≤ s
  · have h := a i s hi (Nat.le_refl _) (.inl rfl)
    have u := b 0 v (Nat.zero_le _) (by omega) inTail
    rw [show falls 0 (walk s x) = 0 from rfl,Nat.mul_zero] at u
    omega
  · have h := b (i-s) v (by omega) (by omega) inTail
    rw [show i=s+(i-s) by omega,falls_add s (i-s),Nat.mul_add]
    omega

theorem monotone {s t : Nat} (h : s ≤ t) (x : Nat) : falls s x ≤ falls t x := by
  rw [← Nat.add_sub_of_le h,falls_add]
  omega

theorem no_cost {t x : Nat} (q : Nat) (h : falls t x=0) : Paid q t x := by
  intro i j le last _
  have := monotone last x
  rw [show falls j x=0 by omega,Nat.mul_zero]
  omega

theorem block {q x : Nat} (h : falls q (T x)=0) : Paid q (q+1) x := by
  intro i j le last stop
  have one : falls (q+1) x = falls 1 x := by
    rw [Nat.add_comm,falls_add]
    change falls 1 x + falls q (T x) = falls 1 x
    omega
  by_cases hi : 0 < i
  · have m := monotone (show 1 ≤ i by omega) x
    have n := monotone last x
    exact Nat.add_le_add le (Nat.mul_le_mul_left _ (by omega))
  by_cases hj : 0 < j
  · have final : j=q+1 := by
      rcases stop with f|e
      · exact f
      by_cases f : j=q+1
      · exact f
      have h1 := monotone (show j+1≤q+1 by omega) x
      have h2 := monotone (show 1≤j by omega) x
      rw [falls_add,show falls 1 (walk j x) = 1 by simp [falls,oddCount,e]] at h1
      omega
    rw [final,one]
    have le1 : falls 1 x ≤ 1 := by have := split_count 1 x; omega
    have := Nat.mul_le_mul_left (q+1) le1
    rw [Nat.mul_one] at this
    omega
  · rw [show i=j by omega]
    exact Nat.le_refl _

theorem ones {x r : Nat} {w : List Bool}
    (h : matchesWord x (List.replicate r true ++ w)) :
    falls r x=0 ∧ matchesWord (walk r x) w := by
  induction r generalizing x with
  | zero => exact ⟨rfl,h⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,matchesWord] at h
    obtain ⟨a,b⟩ := ih h.2
    have p : x%2=1 := h.1
    refine ⟨?_,b⟩
    rw [Nat.add_comm,falls_add,show falls 1 x=0 by simp [falls,oddCount,p],Nat.zero_add]
    exact a

theorem paid {q x : Nat} {w : List Bool} (b : Blocks q w)
    (h : matchesWord x w) : Paid q w.length x := by
  induction b generalizing x with
  | nil => exact no_cost _ rfl
  | @up w _ ih =>
    rw [matchesWord] at h
    have p : x%2=1 := h.1
    rw [List.length_cons,Nat.add_comm]
    exact join (no_cost q (show falls 1 x=0 by simp [falls,oddCount,p])) (ih h.2)
  | @down w _ ih =>
    rw [matchesWord] at h
    obtain ⟨a,m⟩ := ones h.2
    rw [List.length_cons,List.length_append,List.length_replicate,
      show q+w.length+1=q+1+w.length by omega]
    exact join (block a) (ih m)

theorem add_rises {q : Nat} {w : List Bool} (b : Blocks q w) (r : Nat) :
    Blocks q (List.replicate r true ++ w) := by
  induction r with
  | zero => exact b
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .up ih

theorem add_lead {q P : Nat} {w : List Bool} (b : Blocks q w) (h : q+1 ≤ P) :
    Blocks q (SharedPrefix.lead P ++ w) := by
  rw [SharedPrefix.lead,List.cons_append,show P-1=q+(P-1-q) by omega,
    ← List.replicate_append_replicate,List.append_assoc]
  exact .down (add_rises b _)

/-!
## Why nonnegative weight is enough

The weight $t-3e$ of a segment with $e$ falls is nonnegative
precisely when there are at least two rises per fall, on average.
For a segment of positive length this gives $3^{t-e}>2^t$.
Therefore the endpoint is larger, even if we ignore the added ones.
-/

theorem positive {t x : Nat} (hx : 0 < x) (ht : 0 < t)
    (h : 3*falls t x ≤ t) : x < walk t x := by
  have h0 := split_count t x
  let f := falls t x
  let a := t-3*f
  have len : t=3*f+a := by unfold a f; omega
  have ones' : oddCount t x=2*f+a := by unfold a f; omega
  have strict : 2^t < 3^oddCount t x := by
    rw [ones',len,Nat.pow_add,Nat.pow_add 3,Nat.pow_mul,Nat.pow_mul 3]
    by_cases pos : 0<f
    · exact Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide : 2^3 < 3^2)
          (by omega : f ≠ 0)) (Nat.two_pow_pos a))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) a))
    · simp only [show f=0 by omega,Nat.pow_zero,Nat.one_mul]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right strict hx) (TwoSided.backward t x))

theorem records {q t x : Nat} (hx : 0 < x) (min : 2 ≤ q)
    (h : Paid q t x) : Records t x := by
  intro i j lt last stop
  have p := h i j (by omega) last stop
  have le := Nat.mul_le_mul_right (falls (j-i) (walk i x)) (show 3≤q+1 by omega)
  have eq : falls j x = falls i x + falls (j-i) (walk i x) := by
    rw [← falls_add,Nat.add_sub_of_le (by omega)]
  rw [eq,Nat.mul_add] at p
  have a := positive (walk_pos hx i) (show 0<j-i by omega) (by omega)
  rw [walk,← orbit_add,Nat.add_sub_of_le (by omega)] at a
  exact a

/-- When the family theorem gives the total count, its prescribed
tail has already used up all the falls. The whole word therefore
obeys the same rule, including the initial rises. -/
theorem full {m P L q e x : Nat} {w : List Bool} (space : q+1 ≤ P)
    (b : Blocks q w) (len : w.length=L) (count : rises w+e=L)
    (h : matchesWord (walk m x) (SharedPrefix.lead P ++ w))
    (total : falls (m+(L+P)) x=e+1) : Paid q (m+(L+P)) x := by
  obtain ⟨lp,rp,_⟩ := SharedPrefix.leading (show 0<P by omega)
  have l : (SharedPrefix.lead P ++ w).length=L+P := by
    rw [List.length_append,lp,len,Nat.add_comm]
  have tail := paid (add_lead b space) h
  have c := word_count ((word_iff _ _).mp h)
  rw [l] at tail c
  rw [rises_append,rp] at c
  rw [falls_add] at total
  have := split_count (L+P) (walk m x)
  exact join (no_cost q (by omega)) tail

/-!
## Reading the count on the original scale

Take $n=\lfloor(\log_2 k)/20\rfloor$ and set $q=2$. We want
$n$ falls in $k+5n$ steps. Use the shared prefix with $P=5n+2$,
$L=15n$ and $m=k-L-2$. It supplies the first fall. Choose $n-1$
of $13n+2$ slots for blocks $011$ and put $1$ in the others.
The resulting suffix has length $15n$. Its number of possibilities is
$$
 \binom{13n+2}{n-1}\ge 2^{5n+\lfloor n/16\rfloor}/64
 \qquad(n\ge960).
$$

Dividing by $2^{P+1}$ still gives a growing number of starts.
The exception fraction for each period of $2^{20n}$ is at most
$2^{11-\lfloor n/16\rfloor}$. These periods fit exactly into
the range $2^{20n}\le k<2^{20(n+1)}$. A sum over ranges also
bounds the number of exceptions below arbitrary cutoffs.

At a successful length, the gain over $x^\kappa$ is greater
than $(81/32)^n$. Since $\log_2(81/32)>20/15$, eventually
this beats $(\log_2 x)^{1/15}$. The companion project verifies
the binomial inequality, the density calculation, the individual
growth and the bound for $M$. Its theorem (`CollatzAnalysis.abundant_records`) has
no outside number theoretic assumption.

This construction uses a number of falls logarithmic in $k$.
A fixed power improvement by this route would need that number
to be proportional to $k$.
-/

end Collatz.Spacing
