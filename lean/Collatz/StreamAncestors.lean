import Collatz.StreamClause
import Collatz.StreamSlope

/-!
# The ancestors of a multiple of three

An odd step ends at a number congruent to 2 modulo 3. Therefore a
multiple of 3 can only be reached by halving. Its predecessor is
twice the number, again a multiple of 3. Tracing back $k$ steps
gives a **unique** possible predecessor, $2^k$ times the number
(`Clauses.unique_source`). Conversely, that predecessor always works.

For $y>0$ a multiple of 3, induction forces any proof excluding $y$
to exclude every number
$$ y,\ 2^k y,\ 2^{2k}y,\ 2^{3k}y,\ldots $$
that fits. The list ends at the width boundary. For example, at
width 8 with two steps at a time the list for 3 is 3, 12, 48, 192.
By the previous section it takes four clauses to exclude 3.
-/

namespace Collatz.Clauses

variable {x y w k b : Nat} {cs : List Cube}

theorem unique_source (m : y%3=0) : walk k x=y ↔ x=2^k*y := by
  refine ⟨?_,fun e => e ▸ Stream.even_run false k y⟩
  induction k generalizing x with
  | zero => simp [walk,orbit]
  | succ k ih =>
    intro hit
    have step := ih (x:=T x) hit
    have div : (2^k*y)%3=0 := by rw [Nat.mul_mod,m]; simp
    rw [Nat.pow_succ',Nat.mul_assoc]
    unfold T at step
    split at step <;> omega

theorem source_multiple (m : y%3=0) (hit : walk k x=y) : x%3=0 := by
  rw [(unique_source m).mp hit,Nat.mul_mod,m]
  simp

def ancestor (k y i : Nat) : Nat := 2^(k*i)*y

theorem origin (k y : Nat) : ancestor k y 0 = y := by simp [ancestor]

theorem next_source (k y i : Nat) : ancestor k y (i+1)=2^k*ancestor k y i := by
  rw [ancestor,ancestor,Nat.mul_succ,Nat.add_comm,Nat.pow_add,Nat.mul_assoc]

theorem strictly_larger (p : 0<k) (a : 0<y) {i j : Nat} (lt : i<j) :
    ancestor k y i < ancestor k y j :=
  Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<2)
    (Nat.mul_lt_mul_of_pos_left lt p)) a

theorem forced (s : Sound w k cs) (bad : Excluded w cs y) (i : Nat)
    (fits : ancestor k y i < 2^w) : Excluded w cs (ancestor k y i) := by
  induction i with
  | zero => rwa [origin]
  | succ i ih =>
    rw [next_source] at fits ⊢
    have prev := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)) fits
    exact s.2 _ _ ⟨fits,prev,Stream.even_run false k _⟩ (ih prev)

private noncomputable def pick (w : Nat) (c : Cube) : Nat := by
  classical
  exact if h : ∃ x, Inside w c x then Classical.choose h else 0

theorem represented (s : Sound w k cs) (bad : Excluded w cs y) :
    y ∈ cs.map (pick w) := by
  obtain ⟨c,m,e⟩ := bad
  refine List.mem_map.mpr ⟨c,m,?_⟩
  have h : ∃ x, Inside w c x := ⟨y,e⟩
  unfold pick
  rw [dite_eq_left h]
  exact singleton s m (Classical.choose_spec h) e

theorem too_few (p : 0<k) (a : 0<y) (fits : 2^(k*b)*y < 2^w) :
    survives w k b y := by
  intro cs bound s bad
  let ys := (List.range (b+1)).map (ancestor k y)
  have dis : ys.Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    exact fun lt => Nat.ne_of_lt (strictly_larger p a lt)
  have sub : ys ⊆ cs.map (pick w) := by
    intro u mem
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp mem
    have le := List.mem_range.mp l
    apply represented s
    apply forced s bad
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt|eq
    · exact Nat.lt_trans (strictly_larger p a lt) fits
    · subst i
      exact fits
  have l := dis.length_le_of_subset sub
  simp [ys] at l
  omega

end Collatz.Clauses
