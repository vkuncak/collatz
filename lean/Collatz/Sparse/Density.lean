import Collatz.Sparse.Interval
import Collatz.Sparse.Words
import Collatz.Sparse.Recurrence
import Collatz.Sparse.Cycle

/-!
# Counting the nested classes and the adaptive candidates

For $d\ge3$, let $A_d$ be the list of surviving indices below $3^d$
(`Sparse.A`). The estimate $|A_d|\le729(3^d)^{19/20}$ (`Sparse.A_bound`)
implies $|A_d|/3^d\to0$.

The adaptive test varies with the index. By nesting it satisfies the
hypothesis of the interval estimate, so at most $4374 n^{19/20}$ indices in
**any** interval of length $n$ pass it (`Sparse.adaptive_bound`). The
constants make these guarantees weak on short intervals. Lean states the
bounds with integer powers. For example, $c\le4374 n^{19/20}$ is equivalent to
$c^{20}\le4374^{20} n^{19}$ for nonnegative counts.
-/
namespace Collatz.Sparse

/-- The actual residue sets, as lists without duplicates. For testing
a large input use `Ad d k` directly to avoid listing all residues. -/
def A (d : Nat) : List Nat :=
  (List.range' 0 (3^d)).filter (fun k => decide (Ad d k))

theorem nodup_A (d : Nat) : (A d).Nodup :=
  List.filter_sublist.nodup (List.nodup_range' 1)

theorem mem_A {d k : Nat} : k ∈ A d ↔ k < 3^d ∧ Ad d k := by
  simp [A,← List.range_eq_range']

theorem mod_mem_A (d k : Nat) : k % 3^d ∈ A d ↔ Ad d k := by
  rw [mem_A, ad_mod]
  exact and_iff_right (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem A_three : A 3 = [6,9,15,18,24,26] := by
  unfold A
  have same : (fun k => decide (Ad 3 k)) = (fun k => decide (GoodIndex k)) :=
    funext (fun k => decide_eq_decide.mpr (ad_base k))
  rw [same]
  decide

theorem A_nested {d e k : Nat} (hd : 3 ≤ d) (he : d ≤ e) (h : k ∈ A e) :
    k % 3^d ∈ A d := (mod_mem_A d k).mpr (ad_nested hd he (mem_A.mp h).2)

theorem A_recurrent (d : Nat) (hd : 3 ≤ d) {k : Nat}
    (hk : ¬ Reaches indexStep k 0) (n : Nat) :
    ∃ i, n < i ∧ orbit indexStep i k % 3^d ∈ A d := by
  obtain ⟨i,hi,a,_⟩ := joint_recurrent d hd hk n
  exact ⟨i,hi,(mod_mem_A d _).mpr a⟩

/-- A common point of a positive cycle works at all levels. -/
theorem A_cycle {k p : Nat} (hk : 0 < k) (hp : 0 < p)
    (loop : orbit indexStep p k = k) :
    ∃ i, i < p ∧ ∀ d, 3 ≤ d → orbit indexStep i k % 3^d ∈ A d := by
  obtain ⟨i,hi,all⟩ := cycle_joint ad_hits hk hp loop
  exact ⟨i,hi,fun d hd => (mod_mem_A d _).mpr (all d hd)⟩

theorem A_bound (d : Nat) : (A d).length ^ 20 ≤ 729^20 * (3^d)^19 := by
  have h := count_addresses (Ad d) d (addresses d) (fun k hk => by
    obtain ⟨t,y,le,ho,e⟩ := ad_trace hk
    rw [← e]
    exact address_mem le ho)
  apply Nat.le_trans (Nat.pow_le_pow_left h 20)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d 19]
  exact Nat.mul_le_mul_left _ (address_bound d)

/-- The relative size of the finite levels tends to zero. -/
theorem A_density_zero (m : Nat) :
    ∃ D, ∀ d, D ≤ d → m * (A d).length < 3^d := by
  refine ⟨(m*729)^20,fun d hd => density_bound (A_bound d) ?_⟩
  exact Nat.lt_of_le_of_lt hd (Nat.lt_pow_self (by decide))

/-- Uniform over all intervals [a,a+n), including a = 0. -/
theorem adaptive_bound (a n : Nat) :
    countIn Adaptive a n ^ 20 ≤ 4374^20 * n^19 :=
  interval_bound Adaptive Ad (fun _ _ hd => adaptive_projects hd)
    (fun d _ => A_bound d) a n

theorem adaptive_density_zero (m : Nat) :
    ∃ N, ∀ n, N ≤ n → ∀ a, m * countIn Adaptive a n < n :=
  ⟨(m*4374)^20+1,fun n hn a => density_bound (adaptive_bound a n) hn⟩

end Collatz.Sparse
