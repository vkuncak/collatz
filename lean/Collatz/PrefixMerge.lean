import Collatz.Prefix
import Collatz.Lift
import Collatz.Adjacent

/-!
# Pruning a whole family of mergers before splitting binary classes

Write $x+1=2^a u$ with $u$ odd and $a>0$. When $3^a u\equiv1\bmod4$, two
halvings follow the first odd run. The walks from $x$ and $x-1$ then agree at
time $a+2$ (`Prefix.merge_previous`). For example, from 3 and 2 the values at
time four are both 2. A single test can thus remove a whole branch of the
search.

Otherwise the sieve (`Prefix.sieve`) resumes the progression check at time
$a+2$ on the appropriate residue of $u$ modulo 4. The starting value used for
comparison is still $x$.

The kernel evaluates this sieve (`Prefix.checked22`). Its soundness theorem
(`Prefix.sieve_sound`) then gives convergence through $2^{22}$ for the
shortcut and ordinary maps (`Prefix.reaches22` and `Prefix.ordinary22`). The
separate native driver uses a faster evaluator with an additional trust
assumption. The same soundness proof applies to either evaluator.
-/

namespace Collatz.Prefix

/-- This is also a synchronized merger, as used by binary sieves.
The previous integer first halves to the shorter-run source. -/
theorem merge_previous {x a u : Nat} (eq : x+1 = 2^a*u)
    (odd : u%2 = 1) (pos : 0 < a) (ee : (3^a*u)%4 = 1) :
    walk (a+2) x = walk (a+2) (x-1) := by
  have even : (x-1)%2 = 0 := by
    cases a with
    | zero => omega
    | succ a =>
      rw [Nat.pow_succ',Nat.mul_assoc] at eq
      omega
  have e := (adjacent_lower_iff eq odd pos).mpr ee
  change _ = walk (a+1) (T (x-1))
  rw [show T (x-1) = (x-1)/2 by rw [T, ite_eq_left even]]
  exact e

/-- Skip the entire class if it merges. Otherwise use the shared
affine image after a+2 steps and split only the remaining bits. -/
def seed (fuel k a b : Nat) : Bool :=
  let r := 2^a*b-1
  let d := 2^(a+2)
  (3^a*b%4 == 1) ||
    tree fuel (k-(a+2)) r d (walk (a+2) r) (3^oddCount (a+2) r)

/-- Check the binary tree of possible starts, giving each unresolved tail a finite
allowance of extra steps. -/
def sieve (fuel k : Nat) : Bool :=
  (List.range (k-1)).all fun i =>
    seed fuel k (i+2) 1 && seed fuel k (i+2) 3

private theorem seed_sound {x fuel k a u : Nat}
    (bound : x+1 ≤ 2^k)
    (eq : x+1 = 2^a*u) (odd : u%2 = 1) (pos : 0 < a)
    (ok : seed fuel k a (u%4) = true) (keep : omitted x ≠ true) :
    walk (a+2) x = walk (a+2) (x-1) ∨ ∃ t, walk t x < x := by
  simp only [seed, Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with merge | check
  · apply Or.inl
    apply merge_previous eq odd pos
    rw [Nat.mul_mod, Nat.mod_mod] at merge
    rw [Nat.mul_mod, merge]
  right
  let m := u/4
  let r := 2^a*(u%4)-1
  have e : r+2^(a+2)*m = x := by
    have e : 2^a*u = 2^a*(u%4) + 2^(a+2)*m := by
      rw [Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add]
      exact congrArg (2^a * ·) (show u = u%4 + 2^2*m by unfold m; omega)
    unfold r
    have p := Nat.mul_pos (show 0 < 2^a from Nat.pow_pos (by decide))
      (show 0 < u%4 by omega)
    omega
  have sm : m < 2^(k-(a+2)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(a+2))
    rw [← Nat.pow_add]
    have le := Nat.pow_le_pow_right (n := 2) (by decide)
      (show k ≤ a+2+(k-(a+2)) by omega)
    omega
  have c := tree_sound check m sm (by rw [e]; exact keep)
  rw [e, ← (walk_lift (a+2) r m).1, e] at c
  obtain ⟨t,lt⟩ := c
  exact ⟨a+2+t, by rw [show walk (a+2+t) x = walk t (walk (a+2) x) from
    orbit_add T _ _ _]; exact lt⟩

/-- Strong induction only invokes smaller positive inputs. For very long
runs a seed can harmlessly check a few extra representatives. -/
theorem sieve_sound {fuel k : Nat} (ok : sieve fuel k = true) :
    ∀ x, 0 < x → x ≤ 2^k → Reaches T x 1 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx le
    by_cases one : x = 1
    · exact ⟨0,one⟩
    by_cases om : omitted x = true
    · obtain ⟨p,hp,lt,r⟩ := smaller_parent (by omega) om
      exact from_smaller r (ih p lt hp (by omega))
    have drop (h : ∃ t, walk t x < x) : Reaches T x 1 := by
      obtain ⟨t,lt⟩ := h
      exact Reaches.trans (show Reaches T x (walk t x) from ⟨t,rfl⟩)
        (ih _ lt (walk_pos hx _) (by omega))
    by_cases cls : x%4 = 3
    case neg =>
      apply drop
      by_cases ev : x%2 = 0
      · exact ⟨1, by change T x < x; rw [T, ite_eq_left ev]; omega⟩
      · exact ⟨2, by change T (T x) < x; unfold T; split <;> split <;> omega⟩
    have bound : x+1 ≤ 2^k := by
      cases k with
      | zero => simp at le; omega
      | succ k => rw [Nat.pow_succ] at le ⊢; omega
    obtain ⟨i,u,h,odd⟩ := split_twos_odd (x := (x+1)/4) (by omega)
    have eq : x+1 = 2^(i+2)*u := by
      rw [Nat.pow_add, Nat.mul_right_comm, ← h]; omega
    have hi : i+2 ≤ k := by
      apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
      have h' := Nat.mul_le_mul_left (2^(i+2)) (show 1 ≤ u by omega)
      rw [Nat.mul_one] at h'
      omega
    have c := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
    have good : seed fuel k (i+2) (u%4) = true := by
      rw [Bool.and_eq_true] at c
      rcases (show u%4=1 ∨ u%4=3 by omega) with e | e
      · rw [e]; exact c.1
      · rw [e]; exact c.2
    rcases seed_sound bound eq odd (by omega) good om with merge | smaller
    · exact reaches_one_of_merger merge (ih _ (by omega) (by omega) (by omega))
    · exact drop smaller

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 5000 in
theorem checked22 : sieve 400 22 = true := by decide +kernel

theorem reaches22 (x : Nat) (hx : 0 < x) (le : x ≤ 2^22) : Reaches T x 1 :=
  sieve_sound checked22 x hx le

theorem ordinary22 (x : Nat) (hx : 0 < x) (le : x ≤ 2^22) : Reaches ordinary x 1 :=
  (reaches_one_iff x).mpr (reaches22 x hx le)

end Collatz.Prefix
