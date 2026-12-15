import Collatz.ScorePrefix

/-!
# Count all later survivors with one finite calculation

For each residue surviving $m$ steps let $s$ be its
score. Of the two lifts to $m+1$ bits, one scores $s+2$,
the other $s-3$. Discard the second if $s\le3$
(`Score.lifts`). We never need to store the residues.

Give a survivor weight $F(s)=2(s+2)$ (`Score.fuel`).
For $s>0$ its children's weights add to at most
$2F(s)-2$ (`Score.balance`). Far from the boundary the
two changes are $+4$ and $-6$. Near zero the
discarded term would have been nonnegative.

Let $p_m$ be the fraction of all $m$-bit residues that
survive. Divide the total weight by $2^m$ to obtain
$A_m$ (so discarded words count as zero). For $m>0$,
$$
                   p_m+A_{m+1}\le A_m .
$$
Thus **the sum of the survival fractions over any finite
range starting at depth $m$ is at most $A_m$**. The fact
that later tests share their early steps is built into
the estimate.

The tree recursion (`Score.tree`) computes the numerator
of $A_m$ from just depth and score. Simplifying equal
subproblems once gives the exact checks
$A_{28}<0.553$, $A_{59}<0.170$ and $A_{92}<0.059$
(`Score.tree28`, `Score.tree59`, `Score.tree92`).
These three depths correspond to the three thresholds in the overview. No native
computation is used.

## Exercise 54.1

**Statement.** Let $S$ be any finite set of flagged inputs
at least $2^{n+4}$, $n\ge1$. Show that their reciprocals
sum to at most $0.71A_n$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Each $x$ of test length $m$ contributes at most
$1/(j2^m)$, using the split in the previous section.
At a fixed upper part $j$ there are at most $2^m p_m$
possible lower parts. Thus the sum at this length is
at most $p_m\sum_{j=16}^{31}1/j < 0.71p_m$ if $p_m>0$.
Sum the inequality from depth $n$ to the largest depth
present. The [Mathlib proof](results.html#r-score-tree)
makes this estimate without a bound on the largest input.

</details>
-/

namespace Collatz.Score

def branch (f : Nat → Nat) (s : Nat) : Nat :=
  f (s+2) + (if 3 < s then f (s-3) else 0)

def charge (f : Nat → Nat) (n x : Nat) :=
  if live n x then f (points n x) else 0

theorem lifts (f : Nat → Nat) (n x : Nat) :
    charge f (n+1) x + charge f (n+1) (x+2^n) = charge (branch f) n x := by
  have h : live n (x+2^n) ↔ live n x := by simpa only [Nat.mul_one] using live_lift x n 1
  obtain ⟨l,r⟩ := Modification.binary_lifts n x
  unfold charge
  simp only [live_iff x n, live_iff (x+2^n) n, h]
  by_cases p : live n x
  · have q : 3*n ≤ 5*oddCount n x := by
      by_cases e : n=0
      · omega
      exact Nat.le_of_lt (p n (by omega) (by omega))
    have u : (walk n x % 2 = 0 ∨ walk n x % 2 = 1) := by omega
    simp only [p,true_and, ↓reduceIte, branch, points]
    have parent : 5 * oddCount n x - 3*n + 2 = 5 * (oddCount n x + 1) - 3*(n+1) := by omega
    have other : 5 * oddCount n x - 3*n - 3 = 5 * oddCount n x - 3*(n+1) := by omega
    have test : 3 < 5 * oddCount n x - 3*n ↔ 3*(n+1) < 5 * oddCount n x := by omega
    have next : 3*(n+1) < 5 * (oddCount n x+1) := by omega
    simp only [l,r,parent,other,test]
    rcases u with u|u <;>
      simp only [u,Nat.sub_zero,Nat.sub_self,Nat.add_zero,next,↓reduceIte]
    exact Nat.add_comm _ _
  simp [p]

def fuel (s : Nat) := 2*(s+2)

theorem balance {s : Nat} (pos : 0 < s) : branch fuel s + 2 ≤ 2*fuel s := by
  simp only [branch,fuel]
  split <;> omega

def tree : Nat → Nat → Nat
  | 0, s => fuel s
  | n+1, 0 => tree n 2
  | n+1, 1 => tree n 3
  | n+1, 2 => tree n 4
  | n+1, 3 => tree n 5
  | n+1, s+4 => tree n (s+6) + tree n (s+1)

theorem tree_succ (n : Nat) : tree (n+1) = branch (tree n) := by
  funext s
  match s with
  | 0 | 1 | 2 | 3 => rfl
  | s+4 => simp [branch,tree,show 3 < s+4 by omega]

set_option maxHeartbeats 500000 in
theorem tree28 : tree 28 0 = 148356552 := by
  simp (config := {maxSteps:=20000}) only [tree, fuel, Nat.reduceAdd, Nat.reduceMul]

set_option maxHeartbeats 800000 in
theorem tree59 : tree 59 0 = 97512420865060320 := by
  simp (config := {maxSteps:=100000}) only [tree, fuel, Nat.reduceAdd, Nat.reduceMul]

set_option maxHeartbeats 950000 in
theorem tree92 : tree 92 0 = 288671279554695659971868762 := by
  simp (config := {maxSteps:=180000}) only [tree, fuel, Nat.reduceAdd, Nat.reduceMul]

end Collatz.Score
