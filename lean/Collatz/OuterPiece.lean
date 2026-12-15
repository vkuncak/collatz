import Collatz.WindowSpace

/-!
# Spending time to save memory

At $t=\lfloor1.5k\rfloor$ there is room for a different
trade. First enumerate one leading word up to cost
$R=\lfloor3k/5\rfloor$. Keep **one** such word at a time.
The rest has cost at most $(11t+5)/8-R$, so we can
reduce the budget for the four lists
(`DropScan.afterQuota`). The prefix used for the
circular interval now includes the leading word.

The shorter lists have size below $2^{0.254k+5}$.
Multiply the bound on the number of leading words by
the square of the list size. For one set of boundary
counts and lengths, each side then has at most a
constant times $2^{0.925k}$ pairs (`DropScan.smaller_lists`).
This spends more time than the ordinary four-list
calculation at the same cutoff. Even so, its exponent
remains below the reported $0.9288$ for listing all
the possible exceptions.
-/

namespace Collatz.DropScan

open ResidueProduct

variable {p u v w z y : Word} {r q t n k : Nat}

def afterQuota (t r : Nat) := (11*t+36-8*r)/32

theorem outer_quota (h : r≤y.length) (g : passes halfLine 0 0 y) (e : p++v=y)
    (s : Cut r p v) : 0<afterQuota y.length r ∧ cost v≤4*afterQuota y.length r := by
  have l := cost_line y g
  have a : r≤cost p := by
    by_cases b : v=[]
    · rw [b,List.append_nil] at e
      subst p
      unfold cost
      omega
    exact s.2.2 b
  have b : cost y=cost p+cost v := by rw [← e,cost_join]
  unfold afterQuota
  omega

theorem outer_middle (h : r≤y.length) (e : p++joinFour u v w z=y)
    (g : passes halfLine 0 0 y) (s : Cut r p (joinFour u v w z))
    (b : SplitCost (afterQuota y.length r) u v w z) :
    y.length≤2*(p++u++v).length := by
  have m : (p++u++v)++(w++z)=y := by simpa [joinFour] using e
  have l := (pass_pair halfLine 0 0 (p++u++v) (w++z)).mp (by rw [m];exact g)
  have j := cost_line _ l.1
  by_cases d : w++z=[]
  · rw [← m,d,List.append_nil];omega
  have f := s.2.2 (by unfold joinFour; simp [d])
  have a := b.1.2.2 (by rw [List.append_assoc];simp [d])
  have c := b.2.1.2.2 d
  rw [cost_join,cost_join] at j
  unfold afterQuota at a c
  omega

def savedBits (k : Nat) := 3*k/5
def chunkBits (r : Nat) := 25*(r+1)/36+2

theorem smaller_lists (k : Nat) :
    savedBits k ≤ horizon 150 k ∧
    chunkBits (afterQuota (horizon 150 k) (savedBits k)) ≤ 254*k/1000+5 ∧
    chunkBits (savedBits k)+2*chunkBits (afterQuota (horizon 150 k) (savedBits k))
      ≤ 925*k/1000+13 := by
  unfold chunkBits savedBits afterQuota horizon
  omega

end Collatz.DropScan
