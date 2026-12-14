import Collatz.ClassImage
import Collatz.Dynamics
import Collatz.ClockMaximum

/-!
# Does restricting the starting class restrict later heights?

The class $C=\{128m+83:m\ge0\}$ has a special one-step image.
The previous inverse (`ClassImage.right`) covers exactly the
targets other than $1\bmod3$. After **two** landings every index
is back in play (`ClassImage.two`). In fact $F^j(C)=\mathbb N_0$
for each $j\ge2$ (`ClassImage.all_after_two`).

Here is how to prepend two jumps to an arbitrary target $k$.
We only need an intermediate $y\not\equiv1\bmod3$ with $F(y)=k$.
For $k\not\equiv2\bmod3$ take $y=262144k+194180$,
the eighteen-halving branch (`index_section`). Otherwise put
$k=3m+2$. Both $128m+116$ and $4096m+3716$ lead to $k$ by
the branch lifting rule (`index_branch`). Their remainders
$2m+2$ and $m+2$ modulo three cannot both be one.

This is a statement about the set of possible starts. It gives
no reason for an individual trajectory to visit $C$. In a question
about maximum height we should keep a size bound on the source.
The two prepended jumps can change that size substantially.
-/

namespace Collatz.ClassImage

/-- A section predecessor which is itself reachable in one step
from 83 modulo 128. -/
theorem predecessor (k : Nat) :
    ∃ y, y%3 ≠ 1 ∧ indexStep y = k := by
  by_cases e : k%3 = 2
  · let m := k/3
    have form : k = 2+3*m := by unfold m; omega
    by_cases r : (116+128*m)%3 = 1
    · refine ⟨3716+4096*m, ?_, ?_⟩
      · rw [Nat.add_mod, Nat.mul_mod] at r ⊢
        have h := Nat.mod_lt m (by decide : 0<3)
        omega
      rw [form]
      exact (index_branch 3716 m (by decide) (by decide)).2
    · refine ⟨116+128*m, r, ?_⟩
      rw [form]
      exact (index_branch 116 m (by decide) (by decide)).2
  · exact ⟨262144*k+194180, by rw [Nat.add_mod, Nat.mul_mod]; omega, (index_section k).2⟩

/-- Every index occurs after exactly two unmodified landings from the class. -/
theorem two (k : Nat) : ∃ m, indexStep (indexStep (128*m+83)) = k := by
  obtain ⟨y,r,h⟩ := predecessor k
  exact ⟨inverse y, by rw [right r, h]⟩

theorem all_after_two (k n : Nat) :
    ∃ m, orbit indexStep (n+2) (128*m+83) = k := by
  induction n generalizing k with
  | zero => exact two k
  | succ n ih =>
    obtain ⟨y,h⟩ := index_surjective k
    obtain ⟨m,e⟩ := ih y
    exact ⟨m, by rw [show n+1+2=n+2+1 by omega,orbit_succ,e,h]⟩

/-!
## The maximum after exactly $j$ landings

Let $M_F(k,j)$ (`ClassImage.indexMax`) be the largest $F^j(i)$
over $k$-bit **indices** $i$. The original starting number
$x=27i+20$ can have either $k+4$ or $k+5$ bits. Denote its
actual bit length by $K$. The $j$ landings cost $t$ shortcut
steps (`landingTime`). Let $b$ count the even inputs in these
steps (`WordGrowth.falls`). Then
$$
 t\le S_b(K),\qquad 27F^j(i)\le T^t(x)\le P_b(K).
$$
Use this with the winning index (`ClassImage.max_witness`).
Different indices can have different $t$, $b$ and $K$. For
example $M_F(5,2)=98$, attained from 30. It represents
$830\to2369\to2666$ in eleven shortcut steps with three
falls. The quotient convention also handles time after reaching
one, since the landing map keeps returning one and $F(0)=0$.
-/

open WordGrowth FallClock

/-- A column indexed by landing depth, with a size constraint on the source index. -/
def indexMax (k j : Nat) := bandMax k (orbit indexStep j)

theorem point_bits {k i : Nat} (hk : 0 < k) (size : bits k i) :
    bits (k+4) (point i) ∨ bits (k+5) (point i) := by
  have half : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  obtain ⟨l,h⟩ := size
  unfold bits point
  rw [show k+4-1=k+3 by omega,show k+5-1=k+4 by omega,
    Nat.pow_add, Nat.pow_add 2 k 4, Nat.pow_add 2 k 5]
  omega

theorem max_witness {k : Nat} (hk : 0 < k) (j : Nat) :
    ∃ i K, bits k i ∧ indexMax k j = orbit indexStep j i ∧
      (K=k+4 ∨ K=k+5) ∧ bits K (point i) ∧
      let t := landingTime (point i) j
      let b := falls t (point i)
      t ≤ latest K b ∧ indexMax k j = walk t (point i) / 27 ∧
        walk t (point i) ≤ peakMax K b := by
  obtain ⟨i,sz,win⟩ := (band_spec hk (orbit indexStep j)).1
  obtain ⟨K,d,h⟩ : ∃ K, (K=k+4 ∨ K=k+5) ∧ bits K (point i) := by
    rcases point_bits hk sz with a|a
    · exact ⟨_,.inl rfl,a⟩
    · exact ⟨_,.inr rfl,a⟩
  have pos : 0<K := by omega
  refine ⟨i,K,sz,win,d,h,(latest_iff pos _ _).mpr ⟨_,h,Nat.le_refl _⟩,?_,
    (peak_spec pos _).2 _ _ h rfl⟩
  exact win.trans ((index_orbit i j).trans
    (congrArg (fun v => v/27) (landing_sample (point i) j)))

theorem five_bit_index :
    indexMax 5 2 = 98 ∧ orbit indexStep 2 30 = 98 ∧ indexStep 30 = 87 ∧
    landingTime (point 30) 2 = 11 ∧ falls 11 (point 30) = 3 := by
  decide +kernel

end Collatz.ClassImage
