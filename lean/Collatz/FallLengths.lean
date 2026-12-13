import Collatz.DigitCover
import Collatz.BinaryRoot

/-!
# Fix the extra time and vary the bit length

Choose $s\ge1$ extra steps and $g\ge1$ bits of precision. We want a $k$-bit
start $x$ with just one even input in $k+s$ steps and

$$
x+1>2^k-2^{k-g}.
$$

Call this a hit (`WordGrowth.Near`), with $k-g$ truncated at zero as in Lean.
We count the bit lengths $k$ with no hit. The point is to bound the maximum at
fixed time (`WordGrowth.M`) for most lengths.

First we need a way to make a divisibility test pass. Suppose $A$
is odd and $A3^a+B$ already vanishes modulo $2^{n+3}$. Adding
$2^{n+1}$ to the exponent toggles the next bit of the sum by
`PowerLift.period`. Repeating this lets us choose the next $L$ bits
of the exponent. Every higher bit can then be chosen freely.
-/

namespace Collatz.WordGrowth

/-- Some $k$-bit start near the top of its band has just one even input through
$k+s$ steps. Larger $g$ requires a closer start. -/
def Near (g s k : Nat) : Prop :=
  ∃ x, bits k x ∧ 2^k < x+1+2^(k-g) ∧ falls (k+s) x = 1

theorem power_stable {n A B a : Nat} (hit : 2^(n+3) ∣ A*3^a+B) (q : Nat) :
    2^(n+3) ∣ A*3^(a+2^(n+1)*q)+B := by
  induction q with
  | zero => simpa
  | succ q ih =>
    obtain ⟨u,_,e⟩ := PowerLift.period n
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add 3, e, ← Nat.mul_assoc,
        Nat.mul_add,Nat.mul_one,Nat.add_right_comm,Nat.mul_left_comm]
    exact Nat.dvd_add ih (Nat.dvd_mul_right _ _)

theorem choose_digits {n A B a : Nat} (odd : A%2 = 1)
    (hit : 2^(n+3) ∣ A*3^a+B) (L : Nat) :
    ∃ d, d < 2^L ∧ ∀ q,
      2^(n+3+L) ∣ A*3^(a+2^(n+1)*d+2^(n+1+L)*q)+B := by
  induction L with
  | zero =>
    refine ⟨0,by decide,fun q => ?_⟩
    simpa using power_stable hit q
  | succ L ih =>
    obtain ⟨d,hd,h⟩ := ih
    let z := a+2^(n+1)*d
    obtain ⟨v,hv⟩ : 2^(n+3+L) ∣ A*3^z+B := by simpa [z] using h 0
    obtain ⟨u,hu,e⟩ := PowerLift.period (n+L)
    rw [show n+L+1 = n+1+L by omega, show n+L+3 = n+3+L by omega] at e
    have inc : A*3^(z+2^(n+1+L))+B = 2^(n+3+L)*(v+A*3^z*u) := by
      rw [Nat.pow_add,e, ← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.add_right_comm,
          hv,Nat.mul_left_comm,← Nat.mul_add]
    have step : (A*3^z*u)%2 = 1 := by
      rw [Nat.mul_mod,hu,Nat.mul_mod A,odd,odd_three_pow]
    have extend : ∃ j, j < 2^(L+1) ∧
        2^(n+3+(L+1)) ∣ A*3^(a+2^(n+1)*j)+B := by
      rw [Nat.pow_succ 2 L, ← Nat.add_assoc,Nat.pow_succ 2 (n+3+L)]
      by_cases even : 2 ∣ v
      · exact ⟨d,by omega,hv ▸ Nat.mul_dvd_mul_left _ even⟩
      · refine ⟨d+2^L,by omega,?_⟩
        rw [Nat.mul_add,← Nat.add_assoc,← Nat.pow_add,inc]
        exact Nat.mul_dvd_mul_left _ (by omega)
    obtain ⟨j,lj,test⟩ := extend
    refine ⟨j,lj,fun q => ?_⟩
    rw [show n+3+(L+1) = n+(L+1)+3 by omega] at test ⊢
    rw [show n+1+(L+1) = n+(L+1)+1 by omega]
    exact power_stable test q

/-!
## Choosing where to put the fall

Set $r=N+g$ with $N\ge3$. Put the fall after $a=k-r$ rises.
For the start $x+1=2^a d$, all we need is
$$
   2^r-2^N < d < 2^r,\qquad 2^{r+s}\mid d3^a+1 .
$$
First solve for the low $N$ bits of $d$ by `binaryRoot`. Set all
the higher $g$ bits of $d$ to one to get the required size.
The low $N$ bits of the divisibility test still hold. It remains
to make the next $g+s$ bits vanish, precisely the job of
`choose_digits`. Increasing the exponent $a$ increases $k$ by
the very same amount.
-/

theorem near_intro {N g s a d : Nat} (hg : 0 < g) (hs : 0 < s)
    (odd : d%2 = 1) (lo : 2^(N+g) < d+2^N) (hi : d < 2^(N+g))
    (dv : 2^(N+g+s) ∣ d*3^a+1) : Near g s (a+(N+g)) := by
  let x := 2^a*d-1
  have pos := Nat.mul_pos (Nat.two_pow_pos a) (by omega : 0 < d)
  have factor : x+1 = 2^a*d := by unfold x; omega
  have below := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos a)
  have above := Nat.mul_lt_mul_of_pos_left lo (Nat.two_pow_pos a)
  rw [Nat.mul_add,← Nat.pow_add,← Nat.pow_add,← factor] at above
  rw [← Nat.pow_add,← factor] at below
  have half : 2^(a+(N+g)) = 2^(a+(N+g)-1)*2 := by
    conv => lhs; rw [show a+(N+g) = a+(N+g)-1+1 by omega,Nat.pow_succ]
  have mid := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a+N ≤ a+(N+g)-1)
  refine ⟨x,⟨by omega,by omega⟩,?_,?_⟩
  · rwa [show a+(N+g)-g=a+N by omega]
  · rw [show a+(N+g)+s=a+1+(N+g+s-1) by omega,single_iff factor odd,
        Nat.sub_add_cancel (by omega),Nat.mul_comm (3^a)]
    exact dv

theorem top_residue (n g a : Nat) :
    ∃ d, d%2 = 1 ∧ 2^(n+3+g) < d+2^(n+3) ∧ d < 2^(n+3+g) ∧
      2^(n+3) ∣ d*3^a+1 := by
  let z := binaryRoot (3^a) 1 (n+3)
  have bound : z < 2^(n+3) := binaryRoot_lt _ _ _
  have odd : z%2 = 1 := root_odd a (n+2)
  let d := z+2^(n+3)*(2^g-1)
  have shift : 2^(n+3+g) = 2^(n+3)*(2^g-1)+2^(n+3) := by
    rw [Nat.pow_add,← Nat.mul_succ,show Nat.succ (2^g-1) = 2^g by have := Nat.two_pow_pos g; omega]
  have dv : 2^(n+3) ∣ d*3^a+1 := by
    unfold d
    rw [Nat.add_mul,Nat.add_right_comm,Nat.mul_comm z,Nat.mul_assoc]
    exact Nat.dvd_add (binaryRoot_dvd (odd_three_pow _) _ _) (Nat.dvd_mul_right _ _)
  refine ⟨d,?_,by unfold d; omega,by unfold d; omega,dv⟩
  unfold d
  rw [Nat.pow_succ' (n:=n+2),Nat.mul_assoc]
  omega

theorem hit_digit {n g s k : Nat} (hg : 0 < g) (hs : 0 < s)
    (hk : n+3+g ≤ k) :
    ∃ i, i < 2^(g+s) ∧ ∀ q, Near g s (k+2^(n+1)*i+2^(n+1+(g+s))*q) := by
  let a := k-(n+3+g)
  obtain ⟨d,odd,lo,hi,dv⟩ := top_residue n g a
  obtain ⟨i,small,ok⟩ := choose_digits odd dv (g+s)
  refine ⟨i,small,fun q => ?_⟩
  have test := ok q
  rw [← Nat.add_assoc] at test
  have hit := near_intro hg hs odd lo hi test
  rwa [show a+2^(n+1)*i+2^(n+1+(g+s))*q+(n+3+g) =
    k+2^(n+1)*i+2^(n+1+(g+s))*q by unfold a; omega] at hit

/-!
## How many bit lengths can miss?

Put $B=2^{g+s}$. We first fix the parity of $k$. At round $i$,
starting from zero, take $N=3+i(g+s)$. The stride $2^{N-2}$
is exactly $2B^i$. Among the $B$ possible next digits at least
one guarantees a hit, whatever the higher digits are. We can
therefore apply the counting principle with $D=B-1$.

In every interval of $2B^j$ consecutive bit lengths starting at
$C\ge 3+g+j(g+s)$, **at most $2(B-1)^j$ lengths miss**.
The proportion is at most $(1-1/B)^j$. The density is over sizes.
We require just one exceptional start of each successful size.
-/

theorem near_count {g s j C : Nat} (hg : 0 < g) (hs : 0 < s)
    (base : 3+g+(g+s)*j ≤ C) (bad : List Nat) (distinct : bad.Nodup)
    (fails : ∀ k ∈ bad, C ≤ k ∧ k < C+2*(2^(g+s))^j ∧ ¬Near g s k) :
    bad.length ≤ 2*(2^(g+s)-1)^j := by
  refine DigitCover.count (Nat.two_pow_pos _) (by decide) (DigitCover.one_choice ?_) bad distinct fails
  intro i lt k hk
  have le := Nat.mul_le_mul_left (g+s) (Nat.le_of_lt lt)
  have h := hit_digit (n := (g+s)*i) hg hs (by omega : (g+s)*i+3+g ≤ k)
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_succ, ← Nat.pow_succ', ← Nat.pow_succ',
      show Nat.succ ((g+s)*i+(g+s))=(g+s)*i+1+(g+s) by omega]
  exact h

/-!
## One start works at every earlier deadline

Suppose a start has only one fall through step $k+s$. It must
already have fallen by step $k+1$, so it works for every offset
$v=1,\ldots,s$. The product lower bound for each of these times
now yields
$$
 (1-2^{-g})\frac{3^{k+v-1}}{2^v} \le M(k,k+v).
$$
Compare this with the upper bound after one compulsory fall.
The lower and upper estimates can be made arbitrarily close in
relative terms for almost all bit lengths.

The finite inequalities below use only integers. To see the limiting
statement, first fix $g$ and $s$. The proportion missed can be made
arbitrarily small by increasing $j$ and covering large intervals by
blocks of the resulting fixed length. Then let $g$ grow.
-/

theorem earlier_near {g s k v : Nat} (near : Near g s k) (pos : 0 < v) (le : v ≤ s) :
    Near g v k := by
  obtain ⟨x,sz,hi,count⟩ := near
  have comp := compulsory sz.2 (by omega : k < k+v)
  rw [show k+s=k+v+(s-v) by omega,falls_add] at count
  exact ⟨x,sz,hi,by omega⟩

theorem near_lower {g s k : Nat} (hg : g ≤ k) (hk : 0 < k) (near : Near g s k) :
    (2^g-1)*3^(k+s-1) ≤ 2^(g+s)*M k (k+s) := by
  obtain ⟨x,sz,hi,count⟩ := near
  have scale : 2^(k-g)*(2^g-1) ≤ x := by
    have eq : 2^(k-g)*2^g = 2^k := by rw [← Nat.pow_add,Nat.sub_add_cancel hg]
    rw [Nat.mul_sub,eq,Nat.mul_one]
    omega
  have h := TwoSided.backward (k+s) x
  have hc := split_count (k+s) x
  rw [show oddCount (k+s) x=k+s-1 by omega] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k-g))
  rw [← Nat.mul_assoc,Nat.mul_comm _ (3^_), ← Nat.mul_assoc (2^(k-g)) (2^(g+s)),
      ← Nat.pow_add, show k-g+(g+s)=k+s by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left _ scale)
    (Nat.le_trans h (Nat.mul_le_mul_left _ ((maximum hk _).2 _ sz)))

/-- The maximum at every time from $k+1$ through $k+s$ lies between the displayed
bounds. The lower estimate loses a fraction $2^{-g}$ from the leading term. -/
def Close (g s k : Nat) : Prop :=
  ∀ v, 0 < v → v ≤ s →
    (2^g-1)*3^(k+v-1) ≤ 2^(g+v)*M k (k+v) ∧
      2^v*(M k (k+v)+1) ≤ 3^(v-1)*(3^k+1)

theorem close_count {g s j C : Nat} (hg : 0 < g) (hs : 0 < s)
    (base : 3+g+(g+s)*j ≤ C) (bad : List Nat) (distinct : bad.Nodup)
    (fails : ∀ k ∈ bad, C ≤ k ∧ k < C+2*(2^(g+s))^j ∧ ¬Close g s k) :
    bad.length ≤ 2*(2^(g+s)-1)^j := by
  refine near_count hg hs base bad distinct ?_
  intro k mem
  obtain ⟨lo,hi,no⟩ := fails k mem
  refine ⟨lo,hi,fun h => no ?_⟩
  intro v pos le
  refine ⟨near_lower (by omega) (by omega) (earlier_near h pos le),?_⟩
  have u := later_upper (by omega : 0 < k) (v-1)
  rwa [show v-1+1=v by omega, show k+1+(v-1)=k+v by omega] at u

end Collatz.WordGrowth
