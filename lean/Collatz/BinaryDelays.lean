import Collatz.FirstCompanion

/-!
# Keep every original binary digit

When we replace an initial path to spend more time, must
we lose control over the starting number? The operations
so far have a special form. The new source $4x+1$ is the
old binary string followed by 01. The source $2x+1$ is
the old string followed by 1. In each case the number
of appended digits agrees with the extra time spent.

**Theorem.** Suppose $x$ is an odd start reaching $y$ with
$h\ge3$ rises in the minimum time $m$ for that rise count.
For every $d\ge6$ we can append exactly $d$ bits to $x$
in at least two ways so that both new numbers are odd,
have different residues modulo three and reach $y$ with
$h$ rises in $m+d$ steps. Thus at least one new start is
prime to three.

We will first prove a few identities for starts with
two or three initial rises. Each identity gives a common
value where the paths can continue together. In the
following table a 1 is a rise and a 0 is a fall. The words
describe steps taken from the start. They are separate
from the bits of the starting integer.

| Original steps | New steps | New start |
| --- | --- | --- |
| 11 | 1010000 | $32x+17$ |
| 11 | 11000000 | $64x+35$ |
| 111 | 1011000000 | $128x+89$ |

For example, when $x\equiv3\bmod4$ the first two steps
give $(9x+5)/4$. Starting at $32x+17$ we have
$3(32x+17)+1=4(24x+13)$ and $3(24x+13)+1=32(9x+5)/4$.
So two divisions followed by five divisions give the
same result.
-/

namespace Collatz.InverseTime

open WordGrowth

theorem Arrives.swap {x v y h t b d : Nat} (p : Arrives h y t x) (l : b≤t)
    (o : v%2=1) (e : walk (b+d) v=walk b x) (r : oddCount (b+d) v=oddCount b x) :
    Arrives h y (t+d) v := by
  obtain ⟨n,rfl⟩ : ∃ n, t=b+n := ⟨t-b,by omega⟩
  obtain ⟨a,c⟩ := keep_suffix e r n
  rw [show b+n+d=b+d+n by omega]
  exact ⟨o,a.trans p.2.1,c.trans p.2.2⟩

theorem then_step {x a v r b y : Nat} (p : walk a x=v ∧ oddCount a x=r)
    (q : walk b v=y ∧ oddCount b v=1) :
    walk (a+b) x=y ∧ oddCount (a+b) x=r+1 := by
  constructor
  · rw [walk,orbit_add,show orbit T a x=v from p.1]
    exact q.1
  · rw [oddCount_add,p.1,p.2,q.2]

theorem two_rises {x : Nat} (b : x%4=3) : walk 2 x=(9*x+5)/4 ∧ oddCount 2 x=2 := by
  apply then_step (a:=1) (b:=1) (v:=(3*x+1)/2)
  · apply division_step (by omega) (by decide)
    omega
  · apply division_step (by omega) (by decide)
    omega

theorem Arrives.five {x t y h : Nat} (p : Arrives h y t x) (l : 2≤t) (b : x%4=3) :
    Arrives h y (t+5) (32*x+17) := by
  have q := two_rises b
  have w : walk 7 (32*x+17)=(9*x+5)/4 ∧ oddCount 7 (32*x+17)=2 := by
    apply then_step (a:=2) (b:=5) (v:=24*x+13)
    · apply division_step (by omega) (by decide)
      omega
    · apply division_step (by omega) (by decide)
      omega
  exact p.swap l (by omega) (w.1.trans q.1.symm) (w.2.trans q.2.symm)

theorem Arrives.six {x t y h : Nat} (p : Arrives h y t x) (l : 2≤t) (b : x%4=3) :
    Arrives h y (t+6) (64*x+35) := by
  have q := two_rises b
  have w : walk 8 (64*x+35)=(9*x+5)/4 ∧ oddCount 8 (64*x+35)=2 := by
    apply then_step (a:=1) (b:=7) (v:=96*x+53)
    · apply division_step (by omega) (by decide)
      omega
    · apply division_step (by omega) (by decide)
      omega
  exact p.swap l (by omega) (w.1.trans q.1.symm) (w.2.trans q.2.symm)

theorem Arrives.seven {x t y h : Nat} (p : Arrives h y t x) (l : 3≤t) (b : x%8=7) :
    Arrives h y (t+7) (128*x+89) := by
  have q : walk 3 x=(27*x+19)/8 ∧ oddCount 3 x=3 := by
    apply then_step (two_rises (show x%4=3 by omega)) (b:=1)
    apply division_step (by omega) (by decide)
    omega
  have w : walk 10 (128*x+89)=(27*x+19)/8 ∧ oddCount 10 (128*x+89)=3 := by
    apply then_step (a:=3) (b:=7) (v:=144*x+101)
    · apply then_step (a:=2) (b:=1) (v:=96*x+67)
      · apply division_step (by omega) (by decide)
        omega
      · apply division_step (by omega) (by decide)
        omega
    · apply division_step (by omega) (by decide)
      omega
  exact p.swap l (by omega) (w.1.trans q.1.symm) (w.2.trans q.2.symm)

/-!
## From two delays to all the later ones

To append $d$ digits to $x$ is to choose a number in
$[2^d x,2^d(x+1))$. Call this property `InverseTime.ExtendsBits`.
Our goal (`InverseTime.TwoExtensions`) asks for two such
numbers at delay $d$ with different residues modulo three.
When we apply $u\mapsto4u+1$ to both, they both gain two
digits and their residues stay different. We only have to
construct one pair for delay six and one for delay seven.
-/

abbrev ExtendsBits (x d u : Nat) := Fibers.inBlock x d u

def TwoExtensions (h y m x d : Nat) :=
  ∃ u v, ExtendsBits x d u ∧ ExtendsBits x d v ∧ u%3≠v%3 ∧
    Arrives h y (m+d) u ∧ Arrives h y (m+d) v

theorem ExtendsBits.two {x d u : Nat} (q : ExtendsBits x d u) :
    ExtendsBits x (d+2) (4*u+1) := by
  unfold ExtendsBits Fibers.inBlock at *
  rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem TwoExtensions.two {h y m x d : Nat} (p : TwoExtensions h y m x d) (z : 0<h) :
    TwoExtensions h y m x (d+2) := by
  obtain ⟨u,v,a,b,c,r,s⟩ := p
  rw [TwoExtensions,← Nat.add_assoc]
  exact ⟨4*u+1,4*v+1,a.two,b.two,by omega,r.two z,s.two z⟩

theorem two_delays {h y m x a d : Nat} (p : TwoExtensions h y m x a)
    (q : TwoExtensions h y m x (a+1)) (z : 0<h) (l : a≤d) : TwoExtensions h y m x d := by
  obtain ⟨n,rfl⟩ : ∃ n, d=a+n := ⟨d-a,by omega⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact p
    | 1 => exact q
    | n+2 => exact (ih n (by omega) (by omega)).two z

theorem TwoExtensions.unit {h y m x d : Nat} (p : TwoExtensions h y m x d) :
    ∃ v, ExtendsBits x d v ∧ v%3≠0 ∧ Arrives h y (m+d) v := by
  obtain ⟨u,v,a,b,c,r,s⟩ := p
  by_cases k : u%3=0
  · exact ⟨v,b,by omega,s⟩
  exact ⟨u,a,k,r⟩

theorem Arrives.special_prefix {h y m x : Nat} (p : Arrives h y m x) (z : 0<h)
    (a : First h y m) (s : specialTarget h y) : 2^h ∣ x+1 := by
  obtain ⟨_,e,r⟩ := p
  have b : oddCount h x=h := by
    rcases s with c|c
    · rwa [a.unique (first_top z c)] at r
    · have g := a.unique (first_half z c)
      subst m
      have f : 3 ∣ 2*y+1 := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤h by omega)) c
      have t := Fibers.prev_fall x h (by omega)
      rw [last_count,t] at r
      omega
  exact (no_falls ..).mp (by simp [falls,b])

/-!
The construction splits according to whether $2x+1$ works
at time $m+1$. Away from the two exceptional classes we
can use it, and it begins with two rises. In the exceptional
classes $x$ itself begins with $h$ rises. Here are the two
suffixes in each case, written as numbers with leading
zeros understood.

| Case | Six bits | Seven bits |
| --- | --- | --- |
| Outside the classes | 21 and 49 | 85 and 99 |
| In the classes | 21 and 35 | 69 and 89 |

The first row works even with just two rises.
-/

theorem companion_bits {h y m x d : Nat} (p : Arrives h y m x) (b : 2≤h)
    (q : Arrives h y (m+1) (2*x+1)) (l : 6≤d) : TwoExtensions h y m x d := by
  have z : 0<h := by omega
  have g : (2*x+1)%4=3 := by have := p.1;omega
  have k : 2≤m+1 := by have := p.odd.any.bound;omega
  apply two_delays _ _ z l
  · have r := ((p.two z).two z).two z
    exact ⟨_,_,by unfold ExtendsBits Fibers.inBlock;omega,by unfold ExtendsBits Fibers.inBlock;omega,by omega,r,q.five k g⟩
  · have r := ((q.two z).two z).two z
    exact ⟨_,_,by unfold ExtendsBits Fibers.inBlock;omega,by unfold ExtendsBits Fibers.inBlock;omega,by omega,r,q.six k g⟩

theorem nonspecial_bits {h y m x d : Nat} (p : Arrives h y m x) (b : 2≤h)
    (a : First h y m) (ns : ¬specialTarget h y) (l : 6≤d) : TwoExtensions h y m x d :=
  companion_bits p b (p.first_six (by omega) a ns).1 l

theorem triple_bits {h y m x d : Nat} (p : Arrives h y m x) (b : 3≤h)
    (r : 8 ∣ x+1) (l : 6≤d) : TwoExtensions h y m x d := by
  have z : 0<h := by omega
  have k : 3≤m := Nat.le_trans b p.odd.any.bound
  apply two_delays _ _ z l
  · have f := ((p.two z).two z).two z
    have g := p.six (by omega) (by omega)
    exact ⟨_,_,by unfold ExtendsBits Fibers.inBlock;omega,by unfold ExtendsBits Fibers.inBlock;omega,by omega,f,g⟩
  · have f := (p.five (by omega) (by omega)).two z
    have g := p.seven k (by omega)
    exact ⟨_,_,by unfold ExtendsBits Fibers.inBlock;omega,by unfold ExtendsBits Fibers.inBlock;omega,by omega,f,g⟩

theorem binary_delays {h y m x d : Nat} (p : Arrives h y m x) (b : 3≤h)
    (a : First h y m) (l : 6≤d) : TwoExtensions h y m x d := by
  by_cases s : specialTarget h y
  · exact triple_bits p b (Nat.dvd_trans (Nat.pow_dvd_pow 2 b)
      (p.special_prefix (by omega) a s)) l
  · exact nonspecial_bits p (by omega) a s l

/-!
## Exercise 18.5

**Statement.** A shortest odd start at depth two may have
only two initial rises. How can we append eleven bits in
two ways in that case, without using a third rise?

<details class="proof" markdown="1">
<summary>Solution</summary>

Use the six-bit suffix 35 first. It comes from the
second line of the step table and leaves the new start
congruent to 3 modulo 4. So we can use the five-bit
suffix 17 next. Their concatenation is 1137. Alternatively
append the five-bit suffix 17, followed by three copies of
01. This gives 1109. The two results differ by 28.
For ten bits it suffices to take the earlier pair of
six-bit suffixes and add two copies of 01 to both.

</details>
-/

theorem binary_two {y m x d : Nat} (p : Arrives 2 y m x) (a : First 2 y m)
    (l : 10≤d) : TwoExtensions 2 y m x d := by
  by_cases s : specialTarget 2 y
  · have z : 0<2 := by decide
    have f : 4 ∣ x+1 := p.special_prefix z a s
    have g := p.six p.odd.any.bound (by omega)
    have q := p.five p.odd.any.bound (by omega)
    apply two_delays _ _ z l
    · have r := ((p.two z).two z).two z
      have b : TwoExtensions 2 y m x 6 :=
        ⟨_,_,by unfold ExtendsBits Fibers.inBlock;omega,by unfold ExtendsBits Fibers.inBlock;omega,by omega,r,g⟩
      exact (b.two z).two z
    · have r := ((q.two z).two z).two z
      have t := g.five (by omega) (by omega)
      exact ⟨_,_,by unfold ExtendsBits Fibers.inBlock;omega,by unfold ExtendsBits Fibers.inBlock;omega,by omega,r,t⟩
  exact nonspecial_bits p (by decide) a s (by omega)

/-!
## The pair of possible failures

There is a useful consequence even when $h=2$.
For a target outside the two exceptional classes,
every delay from six onwards works with an odd source
prime to three. For smaller delays the six-row table
in the previous lesson gives all but one pair.
If two delays from the unrestricted minimum fail the
coprimality test, their sum is exactly five.
-/

theorem paired_gaps {h y m i j : Nat} (b : 2≤h) (a : First h y m) (ns : ¬specialTarget h y)
    (l : i<j) (p : ¬UnitStart h y (m+i)) (q : ¬UnitStart h y (m+j)) : i+j=5 := by
  obtain ⟨x,o,e,r⟩ := a.1
  have v : Arrives h y m x := ⟨o,e,r⟩
  have k : j<6 := by
    apply Nat.lt_of_not_ge
    intro t
    obtain ⟨w,_,u,g⟩ := (nonspecial_bits v b a ns t).unit
    exact q (g.unit u)
  have := v.failed_row (by omega) a ns (by omega) p
  have := v.failed_row (by omega) a ns k q
  omega

end Collatz.InverseTime
