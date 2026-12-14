import Collatz.GridCut
import Collatz.SlotCount
import Collatz.PeriodTransfer

/-!
# How often must a cycle come close to its minimum?

An upper bound on the minimum promises one small input. To count
how many there must be, pick a threshold $H$ up to twice the
minimum and temporarily double all smaller values. For example
in the list $5,8,4,2$ and with threshold 4, we would look at
$5,8,4,4$. We still use the parity of the **original** input.
The doubled list is simply a device for the proof.

More generally let $b(y)$ be any natural number attached to
$y$. We measure the value $2^{b(y)}y$. At an odd input the
added one now contributes with a factor $2^{b(y)}$, so record
the excess $2^{b(y)}-1$ (`LiftCut.extra`). Even inputs cost nothing.
For the doubling rule, the total excess is exactly the number of
odd inputs below $H$ (`smallOdd`).

The key is to change the place where we cut the circle. Subtract
$q b(y)$ from the earlier surplus at each position before taking
a maximum. Then the power of two at the $j$th odd input, including
the initial shift, is bounded by
$$
             2^{\lfloor pj/q\rfloor}\,2^{b(y)}.
$$
For a short example use the five positions of the balanced word
$11010$. Its unshifted scores, before taking the five steps, are
$0,-2,-4,-1,-3$. The maximum is at position zero. Mark positions
zero and three as small. Subtracting $q=3$ from their scores
gives $-3,-2,-4,-4,-3$. We now cut at position one. The rotated
word $10101$ has odd steps at $0,2,4$. The two marked ones are
each exactly one place later than their ordinary bounds $1,3$.
This illustrates how the extra copies arise.

The proof below is purely about natural numbers. The companion
Mathlib proof sums the resulting bounds.
-/

namespace Collatz.LiftCut

open SlotCount FloorRank

def extra (b : Nat → Nat) (y : Nat) := y%2 * (2^(b y)-1)
def bill (b : Nat → Nat) (n x : Nat) := total (fun i => extra b (walk i x)) n
def liftAt (H y : Nat) := if y<H then 1 else 0
def smallOdd (H n x : Nat) :=
  count (fun i => walk i x%2=1 ∧ walk i x<H) n

theorem bill_low (H n x : Nat) : bill (liftAt H) n x = smallOdd H n x := by
  unfold bill smallOdd count
  congr 1
  funext i
  unfold extra liftAt
  by_cases low : walk i x<H
  · by_cases odd : walk i x%2=1
    · simp [low,odd]
    · simp [low,show walk i x%2=0 by omega]
  · simp [low]

theorem doubled {H y : Nat} (hy : H≤2*y) : H≤2^liftAt H y*y := by
  unfold liftAt
  split <;> simp <;> omega

theorem bill_add (b : Nat → Nat) (s t x : Nat) :
    bill b (s+t) x=bill b s x+bill b t (walk s x) := by
  induction t with
  | zero => simp [bill,total]
  | succ t ih =>
    have v : walk t (walk s x)=walk (s+t) x := (orbit_add T _ _ _).symm
    change bill b (s+t) x+extra b (walk (s+t) x)=
      bill b s x+(bill b t (walk s x)+extra b (walk t (walk s x)))
    rw [v,ih,Nat.add_assoc]

theorem bill_rotate {x N : Nat} (cyc : walk N x=x) (b : Nat → Nat) (i : Nat) :
    bill b N (walk i x)=bill b N x := by
  have k := bill_add b i N x
  rw [Nat.add_comm i,bill_add,cyc] at k
  omega

def Ahead (b : Nat → Nat) (p q N x : Nat) : Prop :=
  ∀ t, t≤N → q*(t+b x) ≤ p*oddCount t x + q*b (walk t x)

theorem rotate {x N p q : Nat} (cyc : walk N x=x) (slope : q*N=p*oddCount N x)
    (b : Nat → Nat) :
    ∃ i, i≤N ∧ walk N (walk i x)=walk i x ∧ oddCount N (walk i x)=oddCount N x ∧
      Ahead b p q N (walk i x) := by
  let f (t : Nat) := (↑(q*t):Int)-↑(p*oddCount t x)-↑(q*b (walk t x))
  have per (i : Nat) : f (N+i)=f i := by
    have l : walk (N+i) x=walk i x := by
      rw [show walk (N+i) x=walk i (walk N x) from orbit_add T _ _ _,cyc]
    unfold f
    rw [oddCount_add,cyc,Nat.mul_add,Nat.mul_add,slope,l]
    omega
  obtain ⟨i,hi,h⟩ := GridCut.peak f N per
  have e := Anchor.rotate cyc i
  refine ⟨i,hi,e.1,e.2.1,fun t ht => ?_⟩
  have a := h t ht
  unfold f at a
  rw [oddCount_add,Nat.mul_add,Nat.mul_add,
    show walk (i+t) x=walk t (walk i x) from orbit_add T _ _ _] at a
  rw [Nat.mul_add]
  omega

theorem position {b : Nat → Nat} {x p q N t : Nat} (a : Ahead b p q N x)
    (hq : 0<q) (lt : t≤N) :
    2^(t+b x) ≤ 2^(p*oddCount t x/q)*2^b (walk t x) := by
  have h := a t lt
  have v : t+b x ≤ (p*oddCount t x+q*b (walk t x))/q :=
    (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; exact h)
  rw [Nat.add_mul_div_left _ _ hq] at v
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) v

/-!
## Reading the small inputs on the original cycle

Let $M$ be a lower bound on the cycle. Every input $y$ with
$2y<3M$ follows an even step. It cannot itself be even, since
then $T(y)<M$. Hence these inputs are local minima. If in
addition $3y+1<4M$, an odd step followed by a halving would
fall below $M$. So the input is 3 modulo 4.

There is one further restriction if we know that all positive
starts below $M$ reach 1. An input $y$ equal to 2 modulo 3 would
have the positive preimage $(2y-1)/3<M$. That preimage could
lie outside the cycle, which is why we need the coverage
assumption here.
-/

theorem low {M x N i : Nat} (c : MinCycle x N) (floor : M≤x)
    (small : 2*walk i x<3*M) :
    walk i x%2=1 ∧ ∃ t, walk t x%2=0 ∧ T (walk t x)=walk i x := by
  have after (j : Nat) : M≤T (walk j x) := by
    have k := Nat.le_trans floor (c.lower (j+1))
    rwa [show walk (j+1) x=T (walk j x) from orbit_succ T j x] at k
  refine ⟨?_,?_⟩
  · have a := after i
    unfold T at a
    split at a <;> omega
  · let t := i+(N-1)
    have pos := c.pos
    have prev : T (walk t x) = walk i x := by
      rw [← show walk (t+1) x=T (walk t x) from orbit_succ T t x,
        show t+1=N+i by unfold t; omega,
        show walk (N+i) x=walk i (walk N x) from orbit_add T _ _ _,c.loop]
    refine ⟨t,?_,prev⟩
    have a := Nat.le_trans floor (c.lower t)
    unfold T at prev
    split at prev <;> omega

theorem low_four {M x N i : Nat} (c : MinCycle x N) (floor : M≤x)
    (small : 3*walk i x+1<4*M) :
    walk i x%4=3 := by
  have odd := (low (i:=i) c floor (by omega)).1
  have a := Nat.le_trans floor (c.lower (i+1+1))
  rw [show walk (i+1+1) x=T (T (walk i x)) by
    simp only [walk,orbit_succ]] at a
  simp only [T,odd,show ¬(1:Nat)=0 by decide,ite_false] at a
  split at a <;> omega

theorem low_three {M x N i : Nat} (c : MinCycle x N) (large : 2048≤M)
    (floor : M≤x) (verified : LapPeriod.Below M) (small : 2*walk i x<3*M) :
    walk i x%3=1 := by
  have above (n : Nat) := Nat.le_trans (Nat.le_trans large floor) (c.lower n)
  have unit := ((Windows.on_cycle c.pos c.loop above).1 i).2
  apply Classical.byContradiction
  intro bad
  let y := walk i x
  have a : 2048≤y := above i
  have r : y%3=2 := by unfold y; omega
  let z := (2*y-1)/3
  have pred : T z=y := by unfold z T; split <;> omega
  have reaches := verified z (by unfold z; omega)
    (by change 2*y<3*M at small; unfold z; omega)
  obtain ⟨t,ht⟩ := reaches
  change walk t z=1 at ht
  cases t with
  | zero => change z=1 at ht; unfold z at ht; omega
  | succ t =>
    change walk t (T z)=1 at ht
    rw [pred] at ht
    have v := above (i+t)
    rw [show walk (i+t) x=walk t y from orbit_add T _ _ _,ht] at v
    omega

theorem seven {M x N i : Nat} (c : MinCycle x N) (large : 2048≤M)
    (floor : M≤x) (verified : LapPeriod.Below M) (small : 3*walk i x+1<4*M) :
    walk i x%12=7 := by
  have a := low_four c floor small
  have b := low_three (i:=i) c large floor verified (by omega)
  omega

/-!
## Are the counted values different?

A lap can in general traverse the same cycle more than once.
For coprime step and odd counts this cannot happen. Suppose a
value appeared again after $r$ steps, where $0<r<p$. Starting
there and counting odd inputs in $pr$ steps in two ways gives
$p\,\mathrm{oddCount}(r)=r q$. This would force $p\mid r$.
-/

theorem copies {x p : Nat} (lap : walk p x=x) (m : Nat) :
    oddCount (m*p) x=m*oddCount p x := by
  induction m with
  | zero => simp [oddCount]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm _ p,oddCount_add,lap,ih,Nat.succ_mul,Nat.add_comm]

theorem distinct {x p q i j : Nat} (lap : walk p x=x) (o : oddCount p x=q)
    (cop : p.Coprime q) (lt : i<j) (early : j<p) :
    walk i x≠walk j x := by
  intro eq
  let r := j-i
  obtain ⟨a,w,_⟩ := Anchor.rotate lap i
  have b : walk r (walk i x)=walk i x := by
    rw [← show walk (i+r) x=walk r (walk i x) from orbit_add T _ _ _,
      show i+r=j by unfold r; omega]
    exact eq.symm
  have v := copies a r
  rw [w,o,Nat.mul_comm r,copies b] at v
  have di : p∣r := cop.dvd_of_dvd_mul_right ⟨_,v.symm⟩
  have le := Nat.le_of_dvd (by unfold r; omega : 0<r) di
  unfold r at le
  omega

/-!
## Higher thresholds

If $H$ may be as large as $2^k$ times the minimum, use $k$
doublings for every input below $H$. Each small odd input now
costs $2^k-1$, even when fewer doublings would have sufficed.
Taking this common price makes the count easy to recover.
-/

def raiseAt (H k y : Nat) := if y<H then k else 0

theorem raised {H k y : Nat} (a : H≤2^k*y) : H≤2^raiseAt H k y*y := by
  unfold raiseAt
  split
  · exact a
  · simp; omega

theorem bill_raised (H k n x : Nat) :
    bill (raiseAt H k) n x=(2^k-1)*smallOdd H n x := by
  induction n with
  | zero => simp [bill,smallOdd,count,total]
  | succ n ih =>
    change bill (raiseAt H k) n x+extra _ (walk n x)=
      (2^k-1)*(smallOdd H n x+if walk n x%2=1 ∧ walk n x<H then 1 else 0)
    rw [ih,Nat.mul_add]
    unfold extra raiseAt
    by_cases low : walk n x<H
    · by_cases odd : walk n x%2=1
      · simp [low,odd]
      · simp [low,show walk n x%2=0 by omega]
    · simp [low]

end Collatz.LiftCut
