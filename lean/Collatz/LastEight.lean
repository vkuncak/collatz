import Collatz.Surplus

/-!
# Eight steps suffice for any rise surplus

We know that any smaller rival must have at least three extra
rises. Suppose it has at most five extra falls. If we delete
its extra time $m=r+f$ from the front, the remaining path has
a positive rise deficit $s$ (`Spread.VisitPair.cut`). The cut
prefix has $r+s$ rises, and therefore at most $5-s$ falls.

Keep just the **last eight** steps of the prefix. If it is
shorter, temporarily insert enough halvings at the front.
The resulting eight steps still contain at least $s+3$ rises.
For a shorter prefix this follows from $r\ge3$. For a longer
one, subtract at most $5-s$ falls from eight.

Call the input to this block $v$. Its last eight bits specify
its word. Adding 256 to $v$ increases the value at the cut by a
power of three divisible by $3^{s+3}$ (`walk_lift`). This is just
the precision needed to recover the offset from Chapter 11
(`Spread.offset_mod`). Thus one table works **for all** $r\ge3$.
-/

namespace Collatz.Spread

open VisitPieces Padded WordGrowth

/-- Test an eight-step input $w$ for a given deficit $s$. Return the
required offset if enough rises occur and the state passes the tests. -/
def eight_test (w s : Nat) : Option Nat :=
  if s+3 ≤ oddCount 8 w then
    let a := (walk 8 w+2^s+6*3^s)%(27*3^s)
    if State.Valid ⟨s,a⟩ ∧ (⟨s,a⟩ : State) ∉ excluded then some a else none
  else none

set_option maxRecDepth 8192 in
private theorem table : ∀ w : Fin 256, ∀ i : Fin 5, eight_test w.val (i.val+1) =
    (if w.val=193 ∧ i.val=0 then some 1 else
     if w.val=199 ∧ i.val=1 then some 5 else none) := by
  decide +kernel

private theorem table_cases {w s a : Nat} (le : w<256) (ps : 0<s) (hi : s≤5)
    (h : eight_test w s=some a) :
    (w=193 ∧ s=1 ∧ a=1) ∨ (w=199 ∧ s=2 ∧ a=5) := by
  obtain ⟨i,rfl⟩ : ∃ i, s=i+1 := ⟨s-1,by omega⟩
  have q : eight_test w (i+1) =
      (if w=193 ∧ i=0 then some 1 else if w=199 ∧ i=1 then some 5 else none) :=
    table ⟨w,le⟩ ⟨i,by omega⟩
  have b := q.symm.trans h
  clear h q
  split at b
  · cases b
    omega
  split at b
  · cases b
    omega
  exact nomatch b

theorem test_eight {x t w k s a : Nat} (p : Spaced t x) (mem : InS x)
    (h : s+3≤oddCount 8 (w+256*k))
    (fits : State.Fits ⟨s,a⟩ t x (walk 8 (w+256*k))) : eight_test w s=some a := by
  have good := State.valid p fits
  have ok : (⟨s,a⟩ : State) ∉ excluded :=
    fun bad => State.reject excludes bad p fits
  have l : s+3≤oddCount 8 w := (walk_lift 8 w k).2 ▸ h
  have eq : walk 8 (w+2^8*k)+2^s=3^s*(x+1)+a := fits.2.2
  rw [(walk_lift _ _ _).1] at eq
  have md := offset_mod mem good eq
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le l
  have change : walk 8 w+3^(oddCount 8 w)*k+2^s+6*3^s =
      walk 8 w+2^s+6*3^s+(27*3^s)*(3^d*k) := by
    rw [hd,Nat.pow_add,Nat.pow_add,show 3^3=27 from rfl]
    ac_rfl
  rw [change,Nat.add_mul_mod_self_left] at md
  simp only [eight_test,l,↓reduceIte,md]
  exact ite_eq_left ⟨good,ok⟩

/-!
## Two surviving low bytes

Only 193 and 199 remain as possible residues of $v$ modulo
256. Their words are $10101001$ and $11101010$. Both start
odd, so any padding is impossible. Both have **exactly**
$s+3$ rises. Equality means that the cut prefix used every
available fall in its last eight steps. All earlier steps
were rises, and the rival used exactly five extra falls.
-/

theorem eight_cases {x t v s : Nat} (p : Spaced t x) (mem : InS x)
    (ps : 0<s) (h : s+3≤oddCount 8 v) (miss : Missing t x (walk 8 v) s) :
    v%2=1 ∧ oddCount 8 v=s+3 ∧ ∃ k,
      (v=193+256*k ∧ s=1 ∧ walk 8 v=3*x+2) ∨
      (v=199+256*k ∧ s=2 ∧ walk 8 v=9*x+10) := by
  have hi : s≤5 := by have := split_count 8 v; omega
  obtain ⟨a,f⟩ := State.encode p miss.1 miss.2
  have eq : walk 8 v+2^s=3^s*(x+1)+a := f.2.2
  obtain ⟨w,k,small,rfl⟩ : ∃ w k, w<256 ∧ v=w+256*k :=
    ⟨v%256,v/256,Nat.mod_lt _ (by decide),(Nat.mod_add_div v 256).symm⟩
  have test := test_eight p mem h f
  have c := table_cases small ps hi test
  have n : oddCount 8 (w+256*k)=oddCount 8 w := (walk_lift 8 w k).2
  clear test
  rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show oddCount 8 193=4 by decide] at n
    exact ⟨by omega,n,k,.inl ⟨rfl,rfl,by omega⟩⟩
  · rw [show oddCount 8 199=5 by decide] at n
    exact ⟨by omega,n,k,.inr ⟨rfl,rfl,by omega⟩⟩

theorem no_padding {x t y m r s : Nat} (p : Spaced t x) (mem : InS x)
    (ps : 0<s) (hr : 3≤r) (h : oddCount m y=r+s)
    (miss : Missing t x (walk m y) s) : 8≤m := by
  by_cases fit : 8≤m
  · exact fit
  let b := 8-m
  have len : 8=b+m := by unfold b; omega
  have a := halving b y
  have hv : s+3 ≤ oddCount 8 (2^b*y) := by
    rw [len,oddCount_add,a.1,a.2,h]
    omega
  have mv : Missing t x (walk 8 (2^b*y)) s := by
    have e : walk 8 (2^b*y)=walk m y := by
      rw [len,walk,orbit_add]
      exact congrArg (walk m) a.1
    rw [e]
    exact miss
  have e := (eight_cases p mem ps hv mv).1
  rw [show b=(b-1)+1 by unfold b; omega,Nat.pow_succ',Nat.mul_assoc] at e
  omega

theorem cut_eight {x t y m r s : Nat} (p : Spaced t x) (mem : InS x)
    (ps : 0<s) (hr : 3≤r) (hi : m≤r+5) (h : oddCount m y=r+s)
    (miss : Missing t x (walk m y) s) :
    m=r+5 ∧ oddCount (r-3) y=r-3 ∧ ∃ k,
      (walk (r-3) y=193+256*k ∧ s=1 ∧ walk m y=3*x+2) ∨
      (walk (r-3) y=199+256*k ∧ s=2 ∧ walk m y=9*x+10) := by
  have enough := no_padding p mem ps hr h miss
  obtain ⟨b,rfl⟩ : ∃ b, m=b+8 := ⟨m-8,by omega⟩
  have ep : walk (b+8) y=walk 8 (walk b y) := orbit_add _ _ _ _
  rw [ep] at miss ⊢
  rw [oddCount_add] at h
  have := split_count b y
  obtain ⟨_,n,c⟩ := eight_cases p mem ps (by omega) miss
  rw [show r-3=b by omega]
  exact ⟨by omega,by omega,c⟩

theorem run_visits {n y : Nat} (mem : y%27=20 ∨ y%27=17 ∨ y%27=26)
    (h : oddCount n y=n) :
    arrivals n y=0 ∧ (walk n y%27=20 ∨ walk n y%27=17 ∨ walk n y%27=26) := by
  induction n generalizing y with
  | zero => exact ⟨rfl,mem⟩
  | succ n ih =>
    rw [oddCount] at h
    have a := split_count n (T y)
    have rise : T y%27=17 ∨ T y%27=26 := by
      rw [T,ite_eq_right (by omega)]
      omega
    obtain ⟨zero,last⟩ := ih (.inr rise) (by omega)
    refine ⟨?_,last⟩
    rw [arrivals,arriving,ite_eq_right (by omega),zero]

theorem visit_193 {k : Nat} (mem : (193+256*k)%3=2) :
    0< arrivals 8 (193+256*k) := by
  have e : walk 3 (193+256*k)=218+288*k := by
    rw [show 193+256*k=193+2^3*(32*k) by omega,(walk_lift _ _ _).1,
      show walk 3 193=218 by decide,show oddCount 3 193=2 by decide]
    omega
  have y : InS (walk 3 (193+256*k)) := by
    rw [e]
    unfold InS
    omega
  have := positive_arrivals (by decide) y
  rw [show 8=3+5 from rfl,arrivals_add]
  omega

theorem input_199 {k x : Nat} (e : walk 8 (199+256*k)=9*x+10) :
    27*((199+256*k)+1) = 8*(32*x+35) := by
  have a : walk 8 (199+256*k)=190+243*k := by
    have a := (walk_lift 8 199 k).1
    rw [show 2^8=256 from rfl,show walk 8 199=190 by decide,show oddCount 8 199=5 by decide] at a
    exact a
  omega

/-!
## Reading the price from the input

The first case adds a visit by its third step. The remaining
path starts at $3x+2$ and cannot make up for the extra visit
(`Spread.three_visits`). Only the second case survives. In that
case $27(v+1)=8(32x+35)$. Account for the $r-3$ rises that
preceded this block using the sharp bound on a climb. The result is
$$ 3^r(y+1)=2^r(32x+35). $$
Thus at five extra falls we can determine $y$ from $x$ and the
rise surplus alone, with no search over the placements of the falls.
-/

theorem VisitPair.five_or_less {x t y m r : Nat} (v : VisitPair x t y (t+m))
    (p : Spaced t x) (hr : 3≤r) (hi : m≤r+5) (h : oddCount (t+m) y=oddCount t x+r) :
    m=r+5 ∧ 3^r*(y+1)=2^r*(32*x+35) ∧ block t x=3 ∧ early (t-3) (walk 3 x) := by
  have long : 0<m := by
    cases m with
    | zero =>
      obtain ⟨_,c,_⟩ := (optimal p.safe).1 y v.endpoint
      rw [Nat.add_zero] at h
      omega
    | succ => omega
  obtain ⟨s,ps,c,miss⟩ := v.cut p long h
  obtain ⟨len,n,k,low⟩ := cut_eight p v.left ps hr hi c miss
  obtain ⟨_,res⟩ := run_visits (.inl (show y%27=20 from v.right)) n
  rcases low with ⟨a,rfl,z⟩|⟨a,rfl,z⟩
  · rw [a] at res
    have va := visit_193 (k:=k) (by omega)
    have vb : 0<arrivals m y := by
      rw [show m=r-3+8 by omega,arrivals_add,a]
      omega
    have both := v.visits
    rw [Nat.add_comm t,arrivals_add,z,three_visits p.safe (.inl v.left)] at both
    omega
  rw [z] at miss
  have pat : block t x=3 ∧ early (t-3) (walk 3 x) := by
    rcases (two_missing p).mp miss with g|g|g|g
    · omega
    · omega
    · omega
    exact g.2
  refine ⟨len,?_,pat⟩
  have b := (PeakTail.climb ((no_falls (r-3) y).mp
    (by unfold falls; omega))).2
  have val : 27*(walk (r-3) y+1)=8*(32*x+35) := by
    rw [a]
    apply input_199
    rw [← a,← z]
    change orbit T 8 (orbit T (r-3) y)=orbit T m y
    rw [← orbit_add,show r-3+8=m by omega]
  calc
    _ = 27*(3^(r-3)*(y+1)) := by
      rw [← Nat.mul_assoc,show 27=3^3 from rfl,← Nat.pow_add,Nat.add_sub_of_le hr]
    _ = 2^(r-3)*(8*(32*x+35)) := by rw [← b,Nat.mul_left_comm,val]
    _ = _ := by
      rw [← Nat.mul_assoc,show 8=2^3 from rfl,← Nat.pow_add,Nat.sub_add_cancel hr]

end Collatz.Spread
