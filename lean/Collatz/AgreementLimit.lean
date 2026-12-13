import Collatz.SpacedReturns

/-!
# How long can the paths stay apart?

The earlier witnesses meet by jump two, then keep moving together.
To study a genuinely later meeting we now insist that the second
landings still differ. We keep a spaced reference, a smaller rival,
and a common landing at a prescribed jump.

Cut the extra $d$ steps from the rival. We then have two paths of
equal length, as in Chapter 11. The rival has $s$ fewer rises left.
Its current value $z$ and the reference value $x$ satisfy

$$ z+2^s=3^s(x+1)+a. $$

The comparison state `Spread.State` records $(s,a)$. From now on
read the reference in blocks $1$ or $110$. A transition
(`Spread.State.take`) computes the new pair of integers. Once the
two paths agree they cannot separate.

## Counting falls until agreement

There are two ways a list of states can help. A list closed under
both kinds of steps and avoiding agreement rules out a state
completely (`Spread.State.reject`). We add 64 states to an earlier
list of 57. A second list gives a **bound** on how long the two
paths can stay apart. Here are the states needed for that list.

| Pair $(s,a)$ | Bound on remaining falls |
| --- | --- |
| $(1,0)$ | $0$ |
| $(1,1)$ | $1$ |
| $(2,5),(3,10),(3,12),(4,24)$ | $2$ |
| $(3,21),(3,22),(4,42)$ | $3$ |

The bound means that by any positive return after that many falls
the paths must already agree. At $(1,0)$ the rival is $3x+1$.
The next reference step is a rise, so both paths go to $(3x+1)/2$.
At any other listed state a block $1$ must preserve or lower the
bound, and a block $110$ must lower it. We check the finite table
and then prove what it means for paths of arbitrary length.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces

def blocked : List State := excluded ++
  [1,3,18,28,30,37,40,45,46,52,57,63,64,72,73,82,84,91,99,100,106,111].map
    (fun a => ⟨3,a⟩) ++
  [6,15,92,110,135,137,153,168,195,198,200,215,218,222,225,249,252,258,272,279,285,297,299,
   303,306,315,330,335].map (fun a => ⟨4,a⟩) ++
  [457,517,670,697,760,868,913,922,936,943].map (fun a => ⟨5,a⟩) ++
  [63,1521,2160,2250].map (fun a => ⟨6,a⟩)

theorem blocked_closed : State.closed blocked = true := by decide +kernel

def limits : List (State × Nat) :=
  [(⟨1,0⟩,0), (⟨1,1⟩,1), (⟨2,5⟩,2), (⟨3,10⟩,2), (⟨3,12⟩,2), (⟨4,24⟩,2),
   (⟨3,21⟩,3), (⟨3,22⟩,3), (⟨4,42⟩,3)]

def within (q : State) (b : Nat) := ∃ c, (q,c) ∈ limits ∧ c≤b

def follows (s : State) (b j : Nat) : Bool :=
  match s.take j with
  | none => true
  | some q => decide (q ∈ blocked) ||
      limits.any (fun row => decide (row.1=q ∧ row.2+j/3≤b))

theorem check_limits : limits.all (fun row =>
    if row.2=0 then decide (row.1=(⟨1,0⟩:State))
    else follows row.1 row.2 1 && follows row.1 row.2 3) = true := by decide +kernel

theorem limit_next {s q : State} {b j : Nat} (h : (s,b) ∈ limits) (pos : 0<b)
    (choice : j=1 ∨ j=3) (step : s.take j=some q) (ok : q ∉ blocked) :
    ∃ c, (q,c) ∈ limits ∧ c+j/3≤b := by
  have good := List.all_eq_true.mp check_limits (s,b) h
  simp only [ite_eq_right (Nat.ne_of_gt pos), Bool.and_eq_true] at good
  have a : follows s b j = true := by
    rcases choice with rfl|rfl
    · exact good.1
    · exact good.2
  simp only [follows,step,ok,decide_false,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨u,c⟩,m,e,l⟩ := a
  change u=q at e
  exact ⟨c,e ▸ m,l⟩

theorem Spaced.after_fall {t x i : Nat} (p : Spaced t x)
    (le : i≤t) (hit : InS (walk i x)) (drop : 0<falls i x) : 3<i := by
  have size := p.count le
  by_cases lt : 3<i
  · exact lt
  have three : i=3 := by omega
  subst i
  have a := p.head.1 (by omega)
  have b := p.head.2 (by omega)
  have even : walk 2 x%2=0 := by
    simp [falls,oddCount,a,b] at drop
    change T (T x)%2=0
    omega
  have h := (p.safe 2 (by omega) even).1
  change InS (T (walk 2 x)) at hit
  rw [InS,T,ite_eq_left even] at hit
  omega

/-- Any positive visit that has used up the listed number of falls
is already on the shared path. -/
theorem agree_by {s : State} {b t x y : Nat} (h : (s,b) ∈ limits)
    (p : Spaced t x) (m : s.Fits t x y)
    {i : Nat} (pos : 0<i) (le : i≤t) (hit : InS (walk i x)) (enough : b≤falls i x) :
    walk i y=walk i x := by
  induction t using Nat.strongRecOn generalizing s b x y i with
  | ind t ih =>
    by_cases zero : b=0
    · subst b
      have a := List.all_eq_true.mp check_limits (s,0) h
      have eq : s=⟨1,0⟩ := of_decide_eq_true a
      subst s
      have form : y+2=3*(x+1)+0 := m.2.2
      have odd := p.head.1 (by omega)
      have merge : T y=T x := by
        rw [T,T,ite_eq_left (by omega),ite_eq_right (by omega)]
        omega
      cases i with
      | zero => omega
      | succ i =>
        change walk i (T y)=walk i (T x)
        rw [merge]
    have room := p.after_fall le hit (by omega)
    have long : 0<t := by omega
    obtain ⟨one,lim,cost,tail,_⟩ := p.next long
    obtain ⟨q,step,rest⟩ := State.progress p long m
    have ok : q ∉ blocked := fun bad => State.reject blocked_closed bad tail rest
    obtain ⟨c,mem,bound⟩ := limit_next h (by omega) (block_cases t x) step ok
    have small : block t x≤3 := by have := block_cases t x; omega
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show block t x≤i by omega)
    subst i
    rw [falls_add] at enough
    rw [walk,orbit_add] at hit
    rw [walk,orbit_add,orbit_add]
    exact ih _ (by omega) mem tail rest (by omega : 0<n) (by omega) hit (by omega)

/-!
## Matching a shortcut time to a jump number

The two paths can have different lengths. If they agree at equal
distances from the end, their remaining visits are identical.
Subtract these from their common total. If the reference is then
at its $k$-th landing in $S$, the rival is also at its $k$-th
landing. This step lets us read the finite bound on the jump clock.
-/

theorem VisitPair.trim {x t y d i : Nat} (v : VisitPair x t y (t+d))
    (le : i≤t) (e : walk (i+d) y=walk i x) : VisitPair x i y (i+d) := by
  refine ⟨v.left,v.right,e,?_⟩
  have tail := v.visits
  rw [show t+d=(i+d)+(t-i) by omega,arrivals_add,e,
      show arrivals t x=arrivals i x+arrivals (t-i) (walk i x) by
        rw [← arrivals_add,Nat.add_sub_of_le le]] at tail
  omega

theorem VisitPair.agree_at {s : State} {b j x y d k : Nat}
    (v : VisitPair x (landingTime x j) y (landingTime x j+d))
    (p : Spaced (landingTime x j) x) (h : (s,b) ∈ limits)
    (m : s.Fits (landingTime x j) x (walk d y)) (pos : 0<k) (enough : b≤k) (le : k≤j) :
    orbit landing k x=orbit landing k y ∧ landingTime y k=landingTime x k+d := by
  have len : landingTime x k ≤ landingTime x j := by
    rcases Nat.eq_or_lt_of_le le with rfl|l
    · exact Nat.le_refl _
    exact Nat.le_of_lt (landingTime_strict x l)
  have sec := p.mark v.left le
  have visits := count_exact (x:=x) (by have := v.left; unfold InS at this; omega) sec
  rw [landing_sample] at sec
  have num := (p.prefix len).landing_falls v.left
  have ep : walk (landingTime x k+d) y=walk (landingTime x k) x := by
    rw [Nat.add_comm,walk,orbit_add]
    have := landingTime_ge x k
    exact agree_by h p m (by omega) len sec (by omega)
  obtain ⟨_,delay,l,r⟩ := (v.trim len ep).landing_times visits sec
  exact ⟨l.trans r.symm,delay⟩

end Collatz.Spread
