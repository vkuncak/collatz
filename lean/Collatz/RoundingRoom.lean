import Collatz.PeriodLink

/-!
# Chapter overview

Follow one ordinary positive integer $x$. At date $n$
put $y=T^n(x)$. Look backwards from $y$, allowing
every start and at most $n$ shortcut steps.

* What is the least actual start $a$ (`Multiplier.leastInput`)?
* What is the result $D$ of dividing $y$ by the largest
  available multiplier and rounding down
  (`Multiplier.profileStart`)?

[Chapter 31](Chapter31.html) asks how large the error
$D-a$ can be when the start and target are allowed to
vary. We ask when this error (`Multiplier.excess`) can
be **zero** on the single trajectory from $x$. We will
use the height bounds of the first chapters and the
comparison of powers from the cycle problem. Neither
escape nor a nontrivial cycle can be ignored.
-/

/-!
# Which paths lose nothing on rounding?

For the moment forget competitors. Take a path from $a$
of $s$ steps with $h$ odd inputs and endpoint $y$. Its
multiplier is $q=3^h/2^s$. Since $y\ge qa$, rounding
$y/q$ down recovers $a$ exactly when
$$
           u=q(a+1)-y>0 .
$$
Initially $u=1$. A fall replaces $u$ by $u/2$. A rise
replaces it by $(3u-1)/2$. Once $u$ becomes nonpositive
it stays nonpositive.

In Lean we store $2^s\max(0,u)$ as a natural number
(`Multiplier.roundingRoom`). A fall leaves this integer
unchanged. A rise triples it and subtracts $2^s$, with
natural subtraction clipping the result at zero.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x n i j s a k y : Nat}

def roundingRoom (x n : Nat) :=
  3^oddCount n x*(x+1) - 2^n*walk n x

def ExactVisit (x n : Nat) := 0<roundingRoom x n

theorem exact_iff (x n : Nat) :
    ExactVisit x n ↔ 2^n*walk n x<3^oddCount n x*(x+1) :=
  by unfold ExactVisit roundingRoom;omega

theorem count_next (x n : Nat) :
    oddCount (n+1) x=oddCount n x+walk n x%2 := by
  rw [oddCount_add]
  simp [oddCount]

theorem room_start (x : Nat) : roundingRoom x 0=1 := by
  simp [roundingRoom,oddCount,walk,orbit]

theorem room_fall (h : walk n x%2=0) :
    roundingRoom x (n+1)=roundingRoom x n := by
  have e : 2*walk (n+1) x=walk n x := by
    rw [show walk (n+1) x=T (walk n x) from orbit_succ T _ _,T,ite_eq_left h]
    omega
  rw [roundingRoom,roundingRoom,count_next,h,Nat.add_zero,Nat.pow_succ,Nat.mul_assoc,e]

theorem room_rise (h : walk n x%2=1) :
    roundingRoom x (n+1)=3*roundingRoom x n-2^n := by
  have e : 2*walk (n+1) x=3*walk n x+1 := by
    rw [show walk (n+1) x=T (walk n x) from orbit_succ T _ _,T,ite_eq_right (by omega)]
    omega
  rw [roundingRoom,roundingRoom,count_next,h,Nat.pow_succ',Nat.pow_succ,
    Nat.mul_assoc 3, Nat.mul_assoc (2^n),e,Nat.mul_add (2^n),Nat.mul_one,
    Nat.mul_left_comm (2^n) 3,Nat.mul_sub, Nat.sub_sub]

theorem ExactVisit.prev (p : ExactVisit x (n+1)) : ExactVisit x n := by
  unfold ExactVisit at *
  have := Nat.two_pow_pos n
  by_cases h : walk n x%2=0
  · rwa [room_fall h] at p
  rw [room_rise (by omega : walk n x%2=1)] at p
  omega

theorem room_upper (x n : Nat) :
    roundingRoom x n≤2^n ∧
    (oddCount n x=n → roundingRoom x n=2^n) ∧
    (oddCount n x<n → 2*roundingRoom x n≤2^n) := by
  induction n with
  | zero => simp [room_start]
  | succ n ih =>
    have := split_count n x
    rw [count_next,Nat.pow_succ]
    by_cases h : walk n x%2=0
    · rw [room_fall h,h];omega
    have a : walk n x%2=1 := by omega
    rw [room_rise a,a]
    omega

theorem room_quarter (l : oddCount n x<n) : 4*roundingRoom x (n+1)≤2^(n+1) := by
  have := (room_upper x n).2.2 l
  rw [Nat.pow_succ]
  by_cases h : walk n x%2=0
  · rw [room_fall h];omega
  rw [room_rise (by omega : walk n x%2=1)]
  omega

theorem after_run (h : oddCount i x=i) (d : i≤n) (l : n≤i+2) : ExactVisit x n := by
  have p := Nat.two_pow_pos i
  have a := (room_upper x i).2.1 h
  unfold ExactVisit
  have g : 2^i≤roundingRoom x (i+1) := by
    by_cases e : walk i x%2=0
    · rw [room_fall e,a]
      exact Nat.le_refl _
    rw [room_rise (by omega : walk i x%2=1)]
    omega
  rcases show n=i ∨ n=i+1 ∨ n=i+2 by omega with rfl|rfl|rfl
  · omega
  · omega
  by_cases e : walk (i+1) x%2=0
  · rw [room_fall e];omega
  rw [room_rise (by omega : walk (i+1) x%2=1),Nat.pow_succ]
  omega

theorem ExactVisit.no_more (p : ExactVisit x i) (l : i≤n)
    (h : oddCount i x=oddCount n x) : ExactVisit x n := by
  induction n with
  | zero => rwa [show i=0 by omega] at p
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le l with e|e
    · rwa [← e]
    have t : oddCount i x≤oddCount n x := by
      obtain ⟨j,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ e)
      rw [f,oddCount_add]
      omega
    rw [count_next] at h
    unfold ExactVisit
    rw [room_fall (by omega : walk n x%2=0)]
    exact ih (by omega) (by omega)

/-!
# Exactly two shapes

Write a rise as $1$ and a fall as $0$. All and only
the following words give a path with positive room.
$$
           1^a0^b,\qquad 1^a010^b\quad(a,b\ge0).
$$
Indeed the initial rises keep $u=1$. The first fall
gives $1/2$. The next step gives $1/4$ whichever way
it goes. After that, falls can only reduce the remaining
room, and any further rise destroys it.

In `Multiplier.ShortShape` we count rather than store
the letters. After some initial run of $i$ rises, at
most one further rise occurs and it occurs within the
next two steps. If the extra rise is immediate, absorb
it into the initial run. The characterization concerns
a **single path**. We still need to account for other
visitors to the same height.
-/

def ShortShape (x n : Nat) :=
  ∃ i, i≤n ∧ oddCount i x=i ∧ oddCount n x≤i+1 ∧
    oddCount (min n (i+2)) x=oddCount n x

theorem exact_shape (x n : Nat) : ExactVisit x n ↔ ShortShape x n := by
  constructor
  · intro p
    induction n with
    | zero => exact ⟨0,Nat.le_refl _,rfl,by simp [oddCount],rfl⟩
    | succ n ih =>
      by_cases h : walk n x%2=0
      · obtain ⟨i,b,f,g,l⟩ := ih p.prev
        refine ⟨i,by omega,f,by rw [count_next,h];omega,?_⟩
        by_cases a : n+1≤i+2
        · rw [Nat.min_eq_left a]
        rw [Nat.min_eq_right (by omega : i+2≤n)] at l
        rw [Nat.min_eq_right (by omega : i+2≤n+1),count_next x n,h,l]
        exact (Nat.add_zero _).symm
      by_cases e : oddCount n x=n
      · exact ⟨n,by omega,e,by have := split_count (n+1) x;omega,
          by rw [Nat.min_eq_left (by omega : n+1≤n+2)]⟩
      have q := split_count n x
      cases n with
      | zero => exact (e rfl).elim
      | succ j =>
        have t := split_count j x
        have a : oddCount j x=j := by
          apply Nat.le_antisymm (by omega)
          apply Nat.le_of_not_gt
          intro l
          have v := room_quarter l
          unfold ExactVisit at p
          rw [room_rise (by omega : walk (j+1) x%2=1)] at p
          omega
        exact ⟨j,by omega,a,by rw [count_next];omega,by rw [Nat.min_self]⟩
  rintro ⟨i,b,f,_,l⟩
  exact (after_run f (by omega) (by omega : min n (i+2)≤i+2)).no_more (by omega) l

/-!
# The least start is the one to inspect

Suppose $a$ is the least start visiting $y$ by date
$n$ (`Multiplier.LeastBy`). We now have a criterion
for the whole inverse search to be exact. **Some**
visit from $a$ by $n$ must have one of the two shapes.

If the estimate $D$ equals $a$, any maximizing start
lies between $a$ and $D$ and so has to be $a$. In
the other direction a path with one of the two shapes
already gives a rounded inverse at most $a$. Taking
the greatest multiplier can only lower this estimate.
It cannot go below $a$.
-/

theorem ExactVisit.upper (p : ExactVisit a s) (l : s≤n) (e : walk s a=y) :
    profileStart n y≤a := by
  subst y
  apply Nat.le_of_lt_succ
  rw [← predicted_start,Predicted]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^s)
  calc
    _ = 2^n * (2^s*walk s a) := Nat.mul_left_comm ..
    _ < 2^n * (3^oddCount s a*(a+1)) := Nat.mul_lt_mul_of_pos_left
      ((exact_iff ..).mp p) (Nat.two_pow_pos _)
    _ = (3^oddCount s a*2^n)*(a+1) := by ac_rfl
    _ ≤ (profile n (walk s a)*2^s)*(a+1) := Nat.mul_le_mul_right _ (profile_dom l)
    _ = _ := by rw [Nat.succ_eq_add_one a];ac_rfl

theorem zero_iff_exact (u : LeastBy n y a) :
    excess n y=0 ↔ ∃ s, s≤n ∧ walk s a=y ∧ ExactVisit a s := by
  have e := (least_spec ..).unique u
  rw [excess,e]
  constructor
  · intro h
    obtain ⟨v,p⟩ := preferred_exists n y
    obtain ⟨s,g⟩ := p.1
    have := g.le_start
    have := u.2 _ _ g.1 g.2.1
    have c : a=v := by omega
    subst v
    refine ⟨s,g.1,g.2.1,(exact_iff ..).mpr ?_⟩
    have r : profileStart n y<a+1 := by omega
    rw [g.estimate,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))] at r
    rwa [g.2.1,Nat.mul_comm (3^_)]
  rintro ⟨s,b,j,p⟩
  exact Nat.sub_eq_zero_of_le (p.upper b j)

theorem zero_iff_shape (u : LeastBy n y a) :
    excess n y=0 ↔ ∃ s, s≤n ∧ walk s a=y ∧ ShortShape a s := by
  simp only [zero_iff_exact u,exact_shape]

end Collatz.Multiplier
