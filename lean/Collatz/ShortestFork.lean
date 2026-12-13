import Collatz.PeakReturns

/-!
# Shortest returns can be costly in reverse

The earlier example used two four-step jumps. Here we require each greedy jump
to take just three shortcut steps (`ShortestFork.Short`), the shortest
possible delay. A single 17-step return from $q$ can end at the same point $z$
as either two or three such jumps. The key identity (`ShortestFork.bridge`) is

$$
  q+11968 = 2^{17}3^5 u,\qquad L(q)+7 = 3^9 u.
$$

At $u=1$ this is the jump from 31838528 to 19676. The word is
`00000010001001100`. Its four rises account for the change from
$3^5$ to $3^9$. The shift at the output is exactly the shift used
by the shortest return. The ternary condition on the input is
automatic after our long climb because $4\cdot11968-1=197\cdot3^5$.
Only the low binary digits remain to be set.
-/

namespace Collatz.ShortestFork

open CleanReturn PeakTail

theorem bridge {q u : Nat} (eq : q+11968 = 31850496*u) :
    gap q = 17 ∧ landing q+7 = 19683*u := by
  cases u with
  | zero => omega
  | succ t =>
    have jump := landing_lift (x:=31838528) (by decide)
      (by decide +kernel) (9*t)
    dsimp only at jump
    rw [show gap 31838528 = 17 by decide +kernel,
        show landing 31838528 = 19676 by decide +kernel,
        show oddCount 17 31838528 = 4 by decide +kernel] at jump
    have s : q = 31838528+2^17*(27*(9*t)) := by omega
    rw [s,jump.1,jump.2.1]
    omega

theorem align {q h : Nat} (hi : 243 ∣ 4*q+1)
    (lo : 2^(17+3*h) ∣ q+11968) :
    ∃ t, 0 < t ∧ q+11968 = 31850496*(8^h*t) := by
  rw [Nat.pow_add,Nat.pow_mul] at lo
  obtain ⟨s,hs⟩ := lo
  change q+11968 = 131072*8^h*s at hs
  have p : Nat.Coprime 243 (4*(131072*8^h)) :=
    (show Nat.Coprime 243 4 by decide).mul_right
      ((show Nat.Coprime 243 131072 by decide).mul_right
        ((show Nat.Coprime 243 8 by decide).pow_right _))
  have dv : 243 ∣ 4*(131072*8^h)*s := by
    rw [Nat.mul_assoc,← hs,show 4*(q+11968) = 4*q+1+47871 by rw [Nat.mul_add,Nat.add_assoc]]
    exact Nat.dvd_add hi (by decide)
  obtain ⟨t,ht⟩ := p.dvd_of_dvd_mul_left dv
  have eq : q+11968 = 31850496*(8^h*t) := by
    rw [hs,ht,Nat.mul_assoc,Nat.mul_left_comm (8^h),← Nat.mul_assoc]
  refine ⟨t,?_,eq⟩
  apply Nat.pos_of_ne_zero
  intro e
  rw [e,Nat.mul_zero,Nat.mul_zero] at eq
  omega

/-- The first $j$ landings form a greedy path and each takes exactly three shortcut steps. -/
def Short (x j : Nat) : Prop :=
  InS x ∧ Greedy x j ∧ ∀ i, i < j → gap (orbit landing i x) = 3

theorem short_path {x j u : Nat} (eq : x+7 = 8^j*(27*u)) :
    Short x j ∧ orbit landing j x+7 = 9^j*(27*u) := by
  have mem : InS x := by
    rw [Nat.mul_left_comm] at eq
    unfold InS
    omega
  have dv : 8^j ∣ x+7 := ⟨_,eq⟩
  obtain ⟨steps,form,_,_⟩ := shortest_tail mem dv
  rw [eq,Nat.mul_left_comm (9^j)] at form
  exact ⟨⟨mem,shortest_greedy mem dv,steps⟩,
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) form⟩

/-- Two shortest jumps can compete with any route through q. -/
theorem two_short {q u : Nat} (eq : q+11968 = 31850496*u) :
    ∃ x, Short x 2 ∧ orbit landing 2 x = landing q ∧
      q+11968 = 2048*(x+7) := by
  have pos : 0 < u := by omega
  have e : 15552*u-7+7 = 8^2*(27*(9*u)) := by omega
  obtain ⟨short,form⟩ := short_path e
  have jump := (bridge eq).2
  refine ⟨_,short,?_,?_⟩ <;> omega

/-- Three shortest jumps, then an arbitrary common tail of shortest
returns. The relation of the two sources is independent of the depth. -/
theorem three_short {q u h : Nat} (pos : 0 < u)
    (eq : q+11968 = 31850496*(8^h*u)) :
    ∃ x, Short x (h+3) ∧ orbit landing (h+3) x = orbit landing h (landing q) ∧
      q+11968 = 2304*(x+7) := by
  have jump := (bridge eq).2
  have mem : InS (landing q) := by
    have dv : 27 ∣ landing q+7 := ⟨729*(8^h*u),by rw [jump,← Nat.mul_assoc 27 729]⟩
    unfold InS
    omega
  have dv : 8^h ∣ landing q+7 := ⟨19683*u,by rw [jump,Nat.mul_left_comm]⟩
  have form := (shortest_tail mem dv).2.1
  rw [jump,Nat.mul_left_comm 19683,Nat.mul_left_comm (9^h)] at form
  have f := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) form
  let x := 13824*(8^h*u)-7
  have v := Nat.mul_pos (Nat.pow_pos (n:=h) (by decide : 0 < 8)) pos
  have xe : x+7 = 13824*(8^h*u) := by unfold x; omega
  have e : x+7 = 8^(h+3)*(27*u) := by
    rw [xe,Nat.pow_add,Nat.mul_assoc (8^h),Nat.mul_left_comm (8^h) (8^3),
      Nat.mul_left_comm (8^h) 27,← Nat.mul_assoc (8^3)]
  obtain ⟨short,done⟩ := short_path e
  refine ⟨x,short,?_,by omega⟩
  rw [Nat.pow_add,Nat.mul_assoc,show 9^3*(27*u)=19683*u by omega] at done
  exact Nat.add_right_cancel (done.trans f.symm)

/-!
## Comparing the two starts

Use the first landing of the peak family as $q$ for a comparison
at depth two. For depth three and above, use the second landing
as $q$, and set enough further digits to append the required
shortest jumps. In both cases the start returned by the greedy
rule has size comparable to $q$. The second construction therefore
inherits the extra growth factor $(3/2)^r$.
-/

theorem pair (C : Nat) :
    ∃ n x, C ≤ n ∧ n < C+2^16 ∧ Short x 2 ∧
      orbit landing 2 x = orbit landing 2 (peak n) ∧
      3^(6*n) ≤ 2304*(x+7) := by
  obtain ⟨n,lo,hi,md⟩ := prescribe 16 59552 C
  let q := landing (peak n)
  have f : 4*q+1 = 3^(6*n+6) := (landing_peak n).2
  have div : 243 ∣ 4*q+1 := by
    rw [f]
    exact Nat.pow_dvd_pow 3 (show 5 ≤ 6*n+6 by omega)
  have bin : 2^(17+3*0) ∣ q+11968 := by
    have b : 2^16 ∣ after n+5984 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,md]
    have g := Nat.mul_dvd_mul_left 2 b
    rw [Nat.mul_add,← (half_after n).2] at g
    exact g
  obtain ⟨t,_,e⟩ := align div bin
  obtain ⟨x,short,eq,link⟩ := two_short e
  refine ⟨n,x,lo,hi,short,?_,?_⟩
  · rw [eq]
    simp only [orbit,q]
  rw [Nat.pow_add 3 (6*n) 6] at f
  have a : 3^(6*n) ≤ q+11968 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    have b : 4*3^(6*n) ≤ 4*q+1 := by
      rw [f,Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ (by decide)
    exact Nat.le_trans b (by rw [Nat.mul_add]; exact Nat.add_le_add_left (by decide) _)
  rw [link] at a
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (by decide))

theorem long_fork (r h C : Nat) (hr : 5 ≤ r) :
    ∃ n x, C ≤ n ∧ n < C+2^(r+(17+3*h+2)) ∧
      Short x (h+3) ∧ orbit landing (h+3) x = orbit landing (h+3) (peak n) ∧
      3^(6*n+r) ≤ 2^r*(2304*(x+7)) := by
  obtain ⟨n,w,lo,hi,fac,_,land,mem,bin⟩ :=
    select_second r (17+3*h) 11967 C (by omega)
  have dv : 243 ∣ 4*landing (landing (peak n))+1 := by
    rw [land]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hr) (Nat.dvd_mul_right _ _)
  obtain ⟨u,pos,e⟩ := align dv bin
  obtain ⟨x,short,eq,link⟩ := three_short pos e
  refine ⟨n,x,lo,hi,short,eq,?_⟩
  rw [← link]
  exact Nat.le_trans (second_size fac land mem) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end Collatz.ShortestFork
