import Collatz.ExactCosts

/-!
# When a delay of five fails

One step before the bound in `InverseTime.every_cost`
there is an exact answer. Suppose $h\ge3$ and there is
an odd source prime to three that reaches $y$ at time
$t$ with $h$ rises. Is there another such source at
time $t+5$?

**Theorem.** The answer is yes, with exactly two exceptions.

* $t=h$ and $3^{h+1}\mid y+1$.
* $t=h+1$ and $3^{h+1}\mid 2y+1$.

Compare this with the two missing times from unrestricted
odd sources. Here we have a higher power of three. As a
first step, suppose the first condition holds. At time
$h+5$ a final fall would leave a prefix with $h$ rises and
four falls ending at $2y$. Take just the last three rises,
discarding the steps before them. We would get to a value
congruent to $-2$ modulo $81$ with three rises in at most
seven steps. A small inverse test rules this out.
A final rise gives the same problem with one fewer rise.
At depth two the coprimality test fails directly. In the
second class, a final fall is forced, leaving the first
class at $2y$.
-/

namespace Collatz.InverseTime

open FirstRows Fibers

theorem AnyStart.suffix {a h y d : Nat} (p : AnyStart h y (h+d)) (l : a≤h) :
    AnyStart a y (a+d) := by
  suffices ∀ t x, walk t x=y → a≤oddCount t x → t≤oddCount t x+d →
      AnyStart a y (a+d) by
    obtain ⟨x,e,r⟩ := p
    exact this _ x e (by omega) (by omega)
  intro t
  induction t with
  | zero =>
    intro x e b _
    have r : oddCount 0 x=a := Nat.le_antisymm (Nat.zero_le _) b
    exact AnyStart.later ⟨x,e,r⟩ (Nat.zero_le _)
  | succ t ih =>
    intro x e b c
    by_cases q : a=oddCount (t+1) x
    · exact AnyStart.later ⟨x,e,q.symm⟩ (by omega)
    rw [oddCount] at b c q
    exact ih (T x) e (by omega) (by omega)

theorem no_final_fall {h y : Nat} (b : 3≤h) (p : 3^(h+1) ∣ y+1) :
    ¬AnyStart h (2*y) (h+4) := by
  intro a
  have f : 81 ∣ y+1 := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 4≤h+1 by omega)) p
  have eq : 2*y%3^(3+1)=79%3^(3+1) := by
    rw [Nat.dvd_iff_mod_eq_zero] at f
    change 2*y%81=79
    omega
  obtain ⟨s,l,q⟩ := (by_deadline (show 0<3 by decide)).mp (a.suffix b)
  have r : possible false s 3 79=true := by
    rw [← possible_period false (Nat.lt_of_lt_of_le (by decide) q.any.bound) eq]
    exact (possible_odd ..).mpr q
  have table : ∀ i : Fin 8, possible false i 3 79=false := by decide +kernel
  exact Bool.false_ne_true ((table ⟨s,by omega⟩).symm.trans r)

theorem no_five_top {h y : Nat} (b : 2≤h) (p : 3^(h+1) ∣ y+1) :
    ¬UnitStart h y (h+5) := by
  induction h generalizing y with
  | zero => omega
  | succ h ih =>
    by_cases l : h=1
    · subst h
      have a := (top_residue _ _).mp p
      rw [← possible_unit,possible_period true (by decide) (z:=26) a]
      decide +kernel
    rw [← possible_unit,show h+1+5=h+5+1 by omega,possible,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,possible_unit,possible_unit]
    rintro (a|⟨u,a⟩)
    · exact no_final_fall (by omega) p a.odd.any
    · apply ih (y:=prior y) (by omega) _ a
      obtain ⟨k,e⟩ := p
      rw [Nat.pow_succ',Nat.mul_assoc] at e
      refine ⟨2*k,?_⟩
      rw [Nat.mul_left_comm]
      unfold prior
      omega

theorem no_five_half {h y : Nat} (b : 2≤h) (p : 3^(h+1) ∣ 2*y+1) :
    ¬UnitStart h y (h+1+5) := by
  have z : 3 ∣ 2*y+1 := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤h+1 by omega)) p
  have f : y%3≠2 := by omega
  cases h with
  | zero => omega
  | succ h =>
    rw [← possible_unit,show h+1+1+5=h+1+5+1 by omega,possible,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,possible_unit]
    rintro (a|⟨u,_⟩)
    · exact no_five_top b p a
    exact f u

theorem UnitStart.halve {h t y : Nat} (p : UnitStart h (2*y) t) :
    UnitStart h y (t+1) := by
  obtain ⟨x,o,u,e,r⟩ := p
  exact ⟨x,o,u,by rw [walk,orbit_succ,preimages];exact Or.inl e,
    by rw [last_count,e,r];simp⟩

theorem UnitStart.rise {h t y : Nat} (p : UnitStart h (prior y) t) (q : y%3=2) :
    UnitStart (h+1) y (t+1) := by
  rw [← possible_unit,possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,possible_unit]
  exact Or.inr ⟨q,(possible_unit ..).mpr p⟩

theorem top_costs {h y : Nat} (z : 0<h) (a : 3^(h+1) ∣ y+1) :
    UnitStart h y h ∧ UnitStart h y (h+4) := by
  obtain ⟨x,o,e,r⟩ := climb_source (by omega) a
  have u : T x%3=2 := rise_mod x 0 o
  rw [oddCount,o] at r
  have k : oddCount h (T x)=h := by omega
  cases h with
  | zero => omega
  | succ h =>
    have l : T x%2=1 := by
      have m : AnyStart (oddCount h (T (T x))) (walk h (T (T x))) h := ⟨_,rfl,rfl⟩
      have := m.bound
      rw [oddCount] at k
      omega
    have g : walk (h+1) (T x)=y := e
    have b := lift_odd l h
    have c := lift_odd (show (4*T x+1)%2=1 by omega) (h+2)
    exact ⟨⟨_,l,by omega,g,k⟩,⟨4*(4*T x+1)+1,by omega,by omega,
      c.1.trans (b.1.trans g),c.2.trans (b.2.trans k)⟩⟩

/-!
## Exercise 18.4

**Statement.** Show that if $3^{h+1}\mid 4y+1$ then
$y$ can be reached from an odd source prime to three
with $h$ rises at both times $h+1$ and $h+6$, when
$h\ge2$.

<details class="proof" markdown="1">
<summary>Solution</summary>

For the first time put a fall just before the final
rise. Let $w=(2y-1)/3$, an odd number. Since $2w+1$
is $(4y+1)/3$, we can reach $2w$ in $h-1$ consecutive
rises from an odd source prime to three. Now halve to $w$
and rise to $y$.

For the second time take the path of $h$ rises to $4y$
from the source provided by `InverseTime.top_costs`.
This source is $2$ modulo three. Replace it twice by
four times itself plus one. We add four steps and
obtain a source congruent to $1$ modulo three.
Finish with two falls.

</details>
-/

theorem quarter_costs {h y : Nat} (l : 2≤h) (a : 3^(h+1) ∣ 4*y+1) :
    UnitStart h y (h+1) ∧ UnitStart h y (h+6) := by
  have p : 3 ∣ 4*y+1 := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤h+1 by omega)) a
  constructor
  · cases h with
    | zero => omega
    | succ h =>
      have b : 3^(h+1) ∣ 2*prior y+1 := by
        obtain ⟨k,e⟩ := a
        rw [Nat.pow_succ',Nat.mul_assoc] at e
        exact ⟨k,by unfold prior;omega⟩
      exact (top_costs (by omega) b).1.halve.rise (by omega)
  · rw [show 4*y=2*(2*y) by omega] at a
    exact (top_costs (by omega) a).2.halve.halve

/-!
## A failure passes to every prefix

If one prefix could be delayed by five, we could append
the original suffix. Thus a failure at the end implies
a failure at every earlier time. Check depth three using
the same inverse test as before. Only minimum times
need consideration, since an extra step would put the
desired cost in the guaranteed range.
-/

def LastGap (h y t : Nat) := UnitStart h y t ∧ ¬UnitStart h y (t+5)

theorem LastGap.first {h y t : Nat} (p : LastGap h y t) (l : 3≤h) : First h y t := by
  refine ⟨p.1.odd,fun s q => ?_⟩
  apply Nat.le_of_not_gt
  intro u
  exact p.2 (every_cost l q (by omega))

theorem LastGap.three {y t : Nat} (p : LastGap 3 y t) :
    t=3 ∧ 3^4 ∣ y+1 ∨ t=4 ∧ 3^4 ∣ 2*y+1 := by
  have a := p.first (by decide)
  obtain ⟨n,l,q⟩ := unit_bound (h:=3) (a.1.prime (by decide)) (by decide)
  have b := a.2 _ q.odd
  have e := a.1.any.bound
  let i := y%81
  have eq : y%3^(3+1)=i%3^(3+1) := (Nat.mod_mod _ _).symm
  have tab : ∀ r : Fin 81, ∀ k : Fin 13, possible true k 3 r=true →
      possible true (k+5) 3 r=false → k.val=3 ∧ r.val=80 ∨ k.val=4 ∧ r.val=40 := by
    decide +kernel
  have s : possible true t 3 i=true := by
    rw [← possible_period true (by omega) eq,possible_unit]
    exact p.1
  have f : possible true (t+5) 3 i=false := by
    rw [← possible_period true (by omega) eq,Bool.eq_false_iff,Ne,possible_unit]
    exact p.2
  rw [top_residue,half_residue]
  exact tab ⟨i,Nat.mod_lt _ (by decide)⟩ ⟨t,by omega⟩ s f

theorem top_rise {h y : Nat} (u : y%3=2) (p : 3^h ∣ prior y+1) : 3^(h+1) ∣ y+1 := by
  obtain ⟨k,e⟩ := p
  have q := congrArg (·%2) e
  rw [Nat.mul_mod,WordGrowth.odd_three_pow] at q
  unfold prior at e q
  obtain ⟨r,rfl⟩ : ∃ r, k=2*r := ⟨k/2,by simp at q;omega⟩
  rw [Nat.mul_left_comm] at e
  exact ⟨r,by rw [Nat.pow_succ',Nat.mul_assoc];omega⟩

theorem half_rise {h y : Nat} (u : y%3=2) (p : 3^h ∣ 2*prior y+1) :
    3^(h+1) ∣ 4*y+1 := by
  obtain ⟨k,e⟩ := p
  unfold prior at e
  exact ⟨k,by rw [Nat.pow_succ',Nat.mul_assoc];omega⟩

theorem LastGap.classes {h y t : Nat} (p : LastGap h y t) (b : 3≤h) :
    t=h ∧ 3^(h+1) ∣ y+1 ∨ t=h+1 ∧ 3^(h+1) ∣ 2*y+1 := by
  induction t generalizing h y with
  | zero => have := p.1.odd.any.bound;omega
  | succ t ih =>
    by_cases q : h=3
    · subst h
      exact p.three
    cases h with
    | zero => omega
    | succ h =>
      have u := p.1
      rw [← possible_unit,possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        possible_unit,possible_unit] at u
      rcases u with a|⟨r,a⟩
      · have g : LastGap (h+1) (2*y) t := ⟨a,fun f => p.2 f.halve⟩
        rcases ih g b with ⟨l,m⟩|⟨l,m⟩
        · exact Or.inr ⟨by omega,m⟩
        rw [show 2*(2*y)=4*y by omega] at m
        have v := (quarter_costs (by omega) m).1
        have := (p.first b).2 _ v.odd
        omega
      · have g : LastGap h (prior y) t := ⟨a,fun f => p.2 (f.rise r)⟩
        rcases ih g (by omega) with ⟨l,m⟩|⟨l,m⟩
        · exact Or.inl ⟨by omega,top_rise r m⟩
        have v := (quarter_costs (by omega) (half_rise r m)).2
        apply False.elim
        apply p.2
        rwa [show t+1+5=h+1+6 by omega]

theorem last_gap {h y t : Nat} (b : 3≤h) :
    LastGap h y t ↔
      t=h ∧ 3^(h+1) ∣ y+1 ∨ t=h+1 ∧ 3^(h+1) ∣ 2*y+1 := by
  refine ⟨fun p => p.classes b,?_⟩
  rintro (⟨rfl,m⟩|⟨rfl,m⟩)
  · exact ⟨(top_costs (by omega) m).1,no_five_top (by omega) m⟩
  · exact ⟨(top_costs (by omega) m).1.halve,no_five_half (by omega) m⟩

/-!
## Sharp even for the odd map

At depth $h\ge3$ take $y=2\cdot3^{h+1}-1$. This target
is odd and the very first time $h$ has a source prime to
three. Time $h+5$ fails, and every time from $h+6$
onwards succeeds. At depth
two the original example $y=17$ has a source at time 2
but none prime to three at time 11. All these statements
translate directly to total divisions by
`InverseTime.unit_map_cost`.
-/

theorem sharp_every_depth {h : Nat} (b : 3≤h) :
    ∃ y, y%2=1 ∧ First h y h ∧ UnitStart h y h ∧ ¬UnitStart h y (h+5) := by
  let y := 2*3^(h+1)-1
  have d := Nat.pow_pos (n:=h+1) (by decide : 0<3)
  have a : 3^(h+1) ∣ y+1 := ⟨2,by rw [Nat.mul_comm];unfold y;omega⟩
  have g : LastGap h y h := (last_gap b).mpr (Or.inl ⟨rfl,a⟩)
  exact ⟨y,by unfold y;omega,g.first b,g⟩

theorem sharp_two : First 2 17 2 ∧ UnitStart 2 17 2 ∧ ¬UnitStart 2 17 11 := by
  rw [← possible_unit,← possible_unit]
  exact ⟨first_top (by decide) (by decide),by decide +kernel⟩

end Collatz.InverseTime
