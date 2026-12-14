import Collatz.FirstBand

/-!
# What survives a change of clock?

Start every integer below $N$. Count the number of **different**
states reached, using the tick count of the map under study.
Our three tables look different. The shortcut $T$ visits
every state. A fall tick skips all rises and one fall. A landing
tick goes to the next 1 or value congruent to 20 modulo 27.

Yet the eventual number of new states per tick
(`FirstRows.Rate`) is **identical** for these three clocks.
This requires more than preservation of escape. We must also
preserve meetings. If two paths meet somewhere inside a tick,
the fall clock sees the same state on both at the very next
fall. The landing clock has the analogous property
(`landing_merger_iff`). No assertion of equal arrival times
is involved.
-/

namespace Collatz.FirstRows

open WordGrowth FallClock

variable {x y i : Nat}

theorem fall_at (h : walk i x % 2 = 0) :
    orbit step (falls i x+1) x = walk (i+1) x := by
  let b := falls i x
  have l := (last_iff x i b).mpr (Nat.le_refl _)
  have c : falls (i+1) x = b+1 := by
    rw [falls_add,show falls 1 (walk i x)=1 by simp [falls,oddCount,h]]
  have u : ¬ i+1 ≤ lastTime x b := by
    intro le
    have := (last_iff x (i+1) b).mp le
    omega
  have e : time x (b+1)=i+1 := by rw [time_eq]; omega
  have a := (sample x (b+1)).1
  rw [e] at a
  exact a.symm

theorem follow_fall (x i : Nat) :
    orbit step (falls i x+1) x = step (walk i x) := by
  let t := lastTime (walk i x) 0
  obtain ⟨e,h⟩ := at_peak (walk i x) 0
  change falls t (walk i x)=0 at e
  change walk t (walk i x)=2*step (walk i x) at h
  have w : walk (i+t) x=2*step (walk i x) := (orbit_add _ _ _ _).trans h
  have v := fall_at (x:=x) (i:=i+t) (by rw [w]; omega)
  rw [falls_add,e,Nat.add_zero,show walk (i+t+1) x=T (walk (i+t) x) from
    orbit_succ _ _ _,w,T,ite_eq_left (by omega)] at v
  rwa [Nat.mul_div_cancel_left _ (by decide)] at v

theorem fall_meet : Meet step x y ↔ Meet T x y := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨time x i,time y j,(sample x i).1.trans (h.trans (sample y j).1.symm)⟩
  rintro ⟨i,j,h⟩
  change walk i x=walk j y at h
  exact ⟨falls i x+1,falls j y+1,by rw [follow_fall,follow_fall,h]⟩

theorem fall_escape : Escapes step x ↔ Escapes T x := by
  constructor
  · intro e
    rw [escapes_iff_no_repeat]
    intro rep
    obtain ⟨B,b⟩ := repeat_bounded (x:=x) rep
    obtain ⟨t,h⟩ := e B
    have := b (time x t)
    rw [(sample _ _).1] at this
    exact Nat.not_lt_of_ge this (h _ (Nat.le_refl _))
  intro e B
  obtain ⟨n,v⟩ := e B
  refine ⟨n,fun t le => ?_⟩
  have u := split_count (time x t) x
  rw [(sample _ _).2] at u
  rw [← (sample _ _).1]
  exact v _ (by omega)

theorem meet_reaches {f : Nat → Nat} :
    Meet f x y ↔ ∃ z, Reaches f x z ∧ Reaches f y z := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨_,⟨i,h⟩,⟨j,rfl⟩⟩
  rintro ⟨z,⟨i,h⟩,⟨j,g⟩⟩
  exact ⟨i,j,h.trans g.symm⟩

theorem shortcut_zero (i : Nat) : walk i 0=0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem landing_meet : Meet landing x y ↔ Meet T x y := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨landingTime x i,landingTime y j,
      (landing_sample x i).symm.trans (h.trans (landing_sample y j))⟩
  by_cases h : 0<x ∧ 0<y
  · rw [meet_reaches,meet_reaches,landing_merger_iff h.1 h.2]
    exact id
  rintro ⟨i,j,e⟩
  change walk i x=walk j y at e
  have same : x=y := by
    by_cases a : 0<x
    · rw [show y=0 by omega,shortcut_zero] at e
      have := walk_pos a i
      omega
    rw [show x=0 by omega,shortcut_zero] at e
    by_cases b : 0<y
    · have := walk_pos b j
      omega
    omega
  rw [same]
  exact Meet.refl _ _

theorem landing_escape : Escapes landing x ↔ Escapes T x := by
  by_cases h : 0<x
  · exact landing_escapes_iff h
  rw [show x=0 by omega,escapes_iff_no_repeat,escapes_iff_no_repeat]
  have a : landing 0=0 := shortcut_zero _
  exact iff_of_false (fun e => e ⟨0,1,by decide,a.symm⟩)
    (fun e => e ⟨0,1,by decide,rfl⟩)

theorem same_rate {f g : Nat → Nat} {N a b : Nat} (u : Rate f N a) (v : Rate g N b)
    (esc : ∀ x, Escapes f x ↔ Escapes g x) (meet : ∀ x y, Meet f x y ↔ Meet g x y) :
    a=b := by
  apply Nat.le_antisymm
  · exact u.compare v Eq (fun x l e => ⟨x,l,(esc x).mp e,rfl⟩)
      (fun r s => by cases r; cases s; exact (meet _ _).mpr)
  exact v.compare u Eq (fun x l e => ⟨x,l,(esc x).mpr e,rfl⟩)
    (fun r s => by cases r; cases s; exact (meet _ _).mp)

theorem three_clocks (N : Nat) :
    ∃ a, Rate T N a ∧ Rate step N a ∧ Rate landing N a := by
  obtain ⟨a,u⟩ := rate_exists T N
  obtain ⟨b,v⟩ := rate_exists step N
  obtain ⟨c,w⟩ := rate_exists landing N
  have e := same_rate v u (fun _ => fall_escape) (fun _ _ => fall_meet)
  have h := same_rate w u (fun _ => landing_escape) (fun _ _ => landing_meet)
  exact ⟨a,u,e ▸ v,h ▸ w⟩

/-!
## Which values survive the compression?

Above the initial interval the sets of states can be compared
exactly, even if they are infinite. A new value $y$ occurs on
the fall clock if and only if $2y$ is visited by the shortcut.
On the landing clock we retain exactly the shortcut values at
which we stop. These statements (`FirstRows.fall_hull` and
`FirstRows.landing_hull`) allow different times on the two sides.
-/

/-- All values ever reached from starts below $N$. -/
def Hull (f : Nat → Nat) (N y : Nat) := ∃ x, x<N ∧ Reaches f x y

theorem fall_hull {N : Nat} (h : N ≤ y) : Hull step N y ↔ Hull T N (2*y) := by
  constructor
  · rintro ⟨z,l,n,e⟩
    cases n with
    | zero => change z=y at e; omega
    | succ n =>
      exact ⟨z,l,lastTime z n,by rw [← e]; exact (at_peak z n).2⟩
  rintro ⟨z,l,n,e⟩
  change walk n z=2*y at e
  have b := fall_at (x:=z) (i:=n) (by rw [e]; omega)
  refine ⟨z,l,falls n z+1,?_⟩
  rw [b,show walk (n+1) z=T (walk n z) from orbit_succ _ _ _,e,T,ite_eq_left (by omega)]
  omega

theorem landing_hull {N : Nat} (h : N ≤ y) :
    Hull landing N y ↔ Hull T N y ∧ Stop y := by
  constructor
  · rintro ⟨z,l,n,e⟩
    have p : 0 < z := by
      by_cases u : z=0
      · subst z
        have b := ((landing_sample 0 n).trans (shortcut_zero _)).symm.trans e
        omega
      omega
    have v : 0 < n := by
      cases n with
      | zero => change z=y at e; omega
      | succ n => omega
    have a := landing_stop p v
    rw [e] at a
    exact ⟨⟨z,l,(landing_reaches_iff p a).mp ⟨n,e⟩⟩,a⟩
  rintro ⟨⟨z,l,n,e⟩,s⟩
  have p : 0 < z := by
    by_cases u : z=0
    · subst z
      have b := (shortcut_zero n).symm.trans e
      omega
    omega
  exact ⟨z,l,(landing_reaches_iff p s).mpr ⟨n,e⟩⟩

end Collatz.FirstRows
