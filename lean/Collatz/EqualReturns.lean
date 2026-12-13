import Collatz.TenSteps

/-!
# A sharp example on the landing map

The previous comparison used two shortcut paths with equally many
visits. When they end in $S$, they also agree after the same number
of jumps of `landing`. To justify this translation, consider the two
counters. The first (`landingTime`) adds up the lengths of the jumps.
The second (`VisitPieces.arrivals`) counts the visits made in a given
number of shortcut steps. At an arrival in $S$ they undo each other.
We need the condition on the endpoint because a jump may end at 1
instead. The path would then stay in the cycle through 1.
-/

namespace Collatz.VisitPieces

theorem count_exact {x j : Nat} (pos : 0<x) (s : InS (orbit landing j x)) :
    arrivals (landingTime x j) x=j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    change InS (orbit landing j (landing x)) at s
    have mem : InS (landing x) := by
      rcases (gap_spec pos).2.2.1 with e|h
      · change landing x=1 at e
        have fixed : orbit landing j 1=1 := by
          clear ih s
          induction j with
          | zero => rfl
          | succ j hj => rw [orbit_succ,hj,landing_one]
        rw [e,fixed] at s
        exact False.elim ((by decide : ¬ InS 1) s)
      exact h
    have l := positive_arrivals (t:=gap x) (x:=x) (gap_spec pos).1 mem
    have h := landing_count pos (j+1)
    have tail := ih (landing_pos pos) s
    change arrivals (landingTime (landing x) j) (walk (gap x) x)=j at tail
    rw [landingTime,arrivals_add,tail] at h ⊢
    omega

theorem time_exact {x t : Nat} (pos : 0<x) (s : InS (walk t x)) :
    landingTime x (arrivals t x)=t ∧ orbit landing (arrivals t x) x=walk t x := by
  obtain ⟨j,rfl⟩ := landing_enumerates pos (.inr s)
  rw [count_exact (j:=j) pos (by rw [landing_sample]; exact s),landing_sample]
  exact ⟨rfl,rfl⟩

end Collatz.VisitPieces

namespace Collatz.Spread

open Padded VisitPieces

theorem ArrivalMatch.equal_returns {x t y u : Nat} (m : ArrivalMatch x t y u)
    (s : InS (walk t x)) :
    let j := arrivals t x
    landingTime x j=t ∧ landingTime y j=u ∧
      orbit landing j x=walk t x ∧ orbit landing j y=walk t x ∧
      orbit indexStep j (x/27)=orbit indexStep j (y/27) := by
  intro j
  have a : x%27=20 := m.start
  have b : y%27=20 := m.rival
  obtain ⟨lhs,one⟩ := time_exact (by omega) s
  have sy : InS (walk u y) := by rw [m.meet.1]; exact s
  obtain ⟨rhs,two⟩ := time_exact (by omega) sy
  rw [m.visits] at rhs two
  rw [m.meet.1] at two
  refine ⟨lhs,rhs,one,two,?_⟩
  rw [index_iterate (.inr m.start),index_iterate (.inr m.rival)]
  unfold j
  rw [one,two]

/-!
## An infinite family with just two returns

Here are two paths ending at 749891. A vertical bar marks the
first visit after the start.
$$
\begin{array}{rcc}
395003&1101\mid101&7\ \text{steps}\\
1664543&1111101\mid0101001100&17\ \text{steps}.
\end{array}
$$
The first has five rises and two falls. The second has ten rises
and seven falls. Both have balance three. The first path has two
rises before each fall. For any $m\ge0$ we can add $27\cdot2^{17}m$
to the second start. Add $27\cdot2^7\cdot3^5m$ to the first start.
The words and visits stay the same, and both endpoints increase
by $27\cdot3^{10}m$ (`walk_lift`, `VisitPieces.arrivals_lift`).
-/

theorem parity_lift {i t : Nat} (h : i<t) (x k : Nat) :
    walk i (x+2^t*k)%2=walk i x%2 := by
  have e : 2^t*k=2^i*(2*(2^(t-(i+1))*k)) := by
    rw [← Nat.mul_assoc 2,← Nat.mul_assoc (2^i),← Nat.mul_assoc (2^i),
        ← Nat.pow_succ,← Nat.pow_add,Nat.add_sub_of_le h]
  rw [e,(walk_lift _ _ _).1,Nat.mul_left_comm (3^_) 2,Nat.add_mul_mod_self_left]

theorem Spaced.lift {t x : Nat} (p : Spaced t x) (k : Nat) :
    Spaced t (x+2^t*k) := by
  intro i h f
  rw [parity_lift h] at f
  obtain ⟨a,b⟩ := p i h f
  refine ⟨a,?_⟩
  intro j ij l g
  rw [parity_lift l] at g
  exact b j ij l g

private theorem seven : Spaced 7 395003 := by
  have f : ∀ i : Fin 7, walk i.val 395003%2=0 → i.val=2 ∨ i.val=5 := by decide
  intro i l e
  have a : i=2 ∨ i=5 := f ⟨i,l⟩ e
  refine ⟨by omega,?_⟩
  intro j ij h g
  have b : j=2 ∨ j=5 := f ⟨j,h⟩ g
  omega

theorem matched_family (m : Nat) :
    let x := 395003+839808*m
    let y := 1664543+3538944*m
    let z := 749891+1594323*m
    Spaced 7 x ∧ ArrivalMatch x 7 y 17 ∧ 1024*x+877=243*y ∧
      arrivals 7 x=2 ∧ walk 7 x=z ∧ InS z := by
  intro x y z
  have xx : x=395003+2^7*(27*(243*m)) := by unfold x; omega
  have yy : y=1664543+2^17*(27*m) := by unfold y; omega
  have px : Spaced 7 x := xx.symm ▸ seven.lift (27*(243*m))
  have a : walk 7 395003=749891 ∧ oddCount 7 395003=5 ∧ arrivals 7 395003=2 ∧
      walk 17 1664543=749891 ∧ oddCount 17 1664543=10 ∧ arrivals 17 1664543=2 := by decide
  obtain ⟨xw,xh,xv,yw,yh,yv⟩ := a
  have left : walk 7 x=z ∧ oddCount 7 x=5 ∧ arrivals 7 x=2 := by
    rw [xx,(walk_lift _ _ _).1,(walk_lift _ _ _).2,arrivals_lift,xw,xh,xv]
    unfold z
    omega
  have right : walk 17 y=z ∧ oddCount 17 y=10 ∧ arrivals 17 y=2 := by
    rw [yy,(walk_lift _ _ _).1,(walk_lift _ _ _).2,arrivals_lift,yw,yh,yv]
    unfold z
    omega
  have meet : Meets x 7 y 17 := by
    unfold Meets Record.excess
    rw [left.1,right.1,left.2.1,right.2.1]
    omega
  refine ⟨px,⟨?_,?_,meet,right.2.2.trans left.2.2.symm⟩,?_,left.2.2,left.1,?_⟩
  · unfold x InS; omega
  · unfold y InS; omega
  · unfold x y; omega
  · unfold z InS; omega

/-!
## What the example says about the indices

Remove the common remainder 20 and divide by 27. Calling the index
map $F$ (`indexStep`), the family becomes
$$
 F^2(14629+31104m)=F^2(61649+131072m)=27773+59049m.
$$
This equality is about the **second** return in each case. The
seventeen steps on the right make just two returns. They take
ten more shortcut steps than the two returns on the left.
-/

theorem index_family (m : Nat) :
    let a := 14629+31104*m
    let b := 61649+131072*m
    let c := 27773+59049*m
    orbit indexStep 2 a=c ∧ orbit indexStep 2 b=c ∧
      landingTime (point a) 2=7 ∧ landingTime (point b) 2=17 ∧
      1024*a+611=243*b := by
  intro a b c
  obtain ⟨_,mt,_,v,w,mem⟩ := matched_family m
  have h := mt.equal_returns (w.symm ▸ mem)
  dsimp only at h
  rw [v,w] at h
  have xa : point a=395003+839808*m := by unfold a point; omega
  have yb : point b=1664543+3538944*m := by unfold b point; omega
  rw [index_orbit,index_orbit,xa,yb,h.2.2.1,h.2.2.2.1]
  refine ⟨?_,?_,h.1,h.2.1,?_⟩
  · unfold c; omega
  · unfold c; omega
  · unfold a b; omega

/-!
## Comparing two arbitrary preimages of a positive index

Fix $j$ and a **positive** output index. At output zero the index
map would conflate the values 1 and 20. Compare two starts $a,b$
with that same $j$-th output. Count the shortcut steps needed for
the $j$ jumps and compare their final balances (`Record.excess`).
If those balances agree, and the path from $27a+20$ has two rises
before every fall (`Spread.Spaced`), then any distinct rival needs
at least ten extra steps and $243b\ge1024a+611$. Time and size are
sharp together (`Spread.index_gap`).
-/

theorem positive_index {a j c : Nat} (pos : 0<c) (h : orbit indexStep j a=c) :
    orbit landing j (point a)=point c := by
  rw [index_orbit] at h
  have stop : Stop (orbit landing j (point a)) := by
    cases j with
    | zero => exact .inr (point_mem _)
    | succ j => exact landing_stop (by unfold point; omega) (by omega)
  rcases stop with e|s
  · omega
  rw [← h]
  exact (point_index s).symm

theorem index_gap {a b c j : Nat} (pos : 0<c)
    (first : orbit indexStep j a=c) (second : orbit indexStep j b=c)
    (p : Spaced (landingTime (point a) j) (point a))
    (bal : Record.excess (landingTime (point b) j) (point b)=
      Record.excess (landingTime (point a) j) (point a)) :
    let t := landingTime (point a) j
    let u := landingTime (point b) j
    (a=b ∧ t=u) ∨ (t+10=u ∧ 1024*a+611=243*b) ∨
      (t+12≤u ∧ 1024*a+611<243*b) := by
  intro t u
  have ax := positive_index pos first
  have by' := positive_index pos second
  have va : arrivals t (point a)=j :=
    count_exact (by unfold point; omega) (by rw [ax]; exact point_mem _)
  have vb : arrivals u (point b)=j :=
    count_exact (by unfold point; omega) (by rw [by']; exact point_mem _)
  have ep : walk u (point b)=walk t (point a) := by
    unfold t u
    rw [← landing_sample,← landing_sample,ax,by']
  have gap := arrival_gap p
    (show ArrivalMatch (point a) t (point b) u from
      ⟨point_mem _,point_mem _,⟨ep,bal⟩,vb.trans va.symm⟩)
  change (point b=point a ∧ u=t) ∨ (t+10=u ∧ 1024*point a+877=243*point b) ∨
    (t+12≤u ∧ 1024*point a+877<243*point b) at gap
  generalize t=t' at gap ⊢
  generalize u=u' at gap ⊢
  unfold point at gap
  omega

end Collatz.Spread
