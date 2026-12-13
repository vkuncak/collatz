import Collatz.Dominance

/-!
# Prescribing the number of rises instead of the time

Fix the endpoint of a path from a positive start. Trace the path backwards to
the input of its last rise, then to the input of its second to last rise, and
so on. At each stop we have the smallest source and the shortest time over
**all** paths to the endpoint with that many rises (`Spread.all_depths`). A
rival may use any number of falls, even before the first rise.

The only additional hypothesis is the rule on falls from the preceding section
(`Spread.Safe`). For a positive number of rises we cut immediately before a
rise. For zero rises we simply stop at the endpoint.
-/

namespace Collatz.Spread

open WordGrowth

/-- No shortcut prefix can realize the factor three per rise,
even with arbitrarily many extra falls. Already the first step
leaves a factor of at least 3/2 to spare. -/
theorem initial_loss (x : Nat) {m : Nat} (pos : 0<m) :
    3*walk m x ≤ 2*3^(oddCount m x)*x := by
  have localStep (y : Nat) : 3*T y ≤ 2*3^(y%2)*y := by
    by_cases even : y%2=0
    · rw [even,Nat.pow_zero,T,ite_eq_left even]
      omega
    rw [show y%2=1 by omega,Nat.pow_one,T,ite_eq_right even]
    omega
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m=0
    · subst m
      rw [oddCount,show oddCount 0 (T x)=0 from rfl,Nat.add_zero]
      exact localStep x
    have b := ih (by omega)
    have step := localStep (walk m x)
    rw [Nat.mul_assoc 2] at step
    have weak : T (walk m x) ≤ 3^(walk m x%2)*walk m x := by omega
    rw [show walk (m+1) x=T (walk m x) from orbit_succ _ _ _,oddCount_add,
      oddCount,show oddCount 0 (T (walk m x))=0 from rfl,Nat.add_zero,Nat.pow_add]
    calc
      _ ≤ 3*(3^(walk m x%2)*walk m x) := Nat.mul_le_mul_left _ weak
      _ = 3^(walk m x%2)*(3*walk m x) := by ac_rfl
      _ ≤ 3^(walk m x%2)*(2*3^(oddCount m x)*x) := Nat.mul_le_mul_left _ b
      _ = _ := by ac_rfl

theorem longer {t x u y : Nat} (ok : Safe t x) (long : t<u)
    (endpt : walk u y=walk t x) (le : oddCount u y ≤ oddCount t x) : 3*x≤2*y := by
  let m := u-t
  have ep : u=m+t := by unfold m; omega
  rw [ep,walk,orbit_add] at endpt
  rw [ep,oddCount_add] at le
  obtain ⟨r,c,s⟩ := (optimal ok).1 (walk m y) endpt
  have small : 3^(oddCount m y)*x ≤ walk m y :=
    Nat.le_trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) (by omega))) s
  have both := Nat.le_trans (Nat.mul_le_mul_left 3 small)
    (initial_loss y (show 0<m by unfold m; omega))
  rw [Nat.mul_left_comm,Nat.mul_comm 2,Nat.mul_assoc] at both
  exact Nat.le_of_mul_le_mul_left both (Nat.pow_pos (by decide))

theorem earlier {t x u y : Nat} (ok : Safe t x) (short : u≤t)
    (endpt : walk u y=walk t x) :
    oddCount u y ≤ oddCount u (walk (t-u) x) ∧ walk (t-u) x ≤ y := by
  have a := ok.drop (show t-u≤t by omega)
  rw [show t-(t-u)=u by omega] at a
  have e : walk u y=walk u (walk (t-u) x) := by
    rw [endpt]
    unfold walk
    rw [← orbit_add,Nat.sub_add_cancel short]
  obtain ⟨r,c,g⟩ := (optimal a).1 _ e
  exact ⟨by omega,Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) g⟩

theorem at_depth {t x : Nat} (ok : Safe t x) (pos : 0<x)
    (up : 0<t → x%2=1) {u y : Nat}
    (endpt : walk u y=walk t x) (count : oddCount u y=oddCount t x) :
    t≤u ∧ x≤y ∧ (x=y → t=u) := by
  by_cases l : t<u
  · have := longer ok l endpt (Nat.le_of_eq count)
    omega
  obtain ⟨cnt,size⟩ := earlier ok (by omega) endpt
  by_cases z : t=u
  · rw [z,Nat.sub_self] at size
    change x ≤ y at size
    omega
  have b := oddCount_add (t-u) u x
  rw [Nat.sub_add_cancel (by omega)] at b
  have positive : 0<oddCount (t-u) x := by
    rw [show t-u=(t-u-1)+1 by omega,oddCount,up (by omega)]
    omega
  omega

theorem locate {r t x : Nat} (le : r≤oddCount t x) :
    ∃ i, i≤t ∧ oddCount (t-i) (walk i x)=r ∧ (i<t → walk i x%2=1) := by
  induction t generalizing x with
  | zero =>
    exact ⟨0,Nat.le_refl _,(Nat.le_antisymm (Nat.zero_le r) le),by omega⟩
  | succ t ih =>
    by_cases avail : r≤oddCount t (T x)
    · obtain ⟨i,b,c,h⟩ := ih avail
      refine ⟨i+1,by omega,?_,fun p => h (by omega)⟩
      rw [Nat.succ_sub_succ]
      exact c
    rw [oddCount] at le
    have up : x%2=1 := by omega
    have eq : oddCount (t+1) x=r := by rw [oddCount]; omega
    exact ⟨0,by omega,eq,fun _ => up⟩

theorem all_depths {x t : Nat} (ok : Safe t x) (pos : 0<x)
    {r : Nat} (le : r≤oddCount t x) :
    ∃ i, i≤t ∧ oddCount (t-i) (walk i x)=r ∧ (i<t → walk i x%2=1) ∧
      ∀ y u, walk u y=walk t x → oddCount u y=r →
        t-i≤u ∧ walk i x≤y ∧ (walk i x=y → t-i=u) := by
  obtain ⟨i,len,c,first⟩ := locate le
  refine ⟨i,len,c,first,?_⟩
  intro y u eq h
  apply at_depth (ok.drop len) (walk_pos pos i) (fun p => first (by omega))
  · unfold walk
    rw [← orbit_add,Nat.add_sub_of_le len]
    exact eq
  · exact h.trans c.symm

/-!
## Where is the second-smallest source?

Now permit any number of rises up to the original count. This
also permits starting partway along the original path. We can
read the second-smallest start off its first three steps.

Partition the spaced word from the left. If the first three
letters form 110, take those three as a block. Otherwise take
just the first 1. What remains obeys the same rule. Every block
increases the input. Within 110 the two intermediate points are
higher than the end. Thus the first block's end is the least
of all the later points. We will prove this is also the least
alternative source, even allowing arrivals later than ours.
-/

/-- Read a block of length three if the third input falls, otherwise one step. On
a nonempty spaced path these are the words 110 and 1. -/
def block (t x : Nat) := if 3≤t ∧ walk 2 x%2=0 then 3 else 1

theorem Spaced.next {t x : Nat} (s : Spaced t x) (pos : 0<t) :
    let j := block t x
    0<j ∧ j≤t ∧ 3*falls j x≤j ∧ Spaced (t-j) (walk j x) ∧
    x<walk j x ∧ walk j x≤T x ∧ ∀ i, 0<i → i≤j → walk j x≤walk i x := by
  have ox := s.head.1 pos
  have ux : 2*T x=3*x+1 := by unfold T; split <;> omega
  have multi (j : Nat) (hj : j≤t)
      (start : ∀ i, i<t-j → walk (j+i) x%2=0 → 2≤i) :
      Spaced (t-j) (walk j x) := by
    intro i hi even
    unfold walk at even
    rw [← orbit_add] at even
    refine ⟨start i hi even,?_⟩
    intro k lt lk ek
    unfold walk at ek
    rw [← orbit_add] at ek
    have := (s (j+i) (by omega) even).2 (j+k) (by omega) (by omega) ek
    omega
  dsimp only [block]
  split
  · next h =>
      have ev : T (T x)%2=0 := h.2
      have ot := s.head.2 (by omega)
      have ut : 2*T (T x)=3*T x+1 := by
        rw [show T (T x)=(3*T x+1)/2 by rw [T,ite_eq_right (by omega)]]
        omega
      have et : 2*T (T (T x))=T (T x) := by
        rw [show T (T (T x))=T (T x)/2 by rw [T,ite_eq_left ev]]
        omega
      have tail : Spaced (t-3) (walk 3 x) := by
        apply multi 3 h.1
        intro i len even
        have := (s 2 (by omega) h.2).2 (3+i) (by omega) (by omega) even
        omega
      change 0<3 ∧ 3≤t ∧ 3*falls 3 x≤3 ∧ _ ∧ x<T (T (T x)) ∧
        T (T (T x))≤T x ∧ _
      refine ⟨by decide,by omega,by simp [falls,oddCount,ox,ot,ev],tail,by omega,by omega,?_⟩
      intro i p le
      rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
      · change T (T (T x)) ≤ T x; omega
      · change T (T (T x)) ≤ T (T x); omega
      exact Nat.le_refl _
  · next h =>
      have tail : Spaced (t-1) (walk 1 x) := by
        apply multi 1 pos
        intro i len even
        have := (s (1+i) (by omega) even).1
        by_cases two : 1+i=2
        · rw [two] at even
          omega
        omega
      refine ⟨by decide,pos,by simp [falls,oddCount,ox],tail,?_,Nat.le_refl _,?_⟩
      · change x<T x; omega
      · intro i p le; rw [show i=1 by omega]; exact Nat.le_refl _

theorem Spaced.count {t x : Nat} (s : Spaced t x) {i : Nat} (le : i≤t) :
    3*falls i x≤i := by
  induction i using Nat.strongRecOn generalizing x t with
  | ind i ih =>
    by_cases p : 0<i
    · have a := s.next (by omega)
      let j := block t x
      by_cases fit : j≤i
      · have tail := ih (i-j) (by unfold j; omega) a.2.2.2.1 (by omega)
        have b := falls_add j (i-j) x
        rw [Nat.add_sub_of_le fit] at b
        change 3*falls (i-j) (walk j x)≤i-j at tail
        have c : 3*falls j x≤j := a.2.2.1
        omega
      have short : i≤2 := by unfold j block at fit; split at fit <;> omega
      have a1 := s.head.1 (by omega)
      rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
      · simp [falls,oddCount,a1]
      simp [falls,oddCount,a1,s.head.2 (by omega)]
    rw [show i=0 by omega]
    simp [falls]

theorem Spaced.above {x t i : Nat} (s : Spaced t x) (p : 0<i) (le : i≤t) :
    x<walk i x := Spacing.positive (by have := s.head.1 (by omega); omega) p (s.count le)

theorem Spaced.level_min {t x : Nat} (s : Spaced t x) {i : Nat} (p : 0<i) (le : i≤t) :
    walk (block t x) x ≤ walk i x := by
  obtain ⟨_,_,_,tail,_,_,inside⟩ := s.next (by omega)
  by_cases fit : i≤block t x
  · exact inside i p fit
  have g := tail.above (show 0<i-block t x by omega) (by omega)
  unfold walk at g
  rw [← orbit_add,Nat.add_sub_of_le (by omega)] at g
  exact Nat.le_of_lt g

theorem Spaced.shallower {t x : Nat} (s : Spaced t x) (pos : 0<t) :
    let j := block t x
    x<walk j x ∧ walk (t-j) (walk j x)=walk t x ∧
    oddCount (t-j) (walk j x) ≤ oddCount t x ∧
    ∀ y u, walk u y=walk t x → oddCount u y ≤ oddCount t x →
      (y=x ∧ u=t) ∨ walk j x≤y := by
  obtain ⟨_,len,_,_,gt,cap,_⟩ := s.next pos
  let j := block t x
  have src : 2*T x=3*x+1 := by have := s.head.1 pos; unfold T; split <;> omega
  refine ⟨gt,?_,?_,?_⟩
  · unfold walk
    rw [← orbit_add,Nat.add_sub_of_le len]
  · have := oddCount_add j (t-j) x
    rw [Nat.add_sub_of_le len] at this
    unfold j at this
    omega
  intro y u endpt count
  by_cases short : u<t
  · exact .inr (Nat.le_trans (s.level_min (by omega) (by omega))
      (earlier s.safe (by omega) endpt).2)
  by_cases long : t<u
  · have a := longer s.safe long endpt count
    have := s.head.1 pos
    exact .inr (by omega)
  have tim : u=t := by omega
  rw [tim] at endpt
  by_cases same : y=x
  · exact .inl ⟨same,tim⟩
  have := (s.first_two pos (Nat.le_refl _)).2.2 _ endpt same
  exact .inr (by omega)

end Collatz.Spread
