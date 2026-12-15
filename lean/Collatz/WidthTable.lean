import Collatz.WidthLaps

/-!
# A test independent of the number of states

All rotations have the same $P,Q,d$. Only $c$
varies. Store the list of corrections (`Width.costs`)
and use one digit test on each (`Width.test`).
Lean proves this Boolean test equivalent to existence
of the lap (`Width.works`).

**Theorem.** When $2^b\ge3^p$, any positive $n$
with $2^n\equiv1\pmod d$ works as a period in the
width (`Width.repeats`). Indeed $c+2^p\le3^p$ for
every rotation (`Width.cost_bound`). Thus both
variants of the digit test are in the range where
the quotients repeat.

The bound concerns a **fixed word**. There are still
exponentially many words to consider as the lap
length increases. This gives no upper bound on the
length of an unknown cycle.
-/

namespace Collatz.Width

open ResidueProduct

def costs (u : Word) :=
  (List.range u.length).map fun i => C (u.drop i ++ u.take i)

def distance (u : Word) := (mult u-scale u)+(scale u-mult u)

def test (u : Word) (b : Nat) : Bool :=
  let d := distance u
  if scale u≤mult u then (costs u).all fun c => digit d c b==0
  else (costs u).all fun c => digit d (c+d) b==1

variable {u v z : Word} {b c n : Nat}

theorem rotate_fits (v z : Word) (b : Nat) : admits b (z++v) ↔
    fits (mult (v++z)) (scale (v++z)) (C (z++v)) b := by
  have p : mult (z++v)=mult (v++z) := by
    simp only [mult,ones_append,Nat.add_comm (ones z)]
  have q : scale (z++v)=scale (v++z) := by
    simp only [scale,List.length_append,Nat.add_comm z.length]
  rw [admits,p,q]

theorem cost_set (p : 0<u.length) (v z : Word) (e : u=v++z) : C (z++v)∈costs u := by
  subst u
  cases z with
  | nil =>
    refine List.mem_map.mpr ⟨0,List.mem_range.mpr p,?_⟩
    simp
  | cons a z =>
    refine List.mem_map.mpr ⟨v.length,List.mem_range.mpr (by simp),?_⟩
    simp

theorem all_iff (p : 0<u.length) : allCuts b u ↔ ∀ c∈costs u, fits (mult u) (scale u) c b := by
  constructor
  · intro a c h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have e := List.take_append_drop i u
    have g := (rotate_fits _ _ _).mp (a _ _ e.symm)
    rwa [e] at g
  intro a v z e
  have g := a _ (cost_set p v z e)
  rw [e] at g
  exact (rotate_fits _ _ _).mpr g

theorem distance_odd (p : 0<u.length) : distance u%2=1 := by
  have a : mult u%2=1 := WordGrowth.odd_three_pow _
  have q := even p
  unfold distance
  omega

theorem works (p : 0<u.length) : Lap b u ↔ test u b=true := by
  rw [lap_iff p,all_iff p,test]
  dsimp only
  have o := distance_odd p
  split
  · rename_i t
    have e : mult u=scale u+distance u := by unfold distance;omega
    simp only [List.all_eq_true,beq_iff_eq]
    rw [e]
    exact forall_congr' fun c => forall_congr' fun _ => fits_plus o
  rename_i t
  have e : scale u=mult u+distance u := by unfold distance;omega
  simp only [List.all_eq_true,beq_iff_eq]
  rw [e]
  exact forall_congr' fun c => forall_congr' fun _ => fits_minus o

theorem cost_bound (v : Word) : C v + scale v ≤ 3^v.length := by
  induction v with
  | nil => simp [C,scale]
  | cons a v ih =>
    have h := Nat.pow_le_pow_right (by decide : 0<3)
      (show ones v≤v.length from List.count_le_length)
    unfold scale at *
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,C]
    split <;> omega

theorem short (h : c∈costs u) : c+scale u≤3^u.length := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  have e : (u.drop i++u.take i).length=u.length := by
    simp
    omega
  have k := cost_bound (u.drop i++u.take i)
  unfold scale at k
  rwa [e] at k

theorem repeats (p : 0<u.length) (r : 2^n%distance u=1%distance u)
    (s : 3^u.length≤2^b) : Lap (b+n) u ↔ Lap b u := by
  rw [works p,works p,test,test]
  dsimp only
  have o := distance_odd p
  split <;> simp only [List.all_eq_true,beq_iff_eq]
  · apply forall_congr'
    intro c
    apply forall_congr'
    intro h
    have := short h
    rw [digit,carry_repeat o r (by omega : c≤2^b)]
    rfl
  rename_i k
  apply forall_congr'
  intro c
  apply forall_congr'
  intro h
  have := short h
  rw [digit,carry_repeat o r (by unfold distance;omega : c+distance u≤2^b)]
  rfl

theorem eventually_periodic (p : 0<u.length) :
    ∃ n>0, n≤distance u ∧ ∀ b, 3^u.length≤2^b → (Lap (b+n) u ↔ Lap b u) := by
  obtain ⟨n,l,h,g⟩ := period (distance_odd p)
  exact ⟨n,l,h,fun _ s => repeats p g s⟩

end Collatz.Width
