import Collatz.StreamTailRigid

/-!
# First visits and a test on the powers of two

For the moment fix **any** positive target $y$ and allow a
set $A$ of dates. A start is accepted when it first visits
$y$ at a time in $A$ (`Basin.FirstOn`). The simple starts
$2^j y$ have first visit exactly at time $j$. A finite
reader on these starts must repeat some state after a run
of low zeros. Its answers as $j$ increases are therefore
ultimately periodic.

In particular regularity of the start language forces
ultimate periodicity of the dates. This is true even for
a target divisible by three.
-/

namespace Collatz.Basin

open TwoBases

def FirstVisit (y t x : Nat) := walk t x=y ∧ ∀ i, i<t → walk i x≠y

def FirstOn (y : Nat) (A : Question) : Question := fun x => ∃ t, A t ∧ FirstVisit y t x

def visitsTarget (y : Nat) : Question := fun x => Reaches T x y

variable {S A : Question} {x y t i : Nat}

theorem firstVisit_iff (x y : Nat) : visitsTarget y x ↔ ∃ t, FirstVisit y t x := by
  constructor
  · rintro ⟨n,h⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ u, u<n ∧ walk u x=y
      · obtain ⟨u,l,a⟩ := e
        exact ih u l a
      exact ⟨n,h,fun u l a => e ⟨u,l,a⟩⟩
  exact fun ⟨t,h⟩ => ⟨t,h.1⟩

theorem FirstVisit.unique (a : FirstVisit y t x) (b : FirstVisit y i x) : t=i := by
  have p : ¬i<t := fun l => a.2 i l b.1
  have q : ¬t<i := fun l => b.2 t l a.1
  omega

theorem start_bound (e : walk t x=y) : x≤2^t*y := by
  have b := TwoSided.backward t x
  rw [e] at b
  exact Nat.le_trans (Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide))) b

theorem dyadic_first (p : 0<y) (t : Nat) : FirstVisit y t (2^t*y) := by
  refine ⟨(InverseTime.skip_halves ..).1,fun i l e => ?_⟩
  have b := start_bound e
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1<2) l) p) b

theorem dyadic_answer (p : 0<y) (A : Question) (t : Nat) :
    FirstOn y A (2^t*y) ↔ A t := by
  constructor
  · rintro ⟨u,m,a⟩
    rwa [← a.unique (dyadic_first p t)]
  exact fun m => ⟨t,m,dyadic_first p t⟩

theorem Regular.zero_loop (r : Regular S) :
    ∃ i j, i<j ∧ ∀ q, S (2^i*q) ↔ S (2^j*q) := by
  obtain ⟨fs,h⟩ := criterion.mp r
  let f d := sectionAt S 2 d 0
  have loop : ∃ i j, i<j ∧ f i=f j := by
    apply Classical.byContradiction
    intro no
    let xs := (List.range (fs.length+1)).map f
    have n : xs.Nodup := by
      unfold xs List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun l e => no ⟨_,_,l,e⟩) List.pairwise_lt_range
    have sub : xs ⊆ fs := by
      intro R m
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact h i 0 (Nat.two_pow_pos i)
    have bad := n.length_le_of_subset sub
    simp [xs] at bad
    omega
  obtain ⟨i,j,l,e⟩ := loop
  exact ⟨i,j,l,fun q => by simpa [f,sectionAt] using Iff.of_eq (congrFun e q)⟩

theorem dates_periodic (p : 0<y) (r : Regular (FirstOn y A)) : Eventual A := by
  obtain ⟨i,j,l,h⟩ := r.zero_loop
  refine ⟨j-i,i,by omega,fun n b => ?_⟩
  have e := h (2^(n-i)*y)
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.mul_assoc,← Nat.pow_add,
    show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega,dyadic_answer p,dyadic_answer p] at e
  exact e.symm

end Collatz.Basin
