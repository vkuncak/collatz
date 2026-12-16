import Collatz.StreamScales

/-!
# Bounding the number of states at one cut

Take any integer input base $A\ge2$ and output base $B\ge2$.
Fix a cut after $M$ input digits, low first. Give every run the
**same** unread high input $u>0$. How many different output
suffixes can successful runs still need?

For a transducer with $N$ states the answer is at most $N$.
Two successful runs at the same state can exchange their remaining
paths. Since the answer on each input is unique, the suffixes
must agree. This works even for nondeterministic machines.
Transitions can be split to consume at most one input digit.
Output-only loops on a successful run cannot emit a digit, since
pumping them would give a second answer. Consequently at any
fixed $M$ the number of output digits already written has a bound
$L$ independent of $u$.

We take just these two necessary conditions as the definition
of the proposed bound (`ReturnBits.CutBound`). We only ask for
correctness on $83$ modulo $128$. The output digit count $l$ may
be chosen separately on every run, and the list of suffixes can
depend on the common high input.
-/

namespace Collatz.ReturnBits

def CutBound (A B N : Nat) : Prop :=
  ∀ M, ∃ L, ∀ u, 0<u → ∃ ys : List Nat, ys.length≤N ∧
    ∀ x, x<A^M → (x+A^M*u)%128=83 →
      ∃ l, l≤L ∧ indexStep (x+A^M*u)/B^l ∈ ys

/-- If a common high part contains enough factors of the output
base, dividing each suffix once more removes the small offset. -/
theorem clean_cut {B L l b : Nat} (p : 1<B) (le : l≤L) (small : b<B^L)
    (q : Nat) :
    (b + q*(B^L*B^L))/B^l/B^L = q*B^(L-l) := by
  have f : q*(B^L*B^L)=B^l*B^L*(q*B^(L-l)) := by
    calc
      _ = (B^(L-l)*B^l)*B^L*q := by rw [Nat.pow_sub_mul_pow _ le]; ac_rfl
      _ = _ := by ac_rfl
  have a : 0<B^l := Nat.pow_pos (by omega)
  have d : 0<B^L := Nat.pow_pos (by omega)
  have e : b < B^l*B^L :=
    Nat.lt_of_lt_of_le small (Nat.le_mul_of_pos_left _ a)
  rw [Nat.div_div_eq_div_mul,f,Nat.add_mul_div_left _ _ (Nat.mul_pos a d),
    Nat.div_eq_of_lt e,Nat.zero_add]

private theorem source_le {i j : Nat} (lt : i≤j) : source i ≤ source j := by
  induction lt with
  | refl => exact Nat.le_refl _
  | @step j _ ih => unfold source at *; rw [blocks]; omega

private theorem image_le {i j : Nat} (lt : i≤j) :
    indexStep (source i) ≤ indexStep (source j) := by
  induction lt with
  | refl => exact Nat.le_refl _
  | @step j _ ih => rw [grows]; omega

/-- A list offset by unknown powers of B still needs one place
per distinct scale. -/
theorem count_scales {K B : Nat} (p : 1<B) {xs : List Nat}
    (cover : ∀ i, i≤K → ∃ l, scale K i * B^l ∈ xs) :
    K+1 ≤ xs.length := by
  classical
  have ex (i : Nat) : ∃ l, i≤K → scale K i*B^l ∈ xs := by
    by_cases b : i≤K
    · obtain ⟨l,ok⟩ := cover i b
      exact ⟨l,fun _ => ok⟩
    · exact ⟨0,fun t => False.elim (b t)⟩
  let f := fun i => scale K i * B^(Classical.choose (ex i))
  let r := List.range (K+1)
  have dist : (r.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj lt
    exact different_scales lt (Nat.le_of_lt_succ (List.mem_range.mp hj)) p _ _
  have sub : r.map f ⊆ xs := by
    intro y h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact Classical.choose_spec (ex i) (Nat.le_of_lt_succ (List.mem_range.mp hi))
  simpa [r] using dist.length_le_of_subset sub

/-!
## More scales than states

Choose $N+1$ progressions at common spacing $D=1024\cdot4^N$.
Pick $M$ large enough for every starting offset. After learning
$L$, increase it to cover every output offset. Supply the same
high part $D B^{2L}$ on all the runs. Each output now contains
its particular multiplier, separated from its small offset by
a long block of zeros in base $B$. Whatever number of low digits
has been written, one further common division recovers that
multiplier up to a power of $B$. The scales cannot coincide.

The theorem (`ReturnBits.unbounded_cuts`) is about arbitrary
finite bounds on suffix lists. The translation of finite
transducers into this model is the path argument above.
-/

theorem unbounded_cuts {A B : Nat} (a : 1<A) (p : 1<B) (N : Nat) :
    ¬ CutBound A B N := by
  intro bound
  let M := source N
  have big : source N < A^M := Nat.lt_pow_self a
  obtain ⟨L₀,cuts⟩ := bound M
  let L := L₀+indexStep (source N)
  have y : indexStep (source N) < B^L :=
    Nat.lt_of_le_of_lt (by unfold L; omega : indexStep (source N) ≤ L) (Nat.lt_pow_self p)
  let D := 1024*4^N
  let U := B^L*B^L
  have du : 0 < D*U :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  obtain ⟨ys,len,all⟩ := cuts (D*U) du
  let xs := ys.map fun w => w/B^L/A^M
  have inc : N+1 ≤ xs.length := by
    apply count_scales (B:=B) p
    intro i hi
    have space : A^M*(D*U) = 1024*4^N*(A^M*U) := by unfold D; ac_rfl
    have mark : (source i+A^M*(D*U))%128=83 := by
      rw [space,Nat.mul_assoc 1024]; unfold source; omega
    obtain ⟨l,h,mem⟩ := all (source i) (Nat.lt_of_le_of_lt (source_le hi) big) mark
    refine ⟨L-l,List.mem_map.mpr ⟨_,mem,?_⟩⟩
    rw [space,same_spacing hi,← Nat.mul_assoc (scale N i)]
    have le : l≤L := by unfold L; omega
    unfold U
    rw [clean_cut p le (Nat.lt_of_le_of_lt (image_le hi) y),
      Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
  simp [xs] at inc
  omega

/-!
## What changes with a rise budget? [NoLean]

A first return with at most $H$ odd steps can be computed by
a finite binary machine. Before the next mark the current value
has the form $27\cdot3^h u+c$, initially $h=0,c=20$.
The new carry after reading one bit determines the section test
even though the high part $u$ is still unknown. After reaching
the mark, switch to the multiplication machine of Chapter 64.

[The counting argument](results.html#r-landing-budget) bounds the
minimum above and below by constant multiples of $3^H$, even on
the sufficient class alone. Similar estimates with $3^k$ hold for
a deadline of $k$ shortcut steps. A jump can compress many steps
while preserving the exponential cost in the worst case.
-/

end Collatz.ReturnBits
