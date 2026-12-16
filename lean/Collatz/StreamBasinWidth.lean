import Collatz.StreamColumns

/-!
# A bound using the inverse tree

At a cut after $d$ bits leave $t\ge1$ steps. Let $U_t$
be the number of members of $E_t$ prime to three. These
are the leaves of the inverse tree at level $t$ after
discarding multiples of three.

The exact-time machine needs **at most** $2+d U_t$ states
at this cut. One state is enough for an empty set of
continuations and one for no rises. With $1\le h\le d$
rises, a successful continuation has to take us to some
$y\in E_t$ at the cut. So $c$ must equal $y\bmod3^h$,
and $y$ is prime to three. The pair $(h,y)$ determines
the entire residual. We may count it even if another
pair gives the same answer.

The same bound works for the cumulative machine when
counting units in $B_t$. The argument works more generally
for any question asked of the height after $d$ steps.
-/

namespace Collatz.Basin

def afterSteps (S : Question) (d : Nat) : Question := fun x => S (walk d x)

def Layer (S : Question) (d : Nat) (fs : List Question) :=
  ∀ x, x<2^d → sectionAt S 2 d x∈fs

def candidates (S : Question) (d : Nat) (ys : List Nat) :=
  dead::S::((List.range d).flatMap fun j =>
    ys.map (fun y => sectionAt S 3 (j+1) (y%3^(j+1))))

variable {S : Question} {d x t : Nat} {ys : List Nat}

theorem change_base (S : Question) (d x : Nat) :
    sectionAt (afterSteps S d) 2 d x=sectionAt S 3 (oddCount d x) (walk d x) := by
  funext q
  exact congrArg S (walk_lift d x q).1

theorem width (units : ∀ y, S y → y%3≠0 → y∈ys) (d : Nat) :
    Layer (afterSteps S d) d (candidates S d ys) := by
  intro x small
  rw [change_base]
  have upper := (WordGrowth.split_count d x)
  generalize e : oddCount d x=h at *
  have valid := column small
  rw [e] at valid
  rcases valid with ⟨rfl,z⟩|⟨p,l,u⟩
  · simp [candidates,z,initial]
  cases h with
  | zero => contradiction
  | succ j =>
    by_cases live : ∃ q, S (walk d x+3^(j+1)*q)
    · obtain ⟨q,a⟩ := live
      have t : (walk d x+3^(j+1)*q)%3≠0 := by
        rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
        exact u
      refine .tail _ (.tail _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩))
      exact List.mem_map.mpr ⟨_,units _ a t,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]⟩
    · have no : sectionAt S 3 (j+1) (walk d x)=dead := by
        funext q
        exact propext ⟨fun a => live ⟨q,a⟩,False.elim⟩
      simp [candidates,no]

theorem candidate_count (S : Question) (d : Nat) (ys : List Nat) :
    (candidates S d ys).length=2+d*ys.length := by
  induction d with
  | zero => simp [candidates]
  | succ d ih =>
    simp only [candidates,List.length_cons] at *
    rw [List.range_succ,List.flatMap_append,List.length_append,Nat.succ_mul]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
    omega

theorem exact_width (units : ∀ y, Exact t y → y%3≠0 → y∈ys) (d : Nat) :
    Layer (Exact (d+t)) d (candidates (Exact t) d ys) := by
  have e : Exact (d+t)=afterSteps (Exact t) d := by
    funext x
    simp only [afterSteps,Exact,walk,orbit_add]
  rw [e]
  exact width units d

theorem within_width (p : 0<t) (units : ∀ y, Within t y → y%3≠0 → y∈ys) (d : Nat) :
    Layer (Within (d+t)) d (candidates (Within t) d ys) := by
  have e : Within (d+t)=afterSteps (Within t) d := by
    funext x
    exact propext (consume d p x)
  rw [e]
  exact width units d

end Collatz.Basin
