import Collatz.StreamPreimage

/-!
# Why minimization is simple here

Two terminal questions suffice for an empty set and for
$\{0\}$. The first rejects every suffix. The second accepts
the empty suffix and arbitrarily many zeros. In particular
one must **keep** this latter state after the last significant
bit. For all other finite questions, the largest possible
continuation strictly decreases whenever it is still positive.

We can identify nodes by their two children. Membership of 0
is already determined by the 0 child, and every positive value
has a first bit and a shorter remaining value. Store just one
node for each distinct pair. Including the two terminal loops,
this gives the smallest deterministic graph.

For any question supported in $[0,2^n]$ there are at most
$1+2+\cdots+2^n$ prefixes to consider before only the two
terminal answers remain. In particular both backwards searches
give regular languages at every finite step.
-/

namespace Collatz.Basin

def dead : Question := fun _ => False
def zeros : Question := fun q => q=0

def bounded (S : Question) (n : Nat) := ∀ x, S x → x≤2^n

def finiteList (S : Question) (n : Nat) :=
  dead::zeros::((List.range (n+1)).flatMap fun d =>
    (List.range (2^d)).map (sectionAt S 2 d))

variable {S R : Question} {n d x b : Nat}

theorem pair (a : child S 0=child R 0) (b : child S 1=child R 1) : S=R := by
  funext q
  have key : child S (q%2)=child R (q%2) := by
    rcases (show q%2=0 ∨ q%2=1 by omega) with h|h
    · rwa [h]
    · rwa [h]
  simpa [child,sectionAt,Nat.mod_add_div] using congrFun key (q/2)

theorem terminals : child dead 0=dead ∧ child dead 1=dead ∧
    child zeros 0=zeros ∧ child zeros 1=dead := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> funext q <;> simp [child,zeros,dead,sectionAt] <;> omega

theorem trim (bound : bounded S n) (big : n<d) (x : Nat) :
    sectionAt S 2 d x=dead ∨ sectionAt S 2 d x=zeros := by
  have le : ∀ q, sectionAt S 2 d x q → q=0 := by
    intro q m
    have l := bound _ m
    apply Classical.byContradiction
    intro no
    have := Nat.le_mul_of_pos_right (2^d) (show 0<q by omega)
    have := Nat.pow_lt_pow_right (by decide : 1<2) big
    omega
  by_cases z : S x
  · right
    funext q
    exact propext ⟨le q,fun e => by rw [zeros] at e;simpa [sectionAt,e] using z⟩
  · left
    funext q
    exact propext ⟨fun m => z (by simpa [sectionAt,le q m] using m),False.elim⟩

theorem finite (bound : bounded S n) : Stores 2 S (finiteList S n) := by
  intro d x fit
  by_cases e : d≤n
  · refine .tail _ (.tail _ (List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),?_⟩))
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr fit,rfl⟩
  · rcases trim bound (show n<d by omega) x with a|a <;> simp [finiteList,a]

theorem full_size (S : Question) (n : Nat) : (finiteList S n).length=2^(n+1)+1 := by
  induction n with
  | zero => simp [finiteList]
  | succ n ih =>
    simp only [finiteList,List.length_cons] at *
    rw [List.range_succ,List.flatMap_append,List.length_append,Nat.pow_succ 2 (n+1)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,List.length_range]
    omega

theorem basic_bound (bound : bounded S n) : Budget S (2^(n+1)+1) :=
  minimal.mpr ⟨_,finite bound,Nat.le_of_eq (full_size S n)⟩

theorem levels (n : Nat) : Regular (Exact n) ∧ Regular (Within n) := by
  exact ⟨⟨_,basic_bound (n:=n) (fun _ h => largest ⟨n,Nat.le_refl _,h⟩)⟩,
    ⟨_,basic_bound (n:=n) (fun _ h => largest h)⟩⟩

end Collatz.Basin
