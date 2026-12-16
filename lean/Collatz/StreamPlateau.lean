import Collatz.StreamRigidity

/-!
# Chapter overview

Imagine studying the backwards languages one finite table at
a time. The row fixes $d$ low bits of the input. The column
selects $k$ high bits. The entry says whether the start
reaches 1 by step $n$ (`Basin.Within`). Two rows that agree
throughout the table can use the same state after $d$ bits.

There are two ways to enlarge this experiment. If we first
let the deadline go to infinity, a surprisingly weak bound
on the number of rows would imply Collatz. If we first allow
arbitrary high bits, the eventual number of different rows
has an unconditional answer. It is **as large as the forward
arithmetic allows** (`Basin.full_cut`).

The distinction explains why it can be hard to see a simple
limit in a plot of machine sizes.
-/

/-!
# A single plateau would suffice

At depth $d$ a row of the limiting language is the whole
question $q\mapsto S(x+2^d q)$ about an unread integer.
Here $S$ denotes eventual arrival at 1. Each such row also
occurs at depth $d+1$. Just use the low value $2x$, since
$S(2y)=S(y)$.

If no new row appears at the next depth, the old list is
closed under both bit transitions. It already includes
the initial row. We have a finite machine and can apply
[Chapter 80](Chapter80.html). Conversely if there is no
finite machine, every single step adds a new row.
-/

namespace Collatz.Basin

def Row (S R : Question) (d : Nat) := ∃ x, x<2^d ∧ sectionAt S 2 d x=R

def Plateau (S : Question) (d : Nat) := ∀ R, Row S R (d+1) → Row S R d

variable {S R : Question} {d x b : Nat} {fs : List Question}

theorem Row.higher (a : Invariant S) (p : Row S R d) : Row S R (d+1) := by
  obtain ⟨x,l,rfl⟩ := p
  refine ⟨2*x,by rw [Nat.pow_succ'];omega,?_⟩
  funext q
  simp only [sectionAt,Nat.pow_succ',Nat.mul_assoc,← Nat.mul_add]
  exact propext (a.double _)

theorem Row.child (p : Row S R d) (l : b<2) : Row S (Basin.child R b) (d+1) := by
  obtain ⟨x,fit,rfl⟩ := p
  exact ⟨_,Pairs.extend fit (show b<2^1 from l),(add_high S d x b).symm⟩

theorem first_row (a : Invariant S) (d : Nat) : Row S S d := by
  induction d with
  | zero => exact ⟨0,by decide,initial S 2⟩
  | succ d ih => exact ih.higher a

theorem Plateau.regular (p : Plateau S d) (a : Invariant S) : Regular S := by
  apply criterion.mpr
  refine ⟨(List.range (2^d)).map (sectionAt S 2 d),fun j x l => ?_⟩
  have r : Row S (sectionAt S 2 j x) d :=
    by_bits (P:=fun f => Row S f d) (first_row a d)
      (fun _ h _ bit => p _ (h.child bit)) ⟨j,x,l,rfl⟩
  obtain ⟨y,fit,e⟩ := r
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr fit,e⟩

theorem growth (a : Invariant S) (infinite : ¬Regular S) (d : Nat) :
    ∃ fs : List Question, fs.length=d+1 ∧ fs.Nodup ∧ ∀ R ∈ fs, Row S R d := by
  induction d with
  | zero =>
    refine ⟨[S],rfl,by simp,?_⟩
    simpa using first_row a 0
  | succ d ih =>
    obtain ⟨fs,l,u,e⟩ := ih
    have fresh : ∃ R, Row S R (d+1) ∧ ¬Row S R d := by
      apply Classical.byContradiction
      intro no
      exact infinite (Plateau.regular (d:=d) (fun r q =>
        Classical.byContradiction fun bad => no ⟨r,q,bad⟩) a)
    obtain ⟨R,r,absent⟩ := fresh
    refine ⟨R::fs,by simp [l],List.nodup_cons.mpr ⟨fun h => absent (e R h),u⟩,?_⟩
    intro V h
    rcases List.mem_cons.mp h with rfl|mem
    · exact r
    exact (e V mem).higher a

theorem short_layer (a : Invariant S) (k : Layer S d fs) (small : fs.length≤d) :
    Regular S := by
  apply Classical.byContradiction
  intro infinite
  obtain ⟨rs,l,un,m⟩ := growth a infinite d
  have s : rs ⊆ fs := by
    intro R h
    obtain ⟨x,fit,rfl⟩ := m R h
    exact k x fit
  have b := un.length_le_of_subset s
  omega

end Collatz.Basin
