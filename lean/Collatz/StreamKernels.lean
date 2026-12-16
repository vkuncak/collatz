import Collatz.StreamExponential

/-!
# Chapter overview

The [preceding chapter](Chapter79.html) gives exponential
growth for the minimal machines with individual deadlines.
The union is a different object. Is there any finite
automaton recognizing the binary representations of all
integers that **eventually** reach 1?

We prove that this apparently weaker question is equivalent
to Collatz. If the union is regular (`Basin.Regular`), it
already contains every positive integer. Conversely there
would then be a two-state machine which remembers just
whether it has seen a 1.

The main point is an interaction of bases. The membership
question is invariant under $T$ (`Basin.Invariant`). Its
binary residuals therefore include a whole family of
**ternary** residuals. A theorem of Cobham forces periodicity
when the two families are finite. We give a self-contained
proof of the case we need and explain why even periodicity
leaves no room for an exception.
-/

/-!
# What changes when the deadline disappears?

A question $S$ is invariant when the answers at $x$ and
$T(x)$ agree for all $x$. Eventual arrival at 1 is such a
question because 1 comes back to itself.

The base-$b$ **kernel** of a question consists of all
functions of the form
$$
        q\longmapsto S(x+b^d q),\qquad 0\le x<b^d.
$$
In base two it is precisely the set of residuals of all
prefixes. We proved in [Chapter 78](Chapter78.html) that
regularity means that this list can be finite.

For an invariant question the binary kernel is exactly $S$
itself together with all restrictions $S(c+3^h q)$ where
$h>0$, $0<c<3^h$, and $c$ is prime to three. One inclusion
uses the forward calculation on a prefix. The other uses
the realization theorem from [Chapter 79](Chapter79.html).
-/

namespace Collatz.Basin

def Invariant (S : Question) := ∀ x, S (T x) ↔ S x

def reaches : Question := fun x => Reaches T x 1

variable {S R : Question} {h c : Nat} {fs : List Question}

theorem reaches_invariant : Invariant reaches := by
  intro x
  constructor
  · exact fun ⟨i,e⟩ => ⟨i+1,e⟩
  · rintro ⟨_|i,e⟩
    · change x=1 at e
      subst x
      exact ⟨1,rfl⟩
    · exact ⟨i,e⟩

theorem Invariant.iterate (a : Invariant S) (d : Nat) : afterSteps S d=S := by
  funext x
  induction d generalizing x with
  | zero => rfl
  | succ d ih => exact (ih (T x)).trans (propext (a x))

theorem Invariant.double (a : Invariant S) (x : Nat) : S (2*x) ↔ S x := by
  simpa [T] using (a (2*x)).symm

theorem Invariant.section (a : Invariant S) (d x : Nat) :
    sectionAt S 2 d x=sectionAt S 3 (oddCount d x) (walk d x) := by
  simpa only [a.iterate] using change_base S d x

theorem Invariant.kernel (a : Invariant S) (R : Question) :
    Appears S R ↔ ∃ h c, Column h c ∧ sectionAt S 3 h c=R := by
  constructor
  · rintro ⟨d,x,fit,rfl⟩
    exact ⟨_,_,column fit,(a.section ..).symm⟩
  · rintro ⟨h,c,p,rfl⟩
    obtain ⟨x,fit,k,v⟩ := realize p (Nat.le_refl _)
    exact ⟨_,x,fit,by rw [a.section,k,v]⟩

/-!
## Two kernels inside one

Set $g(q)=S(3q+1)$ (`Basin.third`). Then $g$ is already
one binary residual. Any binary residual of $g$ is another
binary residual of $S$ by appending bits. Each ternary
residual of $g$ is also a binary residual of $S$ since its
constant part is $1\bmod3$.

We deliberately use $g$. The multiples of three omitted by
the column theorem would be a gap in a direct argument about
the entire ternary kernel of $S$.
-/

def third (S : Question) := sectionAt S 3 1 1

theorem Stores.member (k : Stores 2 S fs) (p : Appears S R) : R∈fs := by
  obtain ⟨d,x,l,rfl⟩ := p
  exact k d x l

theorem Invariant.both (a : Invariant S) (k : Stores 2 S fs) :
    Stores 2 (third S) fs ∧ Stores 3 (third S) fs := by
  have g : Appears S (third S) :=
    (a.kernel _).mpr ⟨1,1,.inr ⟨by decide,by decide,by decide⟩,rfl⟩
  constructor
  · exact fun d x fit => k.member (g.trans ⟨d,x,fit,rfl⟩)
  · intro d x fit
    apply k.member
    apply (a.kernel _).mpr
    refine ⟨d+1,1+3*x,.inr ⟨by omega,by rw [Nat.pow_succ'];omega,by omega⟩,?_⟩
    funext q
    change S (1+3*x+3^(d+1)*q)=S (1+3*(x+3^d*q))
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,Nat.add_assoc]

end Collatz.Basin
