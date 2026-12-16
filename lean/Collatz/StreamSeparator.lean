import Collatz.StreamFalsePath

/-!
# Chapter overview

[Chapter 72](Chapter72.html) asked whether a fixed finite
machine could keep all surviving prefixes yet rule out every
positive integer. It cannot. What if we give it a stack?

We prove that this approach would require a **time bound**.
On every positive $x$, the first coefficient contraction must
arrive by a constant times the number of binary digits. Conversely that very bound would
already give a cover checkable with a single counter.

**Open question** Is there a uniform constant times the bit length
by which every positive start has a coefficient contraction?
The Lean statement is (`Separation.LogTime`).

A cover need only reject **one** prefix along each positive
integer's digits, continued with zeros (`Separation.Blocks`).
It can accept a longer prefix after rejecting a shorter one.
A key point is to handle this possibility in the proof.
-/

/-!
# From one repeated length increment to a time bound

A language $L$ takes a width and the unsigned value of a
low-bit-first word. Say that it permits **extending long zero
suffixes**. There are fixed $B,D$ with $D>0$ such that, once
at least $Bn$ zeros follow an $n$-bit word, acceptance persists
on appending $D$ more zeros. The same $D$ has to work for
all underlying words.

Suppose $x$ has $n$ digits. If its low bits still survive at
length $(1+B+D)n$, the cover must have accepted all prefixes so
far. It accepted at least $D$ consecutive lengths starting at
$n+Bn$. Each such length now gives an arithmetic progression
of accepted lengths. Together they cover every remaining length.
-/

namespace Collatz.Separation

open Coverage

abbrev Language := Nat → Nat → Prop

def Covers (L : Language) := ∀ n x, x<2^n → ¬Contracts n x → L n x

def Blocks (L : Language) := ∀ x, 0<x → ∃ n, ¬L n (x%2^n)

def Repeats (L : Language) := ∃ B D : Nat, 0<D ∧
  ∀ n x, 0<n → x<2^n → ∀ j, B*n≤j → L (n+j) x → L (n+j+D) x

def LogTime : Prop := ∃ C : Nat, ∀ n x, 0<x → x<2^n → Contracts (C*n) x

variable {L : Language} {x n t k : Nat}

theorem covers_prefix (cover : Covers L) (live : ¬Contracts k x) (early : t≤k) :
    L t (x%2^t) := by
  apply cover t _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro c
  have real := (contract_lift (Nat.le_refl t) _ (x/2^t)).mpr c
  rw [Nat.mod_add_div] at real
  obtain ⟨i,l,p⟩ := real
  exact live ⟨i,Nat.le_trans l early,p⟩

theorem deadline {B D : Nat} (cover : Covers L) (blocks : Blocks L) (p : 0<D)
    (more : ∀ n x, 0<n → x<2^n → ∀ j, B*n≤j → L (n+j) x → L (n+j+D) x) :
    ∀ n x, 0<x → x<2^n → Contracts ((1+B+D)*n) x := by
  intro n x pos fit
  have pn : 0<n := by cases n <;> simp_all
  have enough : n+B*n+D≤(1+B+D)*n := by
    have := Nat.le_mul_of_pos_right D pn
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  apply Classical.byContradiction
  intro live
  obtain ⟨t,no⟩ := blocks x pos
  apply no
  clear no
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : t≤(1+B+D)*n
    · exact covers_prefix cover live early
    let j := t-n-D
    have l : B*n≤j := by unfold j; omega
    have a : n+j<t := by unfold j; omega
    have e := ih (n+j) a
    have small := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n j))
    rw [Nat.mod_eq_of_lt small] at e
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt a))),show t=n+j+D by unfold j; omega]
    exact more n x pn fit j l e

theorem necessary (cover : Covers L) (blocks : Blocks L) (pump : Repeats L) :
    LogTime := by
  obtain ⟨B,D,p,more⟩ := pump
  exact ⟨1+B+D,deadline cover blocks p more⟩

/-!
# A counter is enough in the converse direction

Suppose the time bound is $Cn$. Keep the empty word and keep
each nonzero word of length $t$ only if $t<Cn$, where $n$ is
the position of the last 1 counted from one. The number of
trailing zeros must be less than $(C-1)n$. Reading from the
low end, a counter machine can guess which 1 is the last.
Before and including that digit, add $C-1$ to the counter per
digit. Thereafter require only zeros and subtract one per zero.
Accept with a strictly positive remainder.

Any sufficiently long padding is rejected, so the extension
condition holds vacuously for this cover. The real work in a
proof of convergence by this route would be showing it covers
the surviving words.
-/

def counter (C : Nat) : Language := fun d x =>
  d=0 ∨ ∀ n, x<2^n → d<C*n

theorem counter_cover {C : Nat} (early : ∀ n x, 0<x → x<2^n → Contracts (C*n) x) :
    Covers (counter C) := by
  intro d x _ live
  rcases Nat.eq_zero_or_pos d with zero|pos
  · exact Or.inl zero
  right
  intro n fit
  have p : 0<x := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact live ⟨1,pos,by decide⟩
  obtain ⟨i,l,e⟩ := early n x p fit
  exact Nat.lt_of_not_le (fun h => live ⟨i,Nat.le_trans l h,e⟩)

theorem counter_blocks (C : Nat) : Blocks (counter C) := by
  intro x _
  let n := C*x+1
  refine ⟨n,?_⟩
  rintro (z|e)
  · unfold n at z; omega
  have h := e x (Nat.lt_of_le_of_lt (Nat.mod_le _ _) Nat.lt_two_pow_self)
  unfold n at h
  omega

theorem counter_repeats (C : Nat) : Repeats (counter C) := by
  refine ⟨C,1,by decide,?_⟩
  intro n x p l j high hit
  rcases hit with zero|e
  · omega
  have := e n l
  omega

theorem equivalence : (∃ L, Covers L ∧ Blocks L ∧ Repeats L) ↔ LogTime := by
  constructor
  · rintro ⟨_,cover,blocks,pump⟩
    exact necessary cover blocks pump
  · rintro ⟨C,early⟩
    exact ⟨counter C,counter_cover early,counter_blocks C,counter_repeats C⟩

theorem no_escape (h : LogTime) : ¬∃ x, 0<x ∧ Escapes T x := by
  obtain ⟨C,early⟩ := h
  apply Coverage.no_escape.mp
  intro x p
  exact padding.mpr (fun f => forever.mp f _ (early _ x p Nat.lt_two_pow_self))

end Collatz.Separation
