import Collatz.StreamFiniteChange

/-!
# Sampling exact dates in an arbitrary set

Take any set $A$ of permitted dates. We ask whether the
orbit is at 1 at **some** of them (`Basin.VisitOn`).
There is no computability assumption about $A$.

* Finitely many dates give a regular language.
* Arbitrarily late dates of both parities give the entire
  basin. Its regularity is equivalent to Collatz.
* If just one parity occurs arbitrarily late, we have one
  of the two nonregular languages with a finite change.
  That language cannot be regular.

For example, the powers of two give a nonregular language
while the squares give the entire basin. This statement
allows repeated visits after the first one.
-/

namespace Collatz.Basin

def VisitOn (A : Question) : Question := fun x => ∃ t, A t ∧ Exact t x

def Often (A : Question) (i : Nat) := ∀ N, ∃ j, N≤j ∧ A (2*j+i)

def Sampling (A : Question) (i : Nat) : Question :=
  fun x => ∃ j, A (2*j+i) ∧ Exact (2*j+i) x

variable {A : Question} {i x : Nat}

theorem Often.answers (a : Often A i) (x : Nat) : Sampling A i x ↔ Phase i x := by
  constructor
  · exact fun ⟨n,_,h⟩ => ⟨n,h⟩
  rintro ⟨n,v⟩
  obtain ⟨j,l,b⟩ := a n
  exact ⟨j,b,by rw [show 2*j+i=2*(j-n)+(2*n+i) by omega];exact wait_even v _⟩

theorem few_dates (a : ¬Often A i) : ∃ L, ∀ x, L≤x → ¬Sampling A i x := by
  have e : ∃ N, ∀ j, N≤j → ¬A (2*j+i) := by
    apply Classical.byContradiction
    intro no
    exact a (fun N => Classical.byContradiction fun k =>
      no ⟨N,fun j b h => k ⟨j,b,h⟩⟩)
  obtain ⟨N,r⟩ := e
  refine ⟨2^(2*N+i)+1,?_⟩
  rintro x l ⟨j,p,h⟩
  have v : j<N := Nat.lt_of_not_ge (fun g => r j g p)
  have k := largest (n:=2*N+i) ⟨_,by omega,h⟩
  omega

theorem visits (A : Question) (x : Nat) :
    VisitOn A x ↔ Sampling A 0 x ∨ Sampling A 1 x := by
  constructor
  · rintro ⟨k,c,h⟩
    rcases (show k=2*(k/2)+0 ∨ k=2*(k/2)+1 by omega) with e|e
    · exact .inl ⟨k/2,by rw [← e];exact c,by rw [← e];exact h⟩
    exact .inr ⟨k/2,by rw [← e];exact c,by rw [← e];exact h⟩
  · rintro (⟨n,c,p⟩|⟨n,c,p⟩) <;> exact ⟨_,c,p⟩

theorem both_dates (a : Often A 0) (b : Often A 1) : VisitOn A=reaches := by
  funext x
  apply propext
  rw [visits,a.answers,b.answers,split_phase]

theorem scheduled (A : Question) :
    Regular (VisitOn A) ↔
      (¬Often A 0 ∧ ¬Often A 1) ∨ (Often A 0 ∧ Often A 1 ∧ CollatzConjecture) := by
  by_cases a : Often A 0
  · by_cases b : Often A 1
    · rw [both_dates a b,union_regular]
      simp [a,b]
    obtain ⟨L,h⟩ := few_dates b
    have e : AgreeFrom (Phase 0) (VisitOn A) L := by
      intro x l
      simp [visits,a.answers,h x l]
    exact ⟨fun r => False.elim (phases_irregular.1 (e.regular r)),by simp [a,b]⟩
  obtain ⟨K,k⟩ := few_dates a
  by_cases b : Often A 1
  · have e : AgreeFrom (Phase 1) (VisitOn A) K := by
      intro x l
      simp [visits,b.answers,k x l]
    exact ⟨fun r => False.elim (phases_irregular.2 (e.regular r)),by simp [a,b]⟩
  obtain ⟨L,h⟩ := few_dates b
  have small : bounded (VisitOn A) (K+L) := by
    intro x v
    have high := Nat.lt_two_pow_self (n:=K+L)
    rcases (visits A x).mp v with e|e
    · have t := Nat.lt_of_not_ge fun c => k x c e
      omega
    have t := Nat.lt_of_not_ge fun c => h x c e
    omega
  exact ⟨fun _ => .inl ⟨a,b⟩,fun _ => ⟨_,basic_bound small⟩⟩

end Collatz.Basin
