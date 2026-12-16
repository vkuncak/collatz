import Collatz.StreamPadded

/-!
# Exactly what is a state?

If $S$ is a set of numbers and we have read $d$ low digits
of value $x$, the unread part $q$ will give the number
$x+2^d q$. Our new question is membership in
$$
                    S_{d,x}=\{q:x+2^dq\in S\}.
$$
Call this the **residual** of the prefix (`Basin.sectionAt`).
It tells us everything we still need to know. The empty
continuation is accepted exactly when $0\in S_{d,x}$.
A next bit $b$ replaces the question by its restriction to
$2q+b$ (`Basin.child`).

Suppose two residuals differ. There is some $q$ on which
their answers differ. The binary representation of that $q$
is a distinguishing continuation, even when one of the
prefixes ends in zero. So a deterministic machine with $m$
reachable states must have a list of at most $m$ residuals
covering every prefix. Conversely any such list suffices.
This is the residual characterization of regular languages
applied to our convention for padding.
-/

namespace Collatz.Basin

open Coverage

abbrev Question := Nat → Prop

def sectionAt (S : Question) (b d x : Nat) : Question := fun q => S (x+b^d*q)

def child (S : Question) (a : Nat) := sectionAt S 2 1 a

def Stores (b : Nat) (S : Question) (fs : List Question) :=
  ∀ d x, x<b^d → sectionAt S b d x ∈ fs

def Automatic (b : Nat) (S : Question) := ∃ fs, Stores b S fs

def Runs (S : Question) {Q : Type} (m : Reader Q) (states : List Q) :=
  ∀ d x, x<2^d → m.run m.initial d x ∈ states ∧
    (m.accept (m.run m.initial d x) ↔ S x)

def Budget (S : Question) (n : Nat) :=
  ∃ (Q : Type) (m : Reader Q) (states : List Q), Runs S m states ∧ states.length≤n

def Regular (S : Question) := ∃ n, Budget S n

def observer (S : Question) : Reader Question := ⟨S,child,fun s => s 0⟩

variable {S : Question} {n d x : Nat}

theorem initial (S : Question) (b : Nat) : sectionAt S b 0 0=S := by
  funext q
  simp [sectionAt]

theorem observed (S : Question) (d x : Nat) :
    (observer S).run S d x=sectionAt S 2 d (x%2^d) := by
  have aux (s : Question) (r : Nat) (y : Nat) (fit : y<2^r) :
      (observer S).run s r y=sectionAt s 2 r y := by
    induction r generalizing s y with
    | zero =>
      have : y=0 := by simp at fit;omega
      simp [this,initial,Reader.run]
    | succ r ih =>
      rw [Nat.pow_succ] at fit
      rw [Reader.run,ih _ _ (by omega)]
      funext q
      change s (y%2+2*(y/2+2^r*q))=s (y+2^(r+1)*q)
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div]
  have e : (observer S).run S d x=(observer S).run S d (x%2^d) := by
    have k := (observer S).append S 0 (x/2^d) (Nat.mod_lt x (Nat.two_pow_pos d))
    rwa [Nat.mod_add_div,Reader.run] at k
  exact e.trans (aux _ _ _ (Nat.mod_lt x (Nat.two_pow_pos d)))

theorem implements {fs : List Question} (good : Stores 2 S fs) :
    Runs S (observer S) fs := by
  intro d x l
  change (observer S).run S d x ∈ fs ∧ ((observer S).run S d x 0 ↔ S x)
  rw [observed,Nat.mod_eq_of_lt l]
  exact ⟨good d x l,by simp [sectionAt]⟩

def response {Q : Type} (m : Reader Q) (s : Q) : Question := fun q => m.accept (m.run s q q)

theorem recovers {Q : Type} {m : Reader Q} {qs : List Q} (works : Runs S m qs)
    (fit : x<2^d) : response m (m.run m.initial d x)=sectionAt S 2 d x := by
  funext q
  apply propext
  have e := (works _ _ (Pairs.extend fit (show q<2^q from Nat.lt_two_pow_self))).2
  rwa [m.append _ _ _ fit] at e

theorem minimal : Budget S n ↔ ∃ fs, Stores 2 S fs ∧ fs.length≤n := by
  constructor
  · rintro ⟨Q,m,qs,works,bound⟩
    refine ⟨qs.map (response m),?_,by simpa using bound⟩
    intro d x fit
    exact List.mem_map.mpr ⟨_,(works d x fit).1,recovers works fit⟩
  · rintro ⟨fs,h,l⟩
    exact ⟨_,_,fs,implements h,l⟩

theorem criterion : Regular S ↔ Automatic 2 S := by
  constructor
  · rintro ⟨n,a⟩
    obtain ⟨fs,b,_⟩ := minimal.mp a
    exact ⟨fs,b⟩
  · rintro ⟨fs,h⟩
    exact ⟨_,minimal.mpr ⟨fs,h,Nat.le_refl _⟩⟩

end Collatz.Basin
