import Collatz.StreamSeparator

/-!
# What remains on a stack after a prefix?

Use a grammar in **Greibach normal form**. The top nonterminal
is replaced by a list of nonterminals while emitting exactly one
terminal. For instance $A\to 0BC$ emits zero and replaces the
top $A$ by $BC$, with $B$ at the top. A word is accepted when
we have consumed all its digits and the stack is empty. We treat
the empty word separately.

We use a finite list of nonterminals and a bound on the right
side of a rule. The rules may allow several choices. After $n$
digits the stack still has at most $1+bn$ symbols when the
bound is $b$. To read a suffix of zeros, each pending symbol
has to generate a string of zeros. Thus the possible lengths
are sums of lengths produced by the individual symbols.
-/

namespace Collatz.Separation

structure Grammar (Q : Type) where
  alphabet : List Q
  finite : ∀ a, a ∈ alphabet
  initial : Q
  rule : Q → Nat → List Q → Prop
  bound : Nat
  short : ∀ a b w, rule a b w → w.length≤bound

namespace Grammar

variable {Q : Type} (g : Grammar Q)

def read : List Q → Nat → Nat → List Q → Prop
  | w, 0, _, z => w=z
  | [], _+1, _, _ => False
  | a::w, n+1, x, z => ∃ v, g.rule a (x%2) v ∧ read (v++w) n (x/2) z

def language : Language := fun n x => n=0 ∨ g.read [g.initial] n x []

def zeros (w : List Q) (n : Nat) := g.read w n 0 []

def yields (a : Q) : Nat → Prop := g.zeros [a]

theorem size {v z : List Q} {n x : Nat} (p : g.read v n x z) :
    z.length≤v.length+g.bound*n := by
  induction n generalizing v x with
  | zero => simp [read] at p; simp [p]
  | succ n ih =>
    cases v with
    | nil => simp [read] at p
    | cons a v =>
      obtain ⟨w,r,k⟩ := p
      have := ih k
      have := g.short _ _ _ r
      simp only [List.length_append,List.length_cons,Nat.mul_succ] at *
      omega

theorem append (v : List Q) (n x t : Nat) (z : List Q) :
    g.read v (n+t) x z ↔ ∃ s, g.read v n x s ∧ g.read s t (x/2^n) z := by
  induction n generalizing v x with
  | zero => simp [read]
  | succ n ih =>
    cases v with
    | nil => simp [Nat.succ_add,read]
    | cons a v =>
      rw [Nat.succ_add,read]
      simp only [ih,read,Nat.div_div_eq_div_mul,Nat.pow_succ']
      constructor
      · rintro ⟨w,h,s,p,q⟩
        exact ⟨s,⟨w,h,p⟩,q⟩
      · rintro ⟨s,⟨w,h,p⟩,q⟩
        exact ⟨w,h,s,p,q⟩

theorem empty (n : Nat) : g.zeros [] n ↔ n=0 := by
  cases n <;> simp [zeros,read]

theorem step (a : Q) (s : List Q) (n : Nat) :
    g.zeros (a::s) (n+1) ↔ ∃ w, g.rule a 0 w ∧ g.zeros (w++s) n := by
  simp [zeros,read]

theorem stack (s t : List Q) (n : Nat) :
    g.zeros (s++t) n ↔ ∃ i j, g.zeros s i ∧ g.zeros t j ∧ n=i+j := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro a
      simp [zeros,read] at a
      simp [a,g.empty]
    · rintro ⟨i,j,p,q,e⟩
      have : i=0 := by omega
      have : j=0 := by omega
      subst i; subst j
      simp [zeros,read] at *
      exact ⟨p,q⟩
  | succ n ih =>
    cases s with
    | nil => simp [g.empty]
    | cons a s =>
      rw [List.cons_append,g.step]
      constructor
      · rintro ⟨w,h,p⟩
        rw [← List.append_assoc,ih] at p
        obtain ⟨i,j,x,y,e⟩ := p
        exact ⟨i+1,j,(g.step _ _ _).mpr ⟨w,h,x⟩,y,by omega⟩
      · rintro ⟨i,j,x,y,e⟩
        cases i with
        | zero => simp [zeros,read] at x
        | succ i =>
          obtain ⟨w,h,p⟩ := (g.step _ _ _).mp x
          exact ⟨w,h,by rw [← List.append_assoc,ih]; exact ⟨i,j,p,y,by omega⟩⟩

theorem cons (a : Q) (s : List Q) (n : Nat) :
    g.zeros (a::s) n ↔ ∃ i j, g.yields a i ∧ g.zeros s j ∧ n=i+j :=
  g.stack [a] s n

end Grammar
end Collatz.Separation
