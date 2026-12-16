import Collatz.StreamCoverCut

/-!
# Reading in either direction

A nondeterministic finite automaton (`Basin.NFA`) may have
several initial states and several possible transitions on
each bit. A word is accepted if at least one path ends at a
final state. The state at the cut gives a rectangle for the
preceding argument. Any two paths arriving at that state
can use each other's continuations.

This even works when we reverse **every input word**, so the
machine sees the most significant digit first. The rectangles
have merely exchanged rows with columns. In contrast, the
*exact number* of states needed by a deterministic machine can
depend very much on which end of the word arrives first.
-/

namespace Collatz.Basin

structure NFA (Q : Type) where
  states : List Q
  start : Q → Prop
  finish : Q → Prop
  step : Q → Bool → Q → Prop
  valid : ∀ q, start q → q∈states
  closed : ∀ q ∈ states, ∀ b t, step q b t → t∈states

def together (S : Question) (u v : Bits) := S (value (u++v))

def orient (highFirst : Bool) (u : Bits) := if highFirst then u.reverse else u

variable {S : Question} {Q : Type} {states : List Q} {highFirst : Bool}

namespace NFA

variable (m : NFA Q)

def path (q : Q) : Bits → Q → Prop
  | [], r => q=r
  | b::w, r => ∃ t, m.step q b t ∧ path t w r

def fromStart (u : Bits) (r : Q) := ∃ q, m.start q ∧ m.path q u r
def toEnd (v : Bits) (r : Q) := ∃ q, m.path r v q ∧ m.finish q

def accepts (w : Bits) := ∃ r, m.fromStart w r ∧ m.finish r

def Solves (S : Question) (highFirst : Bool) :=
  ∀ w, m.accepts (orient highFirst w) ↔ S (value w)

theorem reaches {q r : Q} {w : Bits} (ok : q∈m.states) (p : m.path q w r) :
    r∈m.states := by
  induction w generalizing q with
  | nil => rw [path] at p; rwa [← p]
  | cons b w ih =>
    obtain ⟨t,e,a⟩ := p
    exact ih (m.closed _ ok _ t e) a

theorem split (q r : Q) (u v : Bits) :
    m.path q (u++v) r ↔ ∃ t, m.path q u t ∧ m.path t v r := by
  induction u generalizing q with
  | nil => simp [path]
  | cons b u ih =>
    simp only [List.cons_append,path,ih]
    exact ⟨fun ⟨x,l,y,a,g⟩ => ⟨y,⟨x,l,a⟩,g⟩,fun ⟨y,⟨x,l,a⟩,g⟩ => ⟨x,l,y,a,g⟩⟩

theorem midway (u v : Bits) : m.accepts (u++v) ↔
    ∃ q ∈ m.states, m.fromStart u q ∧ m.toEnd v q := by
  constructor
  · rintro ⟨t,⟨r,a,p⟩,b⟩
    obtain ⟨q,l,f⟩ := (m.split ..).mp p
    exact ⟨q,m.reaches (m.valid _ a) l,⟨r,a,l⟩,t,f,b⟩
  · rintro ⟨q,_,⟨r,a,l⟩,t,f,b⟩
    exact ⟨t,⟨r,a,(m.split ..).mpr ⟨q,l,f⟩⟩,b⟩

def cover (ok : m.Solves S highFirst) : Cover (together S) m.states := by
  cases highFirst with
  | false =>
    exact ⟨m.fromStart,m.toEnd,fun u v => (ok _).symm.trans (m.midway u v)⟩
  | true =>
    refine ⟨fun w => m.toEnd w.reverse,fun w => m.fromStart w.reverse,?_⟩
    intro u v
    rw [together,← ok,orient,ite_eq_left rfl,List.reverse_append,m.midway]
    exact exists_congr fun q => and_congr_right fun _ => and_comm

end NFA

def matrixCover (c : Cover (together S) states) (d t : Nat) : Cover (cut S d t) states :=
  ⟨fun x q => ∃ u : Bits, u.length=d ∧ value u=x ∧ c.left u q,
   fun y q => ∃ v : Bits, v.length=t ∧ value v=y ∧ c.right v q,by
    intro x y
    constructor
    · rintro ⟨a,b,h⟩
      obtain ⟨u,l,rfl⟩ := represent a
      obtain ⟨v,r,rfl⟩ := represent b
      obtain ⟨q,g,w,z⟩ := (c.spec u v).mp (by rwa [together,append,l])
      exact ⟨q,g,⟨u,l,rfl,w⟩,v,r,rfl,z⟩
    · rintro ⟨q,g,⟨u,rfl,rfl,w⟩,v,rfl,rfl,z⟩
      exact ⟨size u,size v,by rw [← append];exact (c.spec ..).mpr ⟨q,g,w,z⟩⟩⟩

def residualCover {fs : List Question} (e : Stores 2 S fs) : Cover (together S) fs :=
  ⟨fun u f => sectionAt S 2 u.length (value u)=f,fun v f => f (value v),by
    intro u v
    rw [together,append]
    exact ⟨fun h => ⟨_,e _ _ (size u),rfl,h⟩,fun ⟨_,_,rfl,h⟩ => h⟩⟩

end Collatz.Basin
