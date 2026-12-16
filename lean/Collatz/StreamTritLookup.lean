import Collatz.StreamTritVisit

/-!
# An executable table entry

How could we find out what to write in a node? For $a$
rises a winner can take at most $2a$ steps because
$2^s\le3^a$. Use the [inverse search](Chapter88.html) with
the ordinary winning test (`Multiplier.rejected` detects
its failure). The search yields a pair of natural numbers
or no entry. A lookup at an arbitrary target first reduces
the target to $a$ trits and afterwards restores the high
part (`Credit.lookup`).

This gives a short specification with a correctness proof.
For speed we can populate many entries together by growing
the surviving binary words, as in [the earlier tree
calculation](results.html#r-word-choice).
-/

namespace Collatz.Credit

open Multiplier

def label (a z : Nat) : Answer :=
  inspect (fun s v => decide (oddCount s v=a ∧ ¬rejected v s)) (2*a) 0 z

def lookup (y a : Nat) : Answer :=
  (label a (y%3^a)).map fun (s,v) => (s,v+2^s*(y/3^a))

variable {y a z s v d x : Nat}

theorem label_some (e : label a z=some (s,v)) : Visit z a s v := by
  obtain ⟨k,i,_,b,f⟩ := found e
  rw [Nat.zero_add] at b
  have ⟨g,h⟩ := of_decide_eq_true k
  exact ⟨b.symm ▸ f,g,fun u => h ((rejected_iff_loss ..).mpr u)⟩

theorem label_iff : label a z=some (s,v) ↔ Visit z a s v := by
  refine ⟨label_some,?_⟩
  intro p
  cases e : label a z with
  | none =>
    have h := missed e p.limit p.1
    simp [rejected_iff_loss,p.2.1,p.2.2] at h
  | some t =>
    obtain ⟨i,u⟩ := t
    obtain ⟨rfl,rfl⟩ := (label_some e).equal p
    rfl

theorem lookup_iff : lookup y a=some (s,v) ↔ Visit y a s v := by
  constructor
  · rw [lookup]
    cases e : label a (y%3^a) with
    | none => intro f; contradiction
    | some t =>
      obtain ⟨i,u⟩ := t
      intro h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact at_trit (label_some e)
  intro p
  rw [lookup,label_iff.mpr p.reduce.1]
  simp only [Option.map_some]
  exact congrArg (fun z => some (s,z)) p.reduce.2.symm

theorem lookup_marked : lookup y a≠none ↔ Marked y a := by
  constructor
  · intro h
    cases e : lookup y a with
    | none => contradiction
    | some t =>
      obtain ⟨i,u⟩ := t
      exact ⟨i,u,lookup_iff.mp e⟩
  rintro ⟨i,u,p⟩
  rw [lookup_iff.mpr p]
  exact nofun

def query (y h r : Nat) :=
  (List.range r).any fun j => (lookup y (h+(j+1))).isSome

theorem query_correct (p : ¬Loss x d) (r : Nat) :
    query (walk d x) (oddCount d x) r=true ↔ byRises d r x := by
  have b : Visit (walk d x) (oddCount d x) d x := ⟨rfl,rfl,p⟩
  rw [query,List.any_eq_true,b.loses]
  simp only [List.mem_range,Option.isSome_iff_ne_none,lookup_marked]
  constructor
  · rintro ⟨j,l,f⟩
    exact ⟨_,by omega,by omega,f⟩
  rintro ⟨a,l,m,w⟩
  refine ⟨a-oddCount d x-1,by omega,?_⟩
  rwa [show oddCount d x+(a-oddCount d x-1+1)=a by omega]

end Collatz.Credit
