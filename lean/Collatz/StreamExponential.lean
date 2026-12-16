import Collatz.StreamNFA

/-!
# Exponential cost even with a free clock

Fix $k\ge1$. At any deadline $n\ge36k$ take a cut with
$d\ge16k$ low bits and $t\ge20k$ high bits, $d+t=n$.
Use $r=4k$ and $s=t-r$. The $2^k$ ancestors of 1 at time
$r$ give an **identity matrix** of size $2^k$ inside the
table of answers on $n$-bit strings. In that square all
diagonal entries are true and all other entries false.

This works for the question of being at 1 **at** time $n$
and for visiting 1 **by** time $n$. In fact it works for any
test accepting the former and rejecting everything outside
the latter (`Basin.Between`). It already forces $2^k$ states
at that cut. Thus all the following versions require
exponentially many states.

* Deterministic or nondeterministic, in either reading direction.
* With or without a separate clock.
* Even for fixed input length $n$, provided leading zeros are allowed.

For the streaming storage of a deterministic machine this
means **linearly many bits** in the deadline. It says nothing
by itself about the size of a circuit on all input wires at
once. Nor does a growing sequence of minimum sizes determine
the size of an automaton for the union.
-/

namespace Collatz.Basin

variable {S : Question} {k n d t : Nat} {Q : Type} {states : List Q}

theorem exact_between (n : Nat) : Between n (Exact n) :=
  ⟨fun _ h => h,fun _ h => ⟨n,Nat.le_refl _,h⟩⟩

theorem within_between (n : Nat) : Between n (Within n) :=
  ⟨fun _ h => ⟨n,Nat.le_refl _,h⟩,fun _ h => h⟩

theorem square (test : Between (d+t) S) (l : 16*k≤d) (u : 20*k≤t) (p : 0<k) :
    Matrix S d t (2^k) := by
  obtain ⟨a,fam⟩ := many k
  let s := t-4*k
  have e : t=s+4*k := by unfold s;omega
  rw [e] at test ⊢
  exact identity test (by omega) (by omega) (by unfold s; omega) fam

theorem layer (test : Between (d+t) S) (l : 16*k≤d) (u : 20*k≤t) (p : 0<k)
    (m : Cover (cut S d t) states) : 2^k≤states.length :=
  (square test l u p).lower m

def fromLayer {fs : List Question} (kept : Layer S d fs) (t : Nat) :
    Cover (cut S d t) fs :=
  ⟨fun x f => x<2^d ∧ sectionAt S 2 d x=f,fun y f => y<2^t ∧ f y,by
    intro x y
    exact ⟨fun ⟨a,b,h⟩ => ⟨_,kept x a,⟨a,rfl⟩,b,h⟩,
      fun ⟨_,_,⟨a,rfl⟩,b,h⟩ => ⟨a,b,h⟩⟩⟩

theorem transfer {r m s : Nat} {a : Nat → Nat} {fs : List Question}
    (test : Between (d+(s+r)) S) (p : 0<r) (time : 4*r≤d) (long : 4*r≤s)
    (fam : Family r m a) (kept : Layer S d fs) : m≤fs.length :=
  (identity test p time long fam).lower (fromLayer kept _)

theorem exponential (test : Between n S) (time : 36*k≤n) (p : 0<k)
    (c : Cover (together S) states) : 2^k≤states.length := by
  have e : n=16*k+(n-16*k) := by omega
  rw [e] at test
  exact layer test (Nat.le_refl _) (by omega) p (matrixCover c _ _)

theorem nondeterministic (test : Between n S) (time : 36*k≤n) (p : 0<k)
    {m : NFA Q} {direction : Bool} (ok : m.Solves S direction) :
    2^k≤m.states.length :=
  exponential test time p (m.cover ok)

theorem deterministic (test : Between n S) (time : 36*k≤n) (p : 0<k)
    {m : Nat} (ok : Budget S m) : 2^k≤m := by
  obtain ⟨fs,stores,l⟩ := minimal.mp ok
  exact Nat.le_trans (exponential test time p (residualCover stores)) l

/-!
## Exercise 79.1

**Statement.** At $n=360$, which cuts are covered by the
bound with $k=9$? What if $k=10$?

<details class="proof" markdown="1">
<summary>Solution</summary>

For $k=9$ take $144\le d\le180$. Each layer in that interval
needs at least 512 states. For $k=10$ only $d=160$ qualifies,
and the lower bound at that cut is 1,024 states. These are
lower bounds. The exact state counts already observed for
smaller deadlines suggest considerable room to improve them.

</details>
-/

end Collatz.Basin
