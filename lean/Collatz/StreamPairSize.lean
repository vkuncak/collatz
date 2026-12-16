import Collatz.StreamPairCover

/-!
# The minimum state count

For a fixed number of steps $k$, count $N_d$ different pairs
of rise count and height after $d$ steps on $0\le x<2^d$.
The exact number of states needed is
$$
 1+\sum_{d<k}2^d N_d+\sum_{h=0}^k(3^h+2^k-1).
$$
The initial one counts the rejecting sink. In Lean
(`Pairs.size`) the middle sum runs over all Chapter 64 initial
states, giving a term $2^d$ to each.

Why does a list of continuation tests give a machine? Take the
initial test for the empty prefix. On a pair of bits $a,b$, replace
the current test $f$ by $(u,v)\mapsto f(a+2u,b+2v)$. This is the
test for the extended prefix, hence it is on the list. At the
end accept if the test holds on $(0,0)$. Conversely each state of
a deterministic machine has just one test on minimally padded
continuations. This last translation between tests and machines
is a written argument.
-/

namespace Collatz.Pairs

theorem valid {k : Nat} {s : Row} (mem : s ∈ rows k) :
    s.r+s.d=k ∧ s.y<2^s.d ∧ (s.r=0 → s.c=0 ∨ s.y=0) := by
  rcases List.mem_append.mp mem with e|l
  · obtain ⟨pos,ck,fit,_⟩ := early_mem.mp e
    exact ⟨by omega,fit,fun z => False.elim (by omega)⟩
  · obtain ⟨z,ed,_,fit,_,zero⟩ := late_mem.mp l
    exact ⟨by omega,by rw [ed]; exact fit,fun _ => zero⟩

theorem no_merge {k : Nat} {s t : Row} (a : s ∈ rows k) (b : t ∈ rows k)
    (eq : s.accepts=t.accepts) : s=t := by
  obtain ⟨e,f,g⟩ := valid a
  obtain ⟨i,j,m⟩ := valid b
  obtain ⟨er,eh,ed,disj⟩ := (identify (e.trans i.symm) f j).mp eq
  cases s
  cases t
  simp only [Row.mk.injEq] at *
  omega

theorem unique_tests (k : Nat) : (tests k).Nodup := by
  rw [tests,List.nodup_cons]
  constructor
  · intro mem
    obtain ⟨s,m,eq⟩ := List.mem_map.mp mem
    obtain ⟨u,v,e,_⟩ := minimum (s:=s) (valid m).2.1
    rw [eq] at e
    exact e
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (rows_nodup k)
    exact fun a b ne eq => ne (no_merge a b eq)

def size (k : Nat) :=
  ((Stream.initialStates false k).map fun s => 2^(k-s.r)).sum +
  ((List.range (k+1)).map fun h => 3^h+2^k-1).sum + 1

theorem exact_size (k : Nat) :
    Covers k (tests k) ∧ (tests k).length=size k ∧
    ∀ l, Covers k l → size k≤l.length := by
  have eq : (tests k).length=size k := by
    simp [tests,rows,early,late,List.length_flatMap,size]
  refine ⟨all_tests k,eq,fun l cover => ?_⟩
  rw [← eq]
  exact (unique_tests k).length_le_of_subset (only_tests cover)

/-!
## Exercise 67.1

**Statement.** Why are there eight states for one step? How many
remain after the first pair of bits, excluding the sink?

<details class="proof" markdown="1">
<summary>Solution</summary>

One initial test and one sink. For multiplier 1 the possible
differences are $-1,0$. For multiplier 3 the possible differences
are $-1,0,1,2$. These six states are the live possibilities at
depths **at least** one. Only four of them can occur at depth
exactly one.

</details>

For the ordinary clock and the exponential growth rates, see
the [written comparison](results.html#r-pairs-growth) [NoLean].
-/

end Collatz.Pairs
