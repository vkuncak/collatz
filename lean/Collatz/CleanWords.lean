import Collatz.Spacing
import Collatz.GreedyGap
import Collatz.Index

/-!
# When records and landings fit together

Start in $S=27\mathbb N+20$ and take a **positive** number $r$
of rises followed by $01$. This gives a first return with exactly
one fall. After the first rise the residue is 17, then 26 for
any further rises. Halving gives 22 or 13 respectively. The
following rise gives 20 in both cases. None of the intermediate
residues is 1 or 20.

The rule works repeatedly. Start with at least one rise, put at least two
rises between falls, and stop one rise after the last fall
(`CleanReturn.script`). Each fall and the next rise finish one return. Every
remaining rise belongs to the next return. This identifies the shortcut time
and the number of iterations of `landing` on the same path
(`CleanReturn.Chain`). For example

$$
          11101\,1101\,01
$$

would fail the rule at its last two falls. By contrast
$11101\,1101\,101$ gives three returns. This is why we cut one
step before the final record when the last fall is followed by
exactly two rises.
-/

namespace Collatz.CleanReturn

open Coordinated WordGrowth Spacing

/-- Add $r+1$ initial rises and finish with a fall and a rise around the chosen word. -/
def script (r : Nat) (w : List Bool) :=
  List.replicate (r+1) true ++ (w ++ [false,true])

theorem match_append {x : Nat} {u v : List Bool} :
    matchesWord x (u ++ v) ↔ matchesWord x u ∧ matchesWord (walk u.length x) v := by
  induction u generalizing x with
  | nil => simp [matchesWord,walk,orbit]
  | cons b u ih =>
    rw [List.cons_append,matchesWord,matchesWord,ih,and_assoc]
    rfl

theorem start_run {m x : Nat} (h : falls m x=0) :
    matchesWord x (List.replicate m true) := by
  induction m generalizing x with
  | zero => trivial
  | succ m ih =>
    rw [List.replicate_succ,matchesWord]
    rw [Nat.add_comm,falls_add] at h
    have p : falls 1 x=0 := by omega
    simp [falls,oddCount] at p
    have rem : falls m (walk 1 x)=0 := by omega
    exact ⟨by simp; omega,ih rem⟩

private theorem tail_gap {x r : Nat} (p : x%27=17 ∨ x%27=26)
    (h : matchesWord x (List.replicate r true ++ [false,true])) :
    gap x = r+2 ∧ InS (landing x) := by
  induction r generalizing x with
  | zero =>
    simp [matchesWord] at h
    have a : 2*T x=x := by unfold T; split <;> omega
    have b : 2*T (T x)=3*T x+1 := by rw [T]; split <;> omega
    have last : InS (T (T x)) := by unfold InS; omega
    have c := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
    have d := gap_stop (x:=T x) (by omega) (.inr last)
    exact ⟨by omega,by rwa [c.2,d.2]⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,matchesWord] at h
    have odd : x%2=1 := h.1
    have a : 2*T x=3*x+1 := by unfold T; split <;> omega
    have c := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
    obtain ⟨g,m⟩ := ih (x:=T x) (.inr (by omega)) h.2
    exact ⟨by omega,by rwa [c.2]⟩

theorem from_script {x r : Nat} (p : InS x) (h : matchesWord x (script r [])) :
    gap x=(script r []).length ∧ Single x := by
  have count := word_count ((word_iff _ _).mp h)
  have l : (script r []).length=r+3 := by simp [script,Nat.add_assoc]
  have up : rises (script r [])=r+2 := by
    have a := (SharedPrefix.leading (show 0<r+2 by omega)).2.1
    simp [SharedPrefix.lead,rises] at a
    simp [script,rises_append,rises,a]
  have mem : x%27=20 := p
  rw [script,List.replicate_succ,List.cons_append,matchesWord] at h
  have odd : x%2=1 := h.1
  have a : 2*T x=3*x+1 := by unfold T; split <;> omega
  have c := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
  obtain ⟨g,m⟩ := tail_gap (x:=T x) (r:=r) (.inl (by omega)) h.2
  have len : gap x=(script r []).length := by omega
  exact ⟨len,p,by rwa [c.2],by rw [len,falls,count]; omega⟩

/-- Exactly $n$ first returns in $t$ shortcut steps, with each departure the least
one-fall predecessor of its landing. -/
def Chain (x t n : Nat) : Prop :=
  InS x ∧ landingTime x n=t ∧ InS (orbit landing n x) ∧ Greedy x n

theorem first {x t : Nat} (a : Single x) (g : gap x=t) :
    Chain x t (falls t x) := by
  subst t
  rw [a.2.2]
  refine ⟨a.1,by simp [landingTime],a.2.1,?_⟩
  intro i lt
  rw [show i=0 by omega]
  exact ⟨a,single_least a⟩

theorem prepend {x t v : Nat} (a : Single x) (g : gap x=t)
    (h : Chain (landing x) v (falls v (landing x))) :
    Chain x (t+v) (falls (t+v) x) := by
  subst t
  rw [falls_add,a.2.2,Nat.add_comm 1]
  change Chain x (gap x+v) (falls v (landing x)+1)
  refine ⟨a.1,by rw [landingTime,h.2.1],h.2.2.1,?_⟩
  rintro (_|i) lt
  · exact ⟨a,single_least a⟩
  · exact h.2.2.2 i (by omega)

theorem chain {x r : Nat} {w : List Bool} (b : Blocks 2 w) (p : InS x)
    (h : matchesWord x (script r w)) :
    Chain x (script r w).length (falls (script r w).length x) := by
  induction b generalizing x r with
  | nil =>
    obtain ⟨g,a⟩ := from_script p h
    exact first a g
  | @up w _ ih =>
    have eq : script r (true::w)=script (r+1) w := by
      rw [script,script,← List.replicate_append_replicate (n:=r+1) (m:=1),List.append_assoc]
      rfl
    rw [eq] at h ⊢
    exact ih p h
  | @down w _ ih =>
    have eq : script r (false :: (List.replicate 2 true ++ w)) =
        script r [] ++ script 0 w := by
      simp only [script,List.append_assoc,List.nil_append]
      rfl
    rw [eq,match_append] at h
    rw [eq,List.length_append]
    obtain ⟨g,a⟩ := from_script p h.1
    have m : matchesWord (landing x) (script 0 w) := by
      rw [landing,g]
      exact h.2
    exact prepend a g (ih a.2.1 m)

/-!
## The landing index remembers these choices

Write $F(i)=\lfloor L(27i+20)/27\rfloor$. The quotient also
identifies 1 with 20. This causes no ambiguity here, because every
landing grows and its index is positive. So every chain gives a
strictly increasing path under $F$. Each index is the smallest
predecessor of the next index. The assertion is local to each
arrow. A rival using several other arrows can still win.
-/

theorem index_single {x : Nat} (a : Single x) :
    x/27 < indexStep (x/27) ∧
    ∀ u, indexStep u = indexStep (x/27) → x/27 ≤ u := by
  rw [index_quotient (.inr a.1)]
  have g := single_rises a
  have p := point_index a.1
  have b := point_index a.2.1
  unfold point at p b
  refine ⟨by omega,?_⟩
  intro u eq
  unfold indexStep at eq
  have same : landing (point u)=landing x := by
    have z := (gap_spec (x:=point u) (by unfold point; omega)).2.2.1
    unfold Stop InS at z
    omega
  have le := (single_least a).2.2.2 _ (point_mem u) same
  unfold point at le
  omega

theorem index_chain {x t n : Nat} (h : Chain x t n) :
    point (orbit indexStep n (x/27))=walk t x ∧
    ∀ i, i<n →
      let j := orbit indexStep i (x/27)
      j < indexStep j ∧ ∀ u, indexStep u = indexStep j → j≤u := by
  refine ⟨?_,?_⟩
  · rw [index_iterate (.inr h.1),point_index h.2.2.1,landing_sample,h.2.1]
  · intro i lt
    rw [index_iterate (.inr h.1)]
    exact index_single (h.2.2.2 i lt).1

theorem no_merger {x y t u n : Nat} (a : Chain x t n) (b : Chain y u n)
    (same : walk t x = walk u y) : x=y := by
  have eq : orbit landing n x = orbit landing n y := by
    rw [landing_sample,landing_sample,a.2.1,b.2.1,same]
  have back (i : Nat) (hi : i ≤ n) (e : orbit landing i x = orbit landing i y) :
      x=y := by
    induction i with
    | zero => exact e
    | succ i ih =>
      have h := (a.2.2.2 i hi).1
      have k := (b.2.2.2 i hi).1
      rw [orbit_succ,orbit_succ] at e
      exact ih (by omega) (Nat.le_antisymm
        ((single_least h).2.2.2 _ k.1 e.symm) ((single_least k).2.2.2 _ h.1 e))
  exact back _ (Nat.le_refl _) eq

/-- The modular counting theorem supplies the initial rises,
the shared prefix and a freely chosen suffix ending in 01. -/
theorem chain_of_suffix {x m P L e : Nat} {w : List Bool}
    (p : InS x) (first_pos : 0<m) (initial : falls m x=0) (long : 3≤P)
    (b : Blocks 2 w) (len : (w ++ [false,true]).length=L)
    (hit : matchesWord (walk m x) (SharedPrefix.lead P ++ (w ++ [false,true])))
    (num : falls (m+(L+P)) x=e) : Chain x (m+(L+P)) e := by
  have eq : script (m-1) (SharedPrefix.lead P ++ w)=
      List.replicate m true ++ (SharedPrefix.lead P ++ (w ++ [false,true])) := by
    rw [script,Nat.sub_add_cancel first_pos,List.append_assoc (SharedPrefix.lead P)]
  have h : matchesWord x (script (m-1) (SharedPrefix.lead P ++ w)) := by
    rw [eq,match_append,List.length_replicate]
    exact ⟨start_run initial,hit⟩
  have r := chain (add_lead b long) p h
  have length : (script (m-1) (SharedPrefix.lead P ++ w)).length=m+(L+P) := by
    rw [eq,List.length_append,List.length_replicate,List.length_append,len,
      (SharedPrefix.leading (by omega : 0<P)).1,Nat.add_comm P]
  rwa [length,num] at r

theorem Chain.increasing {x t n : Nat} (h : Chain x t n) {i j : Nat}
    (lt : i < j) (last : j≤n) : orbit landing i x < orbit landing j x := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := single_rises (h.2.2.2 j last).1
    rw [orbit_succ]
    by_cases eq : i=j
    · rw [eq]; omega
    · have := ih (by omega) (by omega)
      omega

theorem Chain.slice {x t n i j : Nat} (h : Chain x t n) (le : i+j≤n) :
    Chain (orbit landing i x) (landingTime (orbit landing i x) j) j := by
  have visit (a : Nat) (lt : a≤n) : InS (orbit landing a x) := by
    by_cases e : a=n
    · rw [e]; exact h.2.2.1
    exact (h.2.2.2 a (by omega)).1.1
  refine ⟨visit i (by omega),rfl,by rw [← orbit_add]; exact visit _ le,?_⟩
  intro u hu
  rw [← orbit_add,← orbit_add]
  exact h.2.2.2 (i+u) (by omega)

/-!
## Two checks in index coordinates

At index 37 the raw start is 1019. The words $1101$, $101$ and
$101$ give $37\to63\to71\to80$. Each has one fall. This means
that, for example, 63 is the least index that $F$ sends to 71.

A larger example puts a long climb in the middle. Starting at
274729 gives the successive indices 695409, 228386769 and
1300734024. The three jumps take 5, 17 and 7 shortcut steps.
The last index even exceeds three times the initial index to
the power $46/29$. These short examples illustrate the arrows.
Their bit lengths are far below the range used by the asymptotic
count in the companion project.
-/

theorem index_example :
    indexStep 37=63 ∧ indexStep 63=71 ∧ indexStep 71=80 ∧
    Chain (point 37) 10 3 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have b : Blocks 2 [false,true,true,false,true,true] := .down (.down .nil)
  have h := chain (r:=1) b (point_mem 37) ((word_iff _ _).mpr (by decide +kernel))
  exact h

theorem index_long :
    indexStep 274729=695409 ∧ indexStep 695409=228386769 ∧
    indexStep 228386769=1300734024 ∧
    gap (point 274729)=5 ∧ gap (point 695409)=17 ∧ gap (point 228386769)=7 ∧
    (orbit indexStep 3 274729)^29 > 3^29 * 274729^46 := by
  decide +kernel

end Collatz.CleanReturn
