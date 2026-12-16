import Collatz.StreamCarry

/-!
# Counting states without counting paths twice

To compute the smaller part of the answer, we list the triples
before the clock ends, then discard repeats (`Stream.initialStates`).
For fixed $k$ the triple recovers the number of bits already
read, since $k-r$ is the clock cost and $h$ is known. Thus only
states at the same depth and the same rise count can coincide.

For the larger part there is no need to try any words. Write
$m=k$ for the shortcut and $m=\lceil k/2\rceil$ for the ordinary
clock. List $3^h$ carries for each $h=0,\ldots,m$ (`Stream.banks`).
Their number is $(3^{m+1}-1)/2$ (`Stream.banks_size`).
-/

namespace Collatz.Stream

def uniqueRows : List State → List State
  | [] => []
  | x::xs =>
    let l := uniqueRows xs
    if x ∈ l then l else x::l

theorem unique_mem (l : List State) (s : State) : s ∈ uniqueRows l ↔ s ∈ l := by
  induction l with
  | nil => simp [uniqueRows]
  | cons x xs ih =>
    rw [uniqueRows]; dsimp only
    split
    · rename_i h
      rw [List.mem_cons]
      constructor
      · exact fun a => .inr (ih.mp a)
      · rintro (rfl|p)
        · exact h
        · exact ih.mpr p
    · simp [ih]

theorem unique_nodup (l : List State) : (uniqueRows l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [uniqueRows]; dsimp only
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def initialStates (slow : Bool) (k : Nat) : List State :=
  uniqueRows (((List.range k).flatMap fun d =>
    (List.range (2^d)).map fun x =>
      (⟨k-spent slow d (oddCount d x),oddCount d x,walk d x⟩ : State)).filter
        fun s => decide (0<s.r))

theorem initial_mem (slow : Bool) (k : Nat) (s : State) :
    s ∈ initialStates slow k ↔ Initial slow k s := by
  simp only [initialStates,unique_mem,List.mem_filter,List.mem_flatMap,
    List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d,_,x,p,rfl⟩,r⟩
    exact ⟨r,d,x,p,rfl,rfl,by dsimp at *; omega⟩
  · rintro ⟨r,d,x,p,h,c,l⟩
    have lt : d<k := by unfold spent at l; omega
    refine ⟨⟨d,lt,x,p,?_⟩,r⟩
    rw [← h,← c,show k-spent slow d s.h=s.r by omega]

def banks : Nat → List State
  | 0 => []
  | m+1 => banks m ++ (List.range (3^m)).map (fun c => ⟨0,m,c⟩)

theorem banks_mem (m : Nat) (s : State) :
    s ∈ banks m ↔ s.r=0 ∧ s.h<m ∧ s.valid := by
  induction m with
  | zero => simp [banks]
  | succ m ih =>
    simp only [banks,List.mem_append,ih,List.mem_map,List.mem_range]
    constructor
    · rintro (⟨a,b,c⟩|⟨w,b,rfl⟩)
      · exact ⟨a,by omega,c⟩
      · exact ⟨rfl,Nat.lt_succ_self _,b⟩
    · rintro ⟨z,b,v⟩
      by_cases l : s.h<m
      · exact .inl ⟨z,l,v⟩
      · right
        refine ⟨s.c,?_,?_⟩
        · rw [← show s.h=m by omega]; exact v
        · rw [← show s.h=m by omega,← z]

theorem banks_nodup (m : Nat) : (banks m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [banks,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun a e => a (congrArg State.c e)) List.nodup_range
    · intro a ha b hb
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
      intro e; subst a
      exact Nat.lt_irrefl m ((banks_mem _ _).mp ha).2.1

theorem banks_size (n : Nat) : 2*(banks n).length+1=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [banks,List.length_append,List.length_map,List.length_range,Nat.pow_succ]
    omega

def lastRise (slow : Bool) (k : Nat) := if slow then (k+1)/2 else k

def states (slow : Bool) (k : Nat) :=
  initialStates slow k ++ banks (lastRise slow k+1)

theorem states_mem (slow : Bool) (k : Nat) (s : State) :
    s ∈ states slow k ↔ Available slow k s := by
  rw [states,List.mem_append,initial_mem,banks_mem,exact_list,Listed]
  have b : s.h<lastRise slow k+1 ↔ budget slow k s.h := by
    cases slow <;> simp [lastRise,budget] <;> omega
  rw [b]

theorem states_nodup (slow : Bool) (k : Nat) : (states slow k).Nodup := by
  refine List.nodup_append.mpr ⟨unique_nodup _,banks_nodup _,?_⟩
  intro a ha b hb e
  subst b
  have := ((initial_mem _ _ _).mp ha).1
  have := ((banks_mem _ _).mp hb).1
  omega

/-- Evaluate the second term without generating any carry states. -/
def size (slow : Bool) (k : Nat) :=
  (initialStates slow k).length + (3^(lastRise slow k+1)-1)/2

theorem states_size (slow : Bool) (k : Nat) : (states slow k).length = size slow k := by
  rw [states,List.length_append,size,← banks_size]
  omega

example : size false 5=390 ∧ size true 5=51 := by decide +kernel

end Collatz.Stream
