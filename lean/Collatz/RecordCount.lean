import Collatz.RecordTree

/-!
# How big will the search be?

Before generating a single start we can count the surviving
words. Make one row of a table for each length $d$. The entry
in column $e$ counts words which have $e$ falls and positive
growth on every nonempty prefix (`BandRecord.Growing`).
There is one empty word with zero falls. Each further row is
Pascal's rule, setting the entries with $3^e2^d\ge3^d$ to zero.
At the end we can restrict to $3^e2^r<3^r$ for a deadline of
$k+r$.

This is the classical positive-prefix counting method. Our use
of it is to size an exact search for the running band maximum.
A count of surviving words does not tell us their endpoints.
-/

namespace Collatz.BandRecord

open WordGrowth Modification

/-- Assign each growing word a weight based on its total number of falls. -/
def contribution (d : Nat) (f : Nat → Nat) (x : Nat) :=
  if Growing d x then f (falls d x) else 0

/-- Sum over one complete parity period. -/
def total (d : Nat) (f : Nat → Nat) :=
  ((List.range' 0 (2^d)).map (contribution d f)).sum

/-- Count with a specified number of falls. -/
def paths (d e : Nat) := total d (fun b => if b=e then 1 else 0)

/-- Compute a weight at length $d$ by looking one step ahead. -/
def advance (d : Nat) (f : Nat → Nat) (e : Nat) :=
  (if Room (d+1) e then f e else 0) + (if Room (d+1) (e+1) then f (e+1) else 0)

theorem grow_step (d x : Nat) :
    Growing (d+1) x ↔ Growing d x ∧ Room (d+1) (falls (d+1) x) := by
  rw [room_iff]
  constructor
  · exact fun g => ⟨fun i l h => g _ (by omega) h,g _ (Nat.le_refl _) (by omega)⟩
  rintro ⟨g,s⟩ i l p
  by_cases e : i = d+1
  · rwa [e]
  exact g _ (by omega) p

theorem grow_lift (d x : Nat) : Growing d (x+2^d) ↔ Growing d x := by
  rw [Nat.add_comm]
  exact forall_congr' (fun i => forall_congr' (fun le => by rw [lift_counts _ le]))

theorem two_lifts (d x : Nat) (f : Nat → Nat) :
    contribution (d+1) f x + contribution (d+1) f (x+2^d) =
    contribution d (advance d f) x := by
  obtain ⟨a,b⟩ := binary_lifts d x
  have h := split_count d x
  have y : falls (d+1) x = falls d x + (1-walk d x%2) := by unfold falls; omega
  have z : falls (d+1) (x+2^d) = falls d x + walk d x%2 := by unfold falls; omega
  unfold contribution
  simp only [grow_step d,grow_lift,y,z]
  by_cases g : Growing d x
  · rcases (show walk d x%2=0 ∨ walk d x%2=1 by omega) with e|e <;>
      simp [e,g,advance,Nat.add_comm]
  simp [g]

private theorem sum_lifts (d n : Nat) (f : Nat → Nat) :
    ((List.range' 0 n).map (contribution (d+1) f)).sum +
      ((List.range' (0+2^d) n).map (contribution (d+1) f)).sum =
      ((List.range' 0 n).map (contribution d (advance d f))).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_1_concat,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add]
    rw [Nat.add_comm (2^d) n,← two_lifts]
    simp only [Nat.zero_add] at ih
    omega

theorem total_step (d : Nat) (f : Nat → Nat) : total (d+1) f = total d (advance d f) := by
  unfold total
  rw [Nat.pow_succ 2,Nat.mul_two,← List.range'_append_1,List.map_append,
      List.sum_append,sum_lifts]

private theorem total_add (d : Nat) (f g : Nat → Nat) :
    total d (fun b => f b + g b) = total d f + total d g := by
  unfold total
  generalize List.range' 0 (2^d) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold contribution
    by_cases h : Growing d x <;> simp [h] <;> omega

private theorem total_zero (d : Nat) : total d (fun _ => 0) = 0 := by
  have e := total_add d (fun _ => 0) (fun _ => 0)
  change total d (fun _ => 0) = _ at e
  omega

theorem paths_first (e : Nat) : paths 0 e = if 0=e then 1 else 0 := by
  simp [paths,total,List.range'_succ,contribution,Growing,falls,oddCount]

theorem paths_zero (d : Nat) : paths d 0 = 1 := by
  induction d with
  | zero => rw [paths_first]; decide
  | succ d ih =>
    have q : Room (d+1) 0 := by
      unfold Room
      rw [Nat.pow_zero,Nat.one_mul]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    unfold paths at ih ⊢
    rw [total_step]
    refine Eq.trans (congrArg (total d) (funext ?_)) ih
    intro b
    by_cases h : b=0 <;> simp [advance,h,q]

theorem paths_step (d e : Nat) : paths (d+1) (e+1) =
    if Room (d+1) (e+1) then paths d (e+1)+paths d e else 0 := by
  unfold paths
  rw [total_step]
  split
  · rename_i h
    rw [← total_add]
    apply congrArg (total d)
    funext b
    by_cases y : b = e+1
    · subst b; simp [advance,h]
    by_cases z : b = e
    · subst b; simp [advance,h]
    simp [advance,y,z]
  · rename_i h
    refine Eq.trans (congrArg (total d) (funext ?_)) (total_zero d)
    intro b
    by_cases y : b = e+1
    · subst b; simp [advance,h]
    by_cases z : b = e
    · subst b; simp [advance,h]
    simp [advance,y,z]

/-!
## Reading off the size

Sum the first $d+1$ entries, omitting counts that cost too
much for the deadline. Even for a large band this needs only
a triangle of integers. In an implementation fill it row by
row. Use the recurrence `BandRecord.paths_step` for fast
evaluation. The definition `BandRecord.paths` specifies the count.
-/

def allowedCount (d r : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => allowedCount d r b + if Room r b then paths d b else 0

private theorem sum_count (d r b : Nat) :
    allowedCount d r b = total d (fun e => if e < b ∧ Room r e then 1 else 0) := by
  induction b with
  | zero => simp [allowedCount,total_zero]
  | succ b ih =>
    rw [allowedCount,ih]
    have eq : (if Room r b then paths d b else 0) =
        total d (fun e => if e=b ∧ Room r e then 1 else 0) := by
      by_cases h : Room r b
      · rw [ite_eq_left h,paths]
        apply congrArg (total d)
        funext e
        by_cases t : e=b <;> simp [t,h]
      rw [ite_eq_right h]
      refine Eq.trans (total_zero d).symm (congrArg (total d) (funext ?_))
      intro e
      by_cases t : e=b <;> simp [t,h]
    rw [eq,← total_add]
    apply congrArg (total d)
    funext e
    by_cases h : Room r e <;> simp [h] <;> split <;> split <;> split <;> omega

theorem starts_count (d r : Nat) :
    (starts d r).length = allowedCount d r (d+1) := by
  rw [starts,List.length_map,tree_eq,sum_count,total]
  generalize List.range' 0 (2^d) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : falls d x < d+1 := by unfold falls; omega
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    simp [Possible] at ih
    by_cases h : Growing d x <;> by_cases g : Room r (falls d x) <;>
      simp [Possible,h,g,e,contribution,ih,Nat.add_comm]

/-!
## When does the prefix test stop adding information?

If $r$ is small, the bound on the total falls automatically
takes care of every prefix of length at least $r$. Thus we can
count permissible beginnings of length $r$ once and choose the
remaining fall positions freely, up to the total budget.
-/

theorem truncate {r d x : Nat} (le : r ≤ d) :
    Possible d r x ↔ Growing r x ∧ Room r (falls d x) := by
  constructor
  · exact fun ⟨g,c⟩ => ⟨fun i t p => g i (Nat.le_trans t le) p,c⟩
  rintro ⟨g,c⟩
  refine ⟨?_,c⟩
  intro i t p
  rcases Nat.le_total i r with u|u
  · exact g _ u p
  apply (room_iff _ _).mp
  have e := falls_add i (d-i) x
  rw [Nat.add_sub_of_le t] at e
  exact c.more u (by omega)

/-!
## A small executable table

`BandRecord.row` keeps just the current row. The boundary
condition at the right is zero. We use a list for clarity.
For a cost of quadratic many integer operations when computing
all rows, use an array with constant-time access or walk along
two shifted copies of the previous list.
-/

theorem paths_above {d e : Nat} (h : d < e) : paths d e = 0 := by
  induction d generalizing e with
  | zero => rw [paths_first,ite_eq_right (by omega)]
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      rw [paths_step,ih (by omega),ih (by omega)]
      simp

def cell (d : Nat) (xs : List Nat) : Nat → Nat
  | 0 => 1
  | e+1 => if Room (d+1) (e+1) then xs[e+1]?.getD 0+xs[e]?.getD 0 else 0

def row : Nat → List Nat
  | 0 => [1]
  | d+1 =>
    let xs := row d
    (List.range (d+2)).map (cell d xs)

theorem row_spec (d e : Nat) : (row d)[e]?.getD 0 = paths d e := by
  induction d generalizing e with
  | zero =>
    rw [paths_first,row]
    cases e <;> simp
  | succ d ih =>
    rw [row,List.getElem?_map]
    by_cases h : e < d+2
    · have q : (List.range (d+2))[e]? = some e := by
        rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_range]
      rw [q]
      change cell d (row d) e = _
      cases e with
      | zero => rw [cell,paths_zero]
      | succ e => rw [cell,ih,ih,paths_step]
    rw [List.getElem?_eq_none (by simp; omega),paths_above (by omega)]
    rfl

def addRow (xs : List Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => addRow xs r b + if Room r b then xs[b]?.getD 0 else 0

def sizeAt (d r : Nat) := addRow (row d) r (d+1)

theorem sizeAt_eq (d r : Nat) : sizeAt d r = (starts d r).length := by
  rw [sizeAt,starts_count]
  generalize d+1 = b
  induction b with
  | zero => rfl
  | succ b ih => rw [addRow,ih,row_spec,allowedCount]

/-!
For $k=64$ and $r=9$, run `#eval Collatz.BandRecord.sizeAt 63 9`.
It returns **37,694**. There are $2^{63}$ starts in the band.
With $r=63$ the time restriction has disappeared. The result
grows to **14,785,827,582,983,338**. This second list would work
at *every* later deadline but is still far too large to enumerate.
-/

end Collatz.BandRecord
