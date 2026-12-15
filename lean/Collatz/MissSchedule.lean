import Collatz.DatedPrediction

/-!
# Keep two dates on the page

Let $n$ denote a discovery date, $t$ the prediction
deadline. There are three useful lists.

* `Multiplier.waitingRows` lists the sources of
  discoveries made at $n$ and still missing at $t$.
* `Multiplier.waitingHeights` lists those heights.
* `Multiplier.unseenByTest` collects the missing heights
  from **all** discoveries up to $n$.

The last name refers only to the inverse test.
The heights really have been seen. Each occurs once
by `FirstRows.unique_seen`. In these lists we even
allow $t<n$ to simplify the equations. Our final
count takes $t=n$.

Eventually every first source is permanent. We
then have one per escaping component, and the fixed
delay result applies to all of them simultaneously.
Increasing both $n$ and $t$ by one preserves the
list of waiting **rows**. The heights change.
-/

namespace Collatz.Multiplier

open FirstRows

variable {n N t x y s : Nat}

def waitingRows (N n t : Nat) :=
  (rows T N n).filter (fun x => decide (¬Predicted N t (walk n x)))

def waitingHeights (N n t : Nat) :=
  (layer T N n).filter (fun y => decide (¬Predicted N t y))

def unseenByTest (N n t : Nat) :=
  (seen T N n).filter (fun y => decide (¬Predicted N t y))

def missingUpTo (N n t : Nat) := (unseenByTest N n t).length

def missedCount (N n : Nat) := missingUpTo N n n

theorem mem_waiting :
    x ∈ waitingRows N n t ↔ First T N n x ∧ ¬Predicted N t (walk n x) := by
  simp [waitingRows,mem_rows]

theorem mem_unseen :
    y ∈ unseenByTest N n n ↔ Miss n y N := by
  simp [unseenByTest,Miss]

theorem unseen_nodup (N n t : Nat) : (unseenByTest N n t).Nodup :=
  List.Pairwise.filter _ (unique_seen ..)

theorem waiting_map (N n t : Nat) :
    waitingHeights N n t=(waitingRows N n t).map (walk n) := by
  rw [waitingHeights,layer,List.filter_map]
  rfl

theorem waiting_range (N n t : Nat) :
    waitingRows N n t=(List.range N).filter
      (fun x => decide (First T N n x ∧ ¬Predicted N t (walk n x))) := by
  rw [waitingRows,rows,List.filter_filter]
  refine List.filter_congr (fun x _ => ?_)
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

theorem add_column (N n t : Nat) :
    missingUpTo N (n+1) t=missingUpTo N n t+(waitingRows N (n+1) t).length := by
  unfold missingUpTo
  rw [unseenByTest,seen,List.filter_append,List.length_append]
  change _+(waitingHeights N (n+1) t).length=_
  rw [waiting_map,List.length_map]
  rfl

structure InStep (N s : Nat) : Prop where
  first : ∀ n, s≤n → ∀ x, First T N n x ↔ Permanent T N x
  possible : ∀ n, s≤n → ∀ x, Permanent T N x →
    ((∃ t, Predicted N t (walk n x)) ↔ Visible N x)
  move : ∀ n, s≤n → ∀ x, Permanent T N x → ∀ t,
    Predicted N (t+1) (walk (n+1) x) ↔ Predicted N t (walk n x)

theorem in_step (N : Nat) : ∃ s, InStep N s := by
  obtain ⟨i,f⟩ := stable T N
  let P := fun (v : Fin N) n => Permanent T N v.val →
    ((∃ t, Predicted N t (walk n v.val)) ↔ Visible N v.val) ∧
    ∀ t, Predicted N (t+1) (walk (n+1) v.val) ↔ Predicted N t (walk n v.val)
  have h (v : Fin N) : ∃ s, ∀ n, s≤n → P v n := by
    by_cases u : Permanent T N v.val
    · obtain ⟨s,g⟩ := late_prediction u
      exact ⟨s,fun n l _ => g n l⟩
    exact ⟨0,fun _ _ q => (u q).elim⟩
  obtain ⟨j,g⟩ := common_date P h
  exact ⟨i+j,fun n l => f n (by omega),
    fun n l x q => (g n (by omega) ⟨x,(q 0).1⟩ q).1,
    fun n l x q => (g n (by omega) ⟨x,(q 0).1⟩ q).2⟩

theorem InStep.shift (g : InStep N s) (l : s≤n) (t : Nat) :
    waitingRows N (n+1) (t+1)=waitingRows N n t := by
  rw [waiting_range,waiting_range]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,g.first _ (by omega : s≤n+1),g.first _ l]
  constructor
  · exact fun h => ⟨h.1,fun w => h.2 ((g.move n l x h.1 t).mpr w)⟩
  exact fun h => ⟨h.1,fun w => h.2 ((g.move n l x h.1 t).mp w)⟩

theorem InStep.translated (g : InStep N s) (l : s≤n) (t k : Nat) :
    waitingRows N (n+k) (t+k)=waitingRows N n t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,g.shift (by omega : s≤n+k),ih]

/-!
# Finite lists of old heights

For any fixed finite list of heights there is a deadline
after which prediction on that list has its final truth
value. This is weaker than knowing the deadline. Each
positive answer persists (`Multiplier.predicted_later`).
For a height which will be predicted, choose the first
such date, and then bound these finitely many dates.
-/

def FinalOn (N t : Nat) (ys : List Nat) :=
  ∀ y, y ∈ ys → (∃ i, Predicted N i y) → Predicted N t y

theorem final_on (N : Nat) (ys : List Nat) : ∃ t, FinalOn N t ys := by
  induction ys with
  | nil => exact ⟨0,by simp [FinalOn]⟩
  | cons y ys ih =>
    obtain ⟨t,h⟩ := ih
    have w : ∃ n, (∃ i, Predicted N i y) → Predicted N n y := by
      by_cases g : ∃ i, Predicted N i y
      · obtain ⟨i,u⟩ := g
        exact ⟨i,fun _ => u⟩
      exact ⟨0,fun e => (g e).elim⟩
    obtain ⟨n,u⟩ := w
    refine ⟨n+t,fun z b v => ?_⟩
    rcases List.mem_cons.mp b with rfl|l
    · exact predicted_later (u v) (by omega)
    exact predicted_later (h _ l v) (by omega)

theorem FinalOn.later {ys : List Nat} (h : FinalOn N s ys) (l : s≤t) :
    FinalOn N t ys :=
  fun y b v => predicted_later (h y b v) l

theorem FinalOn.same {ys : List Nat} (h : FinalOn N s ys) (l : s≤t) :
    ys.filter (fun y => decide (¬Predicted N t y))=
      ys.filter (fun y => decide (¬Predicted N s y)) := by
  refine List.filter_congr fun y b => ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact not_congr ⟨fun g => h y b ⟨t,g⟩,fun g => predicted_later g l⟩

theorem InStep.waiting (g : InStep N s) (l : s≤n)
    (h : FinalOn N t (layer T N n)) :
    x ∈ waitingRows N n t ↔ Permanent T N x ∧ ¬Visible N x := by
  rw [mem_waiting,g.first n l x]
  constructor
  · intro w
    have b : walk n x ∈ layer T N n := mem_layer.mpr ⟨x,w.1 n,rfl⟩
    exact ⟨w.1,fun v => w.2 (h _ b ((g.possible n l x w.1).mpr v))⟩
  exact fun w => ⟨w.1,fun v => w.2 ((g.possible n l x w.1).mp ⟨t,v⟩)⟩

end Collatz.Multiplier
