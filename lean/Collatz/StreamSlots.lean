import Collatz.StreamTags

/-!
# Counting the possible codes

Fix the number $e=d-h$ of falls. The list `Survival.pool`
contains all prefixes of this kind that have survived so far.
Its size is `BandRecord.paths d e`, which we can compute with
the small recurrence of [Chapter 4](Chapter04.html).

If these prefixes still have to make a decision, different
values of $e$ require disjoint sets of codes. For each $e$,
assign to each prefix its code and tag. We just proved that
this assignment is injective. This gives a lower bound on the
number of codes for that $e$.
-/

namespace Collatz.Survival

open BandRecord WordGrowth

def pool (d e : Nat) :=
  (List.range' 0 (2^d)).filter (fun x => decide (Growing d x ∧ falls d x=e))

def names {α β : Type} (l : List α) (r : List β) := l.flatMap fun a => r.map (a,·)

def capacity (s d h : Nat) := lifts s d h * slots h

variable {k H d s e f h x y : Nat} {code : Nat → Nat}

theorem names_length {α β : Type} (l : List α) (r : List β) :
    (names l r).length=l.length*r.length := by
  induction l with
  | nil => simp [names]
  | cons a l ih =>
    unfold names at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem in_names {α β : Type} {a : α} {b : β} {l : List α} {r : List β}
    (p : a ∈ l) (q : b ∈ r) : (a,b) ∈ names l r :=
  List.mem_flatMap.mpr ⟨a,p,List.mem_map.mpr ⟨b,q,rfl⟩⟩

theorem in_pool : x ∈ pool d e ↔ x<2^d ∧ Growing d x ∧ falls d x=e := by
  simp [pool,List.mem_range']

theorem pool_size (d e : Nat) : (pool d e).length=paths d e := by
  unfold pool paths total
  generalize List.range' 0 (2^d) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons,← ih]
    by_cases g : Growing d x <;> by_cases a : falls d x=e <;>
      simp [contribution,g,a,Nat.add_comm]

theorem recorded (date : Date k H s) (l : d≤k) (safe : Faithful k d code)
    (a : x ∈ pool d e) (b : y ∈ pool d f) (waiting : 3^(d-e)<2^k)
    (same : code x=code y) : e=f ∧ walk d x%2^(s-d)=walk d y%2^(s-d) := by
  obtain ⟨u,g,v⟩ := in_pool.mp a
  obtain ⟨u',g',v'⟩ := in_pool.mp b
  have q := (fixed date l).mp (safe _ u _ u' same)
  have j := split_count d x
  have j' := split_count d y
  have h : ¬2^k≤3^oddCount d x := by rw [show oddCount d x=d-e by omega];omega
  rw [live_state k s (Coverage.growing.mp g),live_state k s (Coverage.growing.mp g'),
    label,label,ite_eq_right h] at q
  split at q
  · contradiction
  obtain ⟨r,t⟩ := Bands.Key.wait.inj q
  exact ⟨by omega,t⟩

theorem pack (date : Date k H s) (l : d≤k) (two : 2≤d) (safe : Faithful k d code)
    (waiting : 3^(d-e)<2^k) (L : List Nat) (has : ∀ x, x ∈ pool d e → code x ∈ L) :
    paths d e≤L.length*capacity s d (d-e) := by
  let h := d-e
  let enc := fun x => (code x,tag s d h x)
  let table := names L (names (List.range (lifts s d h)) (List.range (slots h)))
  have count {x} (a : x ∈ pool d e) : oddCount d x=h := by
    have := (in_pool.mp a).2.2
    have := split_count d x
    unfold h; omega
  have unique : ((pool d e).map enc).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (show (pool d e).Nodup from
      List.filter_sublist.nodup (List.nodup_range' 1))
    intro x y a b neq same
    obtain ⟨u,t⟩ := Prod.mk.inj same
    have low := (recorded date l safe a b waiting u).2
    exact neq (recover two (in_pool.mp a).2.1 (in_pool.mp b).2.1 (count a) (count b) low t)
  have sub : (pool d e).map enc ⊆ table := by
    intro v a
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp a
    have t := tag_range (in_pool.mp g).1 (count g) s
    exact in_names (has x g) (in_names (List.mem_range.mpr t.1) (List.mem_range.mpr t.2))
  simpa only [List.length_map,pool_size,table,names_length,List.length_range,h,capacity]
    using unique.length_le_of_subset sub

end Collatz.Survival
