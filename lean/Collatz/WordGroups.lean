import Collatz.WordBarrier

/-!
# How to choose the boundary counts

First split at $a$ steps, with $b$ steps left. Group
the acceptable prefixes by their number $h$ of odd
inputs (`DropScan.heads`). Within such a group we may
take **every** acceptable suffix starting at $(a,h)$
(`DropScan.tails`). The identity of the incoming word
no longer matters to the intermediate tests.

Taking all $h$ now gives precisely the acceptable words,
once each (`DropScan.together_iff`, `DropScan.together_nodup`).
The lists of all binary words in the formal definitions
describe finite sets. Materializing those lists would
lose the main computational benefit.
-/

namespace Collatz.DropScan

open WordGrowth ResidueProduct

variable {a b t h x : Nat} {u v w : Word}

def fullWords : Nat → List Word
 | 0 => [[]]
 | n+1 =>
   let z := fullWords n
   z.map (false::·) ++ z.map (true::·)

theorem full_iff (t : Nat) (w : Word) : w∈fullWords t ↔ w.length=t := by
  induction t generalizing w with
  | zero => simp [fullWords]
  | succ t ih =>
    cases w with
    | nil => simp [fullWords]
    | cons b w => cases b <;> simp [fullWords,ih]

theorem all_nodup (t : Nat) : (fullWords t).Nodup := by
  induction t with
  | zero => simp [fullWords]
  | succ t ih =>
    rw [fullWords,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp ?_ ih),
      List.pairwise_map.mpr (List.Pairwise.imp ?_ ih),?_⟩
    · exact fun {_ _} h e => h (List.cons.inj e).2
    · exact fun {_ _} h e => h (List.cons.inj e).2
    intro y e z f
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp f
    simp

theorem nodup_bind {α β : Type} {xs : List α} {f : α→List β} (n : xs.Nodup)
    (d : ∀ i∈xs, (f i).Nodup)
    (one : ∀ i∈xs, ∀ j∈xs, ∀ y∈f i, y∈f j → i=j) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.nodup_cons] at n
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨d i (by simp),ih n.2 (fun j h => d _ (by simp [h]))
      (fun j h k l => one _ (by simp [h]) _ (by simp [l])),?_⟩
    rintro y u z r rfl
    obtain ⟨j,h,v⟩ := List.mem_flatMap.mp r
    exact n.1 ((one i (by simp) j (by simp [h]) y u v).symm ▸ h)

variable (P : Nat → Nat → Prop) [DecidableRel P]

instance (a h : Nat) (w : Word) : Decidable (passes P a h w) := by
  unfold passes
  infer_instance

def heads (a h : Nat) := (fullWords a).filter fun w => decide (ones w=h ∧ passes P 0 0 w)

def tails (a h b : Nat) := (fullWords b).filter fun w => decide (passes P a h w)

def groupWords (a b h : Nat) :=
  (heads P a h).flatMap fun u => (tails P a h b).map (fun v => u++v)

def together (a b : Nat) := (List.range (a+1)).flatMap (groupWords P a b)

theorem head_iff : u∈heads P a h ↔ u.length=a ∧ ones u=h ∧ passes P 0 0 u := by
  simp [heads,full_iff]

theorem tail_iff : v∈tails P a h b ↔ v.length=b ∧ passes P a h v := by
  simp [tails,full_iff]

theorem group_iff : w∈groupWords P a b h ↔
    w.length=a+b ∧ passes P 0 0 w ∧ ones (w.take a)=h := by
  constructor
  · intro e
    obtain ⟨s,r,z⟩ := List.mem_flatMap.mp e
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp z
    obtain ⟨eq,o,p⟩ := (head_iff P).mp r
    obtain ⟨l,m⟩ := (tail_iff P).mp k
    rw [List.length_append,List.take_left' eq,pass_pair,eq,l,o]
    simp [p,m]
  rintro ⟨l,p,o⟩
  have z : (w.take a).length=a := by simp [l]
  have j : (w.drop a).length=b := by simp [l]
  have q := (pass_pair P 0 0 (w.take a) (w.drop a)).mp (by rwa [List.take_append_drop])
  simp only [o,z,Nat.zero_add] at q
  exact List.mem_flatMap.mpr ⟨_,(head_iff P).mpr ⟨z,o,q.1⟩,
    List.mem_map.mpr ⟨_,(tail_iff P).mpr ⟨j,q.2⟩,List.take_append_drop ..⟩⟩

theorem together_iff : w∈together P a b ↔ w.length=a+b ∧ passes P 0 0 w := by
  rw [together,List.mem_flatMap]
  constructor
  · rintro ⟨_,_,r⟩
    exact ⟨((group_iff P).mp r).1,((group_iff P).mp r).2.1⟩
  rintro ⟨e,r⟩
  refine ⟨_,List.mem_range.mpr ?_,(group_iff P).mpr ⟨e,r,rfl⟩⟩
  have k := List.count_le_length (a:=true) (l:=w.take a)
  rw [List.length_take] at k
  unfold ones
  omega

theorem group_nodup (a b h : Nat) : (groupWords P a b h).Nodup := by
  apply nodup_bind (List.Pairwise.filter _ (all_nodup a))
  · intro s _
    refine List.pairwise_map.mpr (List.Pairwise.imp ?_ (List.Pairwise.filter _ (all_nodup b)))
    exact fun {_ _} r e => r (List.append_cancel_left e)
  intro i p j q y r s
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp r
  obtain ⟨v,_,e⟩ := List.mem_map.mp s
  exact List.append_inj_left e.symm (((head_iff P).mp p).1.trans ((head_iff P).mp q).1.symm)

theorem together_nodup (a b : Nat) : (together P a b).Nodup := by
  refine nodup_bind List.nodup_range (fun h _ => group_nodup P a b h) ?_
  intro i _ j _ y r s
  exact ((group_iff P).mp r).2.2.symm.trans ((group_iff P).mp s).2.2

end Collatz.DropScan
