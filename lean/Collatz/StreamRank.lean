import Collatz.StreamOrder

/-!
# Computing the rank by two counts

Rank (`OrderWalk.rank`) simply counts how many of the $k+1$
actual heights exceed the marked height. We can list the
earlier times from the beginning, then the later times from
the end. This matches the order of the letters in $L$ and $R$.

The two counts now have an interpretation as lengths of lists.
They count the letters taken from $L$ for its negative part
and from $R$ for its positive part. Their sum is precisely
`OrderWalk.place`, the new time in our transformation.
-/

namespace Collatz.OrderWalk

open ResidueProduct

def rank (k x i : Nat) :=
  (List.range' 0 (k+1)).countP (fun j => decide (walk i x<walk j x))

variable {x i k : Nat} {L R : Word}

theorem count_sides (w : Word) :
    (sides w).1.length=(List.range w.length).countP (fun j => up (w.drop j)) ∧
    (sides w).2.length=(List.range w.length).countP (fun j => !(up (w.drop j))) := by
  induction w with
  | nil => simp [sides]
  | cons b w ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_cons,
      List.countP_map,List.countP_map]
    cases h : up (b::w) <;> simp [sides,h,ih,Function.comp_def]

theorem count_both (i n : Nat) (f : Nat → Bool) :
    (List.range' 0 (i+n+1)).countP f =
    (List.range i).countP f + (if f i then 1 else 0) +
    (List.range n).countP (fun j => f (i+n-j)) := by
  rw [show i+n+1=i+1+n by omega,← List.range'_append_1,List.countP_append,
    ← List.countP_reverse (l:=List.range' (0+(i+1)) n),List.reverse_range',List.countP_map,
    List.range'_eq_map_range,List.range_succ]
  simp [List.countP_append,Function.comp_def,show i+1+n-1=i+n by omega]

theorem left (sep : PowerGap.Separation) (big : 2^(path L R).length≤x)
    (all : Follows x (path L R)) (bit : i<L.length) :
    walk L.length x<walk i x ↔ up (L.drop i)=false := by
  have e : path L R=L.take i++L.drop i++R.reverse := by rw [List.take_append_drop];rfl
  rw [e] at big all
  have pos : 0<(L.drop i).length := by simp; omega
  have q := (sign sep big all pos).2
  rwa [List.length_take_of_le (Nat.le_of_lt bit),List.length_drop,
    Nat.add_sub_of_le (Nat.le_of_lt bit)] at q

theorem right (sep : PowerGap.Separation) (big : 2^(path L R).length≤x)
    (all : Follows x (path L R)) (bit : i<R.length) :
    walk L.length x<walk (L.length+R.length-i) x ↔ up (R.drop i)=true := by
  have e : path L R=L++(R.drop i).reverse++(R.take i).reverse := by
    rw [List.append_assoc,← List.reverse_append,List.take_append_drop];rfl
  rw [e] at big all
  have pos : 0<(R.drop i).reverse.length := by simp; omega
  have q := (sign sep big all pos).1
  rwa [sign_perm (List.reverse_perm _),List.length_reverse,List.length_drop,
    show L.length+(R.length-i)=L.length+R.length-i by omega] at q

theorem actual (sep : PowerGap.Separation) (big : 2^(path L R).length≤x)
    (all : Follows x (path L R)) : rank (path L R).length x L.length=place L R := by
  rw [rank,size,count_both,place,(count_sides L).2,(count_sides R).1]
  simp only [Nat.lt_irrefl,decide_false,Bool.false_eq_true,ite_false,Nat.add_zero]
  congr 1
  · apply List.countP_congr
    intro i a
    simp only [decide_eq_true_eq,Bool.not_eq_true']
    exact left sep big all (List.mem_range.mp a)
  · apply List.countP_congr
    intro i a
    simp only [decide_eq_true_eq]
    exact right sep big all (List.mem_range.mp a)

end Collatz.OrderWalk
