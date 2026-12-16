import Collatz.StreamMerge

/-!
# Exchanging a time with a rank

Mark one height on the path. Write $L$ for the steps before
the mark, in chronological order, and $R$ for the steps after
the mark, **in reverse order**. Both lists end next to the mark.
Partition each by suffix signs. Call the four resulting words
$L_+,L_-,R_+,R_-$.

* The time of the mark is $|L_-|+|L_+|$.
* The number of heights above the mark is $|L_-|+|R_+|$.

Each earlier height above the mark corresponds to a negative
suffix of $L$. Each later one corresponds to a positive suffix of
$R$, since reversing a segment does not affect its multiplier.
This explains the definition of rank (`OrderWalk.place`).
We prove the connection with actual heights below.

Exchange **only** $L_+$ and $R_+$ and reconstruct the two
words. The new time is the old rank. The new rank is the old
time. This is an involution, meaning that doing it twice
restores the original path and mark. It keeps the total number
of rises. It even keeps the negative lists separately.
-/

namespace Collatz.OrderWalk

open ResidueProduct

def place (L R : Word) := (sides L).2.length+(sides R).1.length

def exchange (L R : Word) := merge (sides R).1 (sides L).2

def path (L R : Word) := L++R.reverse

theorem exchange_spec (L R : Word) :
    sides (exchange L R)=((sides R).1,(sides L).2) :=
  sides_merge (pure_sides R).1 (pure_sides L).2

theorem exchange_perm (L R : Word) :
    (exchange L R).Perm ((sides R).1++(sides L).2) :=
  merge_perm (pure_sides R).1 (pure_sides L).2

theorem involution (L R : Word) : exchange (exchange L R) (exchange R L)=L := by
  rw [exchange,exchange_spec,exchange_spec]
  exact merge_sides L

theorem new_time (L R : Word) : (exchange L R).length=place L R := by
  rw [(exchange_perm L R).length_eq,List.length_append,place,Nat.add_comm]

theorem new_place (L R : Word) : place (exchange L R) (exchange R L)=L.length := by
  rw [← new_time,involution]

theorem size (L R : Word) : (path L R).length=L.length+R.length := by
  simp [path]

theorem size_exchange (L R : Word) :
    (path (exchange L R) (exchange R L)).length=(path L R).length := by
  rw [size,size,new_time,new_time,place,place]
  have := lengths L
  have := lengths R
  omega

theorem ones_sides (w : Word) : ones w=ones (sides w).1+ones (sides w).2 := by
  rw [← ones_append]
  exact (full w).count_eq _

theorem ones_reverse (w : Word) : ones w.reverse=ones w := List.count_reverse

theorem ones_exchange (L R : Word) :
    ones (path (exchange L R) (exchange R L))=ones (path L R) := by
  simp only [path,ones_append,ones_reverse]
  rw [ones_sides (exchange L R),ones_sides (exchange R L),exchange_spec,exchange_spec,
    ones_sides L,ones_sides R]
  dsimp only
  omega

theorem place_le (L R : Word) : place L R≤(path L R).length := by
  rw [← new_time,← size_exchange L R,size]
  omega

end Collatz.OrderWalk
