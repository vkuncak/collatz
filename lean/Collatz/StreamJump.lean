import Collatz.StreamFactor

/-!
# Exactly how many new words enter?

Count the accepted words once with weak comparison and once
with strict comparison. The increase as the multiplier reaches
$2^i/3^m$ is the difference of those counts. It is
$$
                    D_{i,m}P_n
$$
for $i+n$ remaining steps. Here $D_{i,m}$ counts length-$i$
negative paths with $m$ rises. $P_n$ counts positive paths
of length $n$. We count paths with all **nonempty suffixes**
of that sign. Reversing the lists gives the equivalent count
using prefixes.

The proof implements the split at the unique minimum. Its
two signs force one condition on each part. For example the
increase at $8/3$ for three steps is two. The eligible words
are $010$ and $001$, both with one rise.
-/

namespace Collatz.OrderWalk

open ResidueProduct DropScan

instance (b : Bool) (w : Word) : Decidable (Pure b w) :=
  decidable_of_iff _ (pure_iff w).symm

def count (n : Nat) (test : Word → Bool) := (fullWords n).countP test
def nonnegative (n A B : Nat) := count n (fun w => decide (Closed A B w))
def strictly (n A B : Nat) := count n (fun w => decide (Above A B w))
def negativePaths (i m : Nat) := count i (fun w => decide (ones w=m ∧ Pure false w))
def positivePaths (i : Nat) := count i (fun w => decide (Pure true w))

variable {L R : Word} {i j m n : Nat}

theorem minimum (L R : Word) :
    Closed (2^L.length) (3^ones L) (path L R) ↔ Pure false L ∧ Pure true R := by
  rw [pure_iff,pure_iff]
  constructor
  · intro all
    constructor
    · exact fun j l => (past L R l).mp (all j (by rw [size];omega))
    · intro j l
      have t := (future L R (j:=R.length-j) (by omega) (by omega)).mp
        (all _ (by rw [size];omega))
      rwa [Nat.sub_sub_self (Nat.le_of_lt l)] at t
  · rintro ⟨u,v⟩ j l
    rw [size] at l
    rcases Nat.lt_trichotomy j L.length with a|a|a
    · exact (past L R a).mpr (u j a)
    · rw [a,path,List.take_left,Nat.mul_comm];exact Nat.le_refl _
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
      exact (future L R (by omega) (by omega)).mpr (v _ (by omega))

theorem at_min (L R : Word) (l : L.length=i) :
    (Closed (2^i) (3^m) (path L R) ∧ ¬Above (2^i) (3^m) (path L R)) ↔
    (ones L=m ∧ Pure false L) ∧ Pure true R := by
  subst i
  constructor
  · rintro ⟨weak,no⟩
    have eq : ones L=m := by
      apply Classical.byContradiction
      intro bad
      apply no
      intro j le
      apply Nat.lt_of_le_of_ne (weak j le)
      intro hit
      obtain ⟨e,t⟩ := factors hit
      rw [e,path,List.take_left] at t
      exact bad t
    rw [← eq,minimum] at weak
    exact ⟨⟨eq,weak.1⟩,weak.2⟩
  · rintro ⟨⟨rfl,p⟩,q⟩
    refine ⟨(minimum L R).mpr ⟨p,q⟩,?_⟩
    intro bad
    have t := bad L.length (by rw [size];omega)
    rw [path,List.take_left,Nat.mul_comm] at t
    omega

theorem separate (A B : Nat) (ws : List Word) :
    ws.countP (fun w => decide (Closed A B w)) =
    ws.countP (fun w => decide (Above A B w)) +
    ws.countP (fun w => decide (Closed A B w ∧ ¬Above A B w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,ih]
    by_cases p : Above A B w
    · have q : Closed A B w := fun j l => Nat.le_of_lt (p j l)
      simp [p,q,Nat.add_right_comm]
    · by_cases q : Closed A B w <;> simp [p,q,Nat.add_assoc]

theorem jump (i m n : Nat) :
    nonnegative (i+n) (2^i) (3^m) =
      strictly (i+n) (2^i) (3^m) + negativePaths i m * positivePaths n := by
  simp only [nonnegative,strictly,negativePaths,positivePaths,count]
  rw [separate]
  congr 1
  apply product
  intro L R l _
  simp only [decide_eq_true_eq]
  exact at_min L R l

theorem sample_jump : negativePaths 3 1=2 ∧ nonnegative 3 8 3=6 ∧ strictly 3 8 3=4 :=
  by decide +kernel

end Collatz.OrderWalk
