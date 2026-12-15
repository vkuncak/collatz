import Collatz.DropClasses

/-!
# How a modular inverse gives adjacent bits

Write a start as $r+2^a m$ and let $h$ count the
odd inputs through step $a$. Put $y=T^a r$. By
the lift formula (`walk_lift`) the
state at the split is $y+3^h m$. Its next $b$
parities use only the low $b$ bits. After a
growing prefix, we just need the inequalities
$$
      3^{h+h_j(y+3^h m)}>2^{a+j}
      \quad(1\le j\le b).
$$
These are `DropScan.OpenSuffix`.

Order a binary table (`DropScan.screen`) so that
entry $u$ tests those inequalities on $3^h u$
modulo $2^b$. Compute the offset
$q=3^{-h}y\bmod 2^b$ (`DropScan.phase`).
The inverse exists since $3^h$ is odd. Now $m=0,1,2,\ldots$
uses **adjacent** bits, starting at $q$ and wrapping
around at $2^b$.

This is the table order of
[Angeltveit, §4.1](https://arxiv.org/abs/2602.10466).
We use only first drops here. The equivalence with
actual trajectories (`DropScan.actual_screen`) holds
by kernel proof for $2\le a+b\le447$.
-/

namespace Collatz.DropScan

open WordGrowth WordComparison BandRecord Modification

variable {a b h j x y v r q m n t d : Nat}

def phase (h b y : Nat) :=
  (2^b-binaryRoot (3^h) y b) % 2^b

theorem phase_spec (h b y : Nat) :
    (3^h * phase h b y)%2^b=y%2^b := by
  let z := binaryRoot (3^h) y b
  obtain ⟨v,e⟩ := binaryRoot_dvd (odd_three_pow h) y b
  change 3^h*z+y=2^b*v at e
  have l : z<2^b := binaryRoot_lt _ _ _
  have u : 3^h*(2^b-z)+2^b*v = y+2^b*3^h := by
    rw [← e,← Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt l)]
    ac_rfl
  change 3^h*((2^b-z)%2^b)%2^b=y%2^b
  rw [Nat.mul_mod_mod,← Nat.add_mul_mod_self_left (3^h*(2^b-z)) (2^b) v,
    u,Nat.add_mul_mod_self_left]

def OpenSuffix (a h b y : Nat) : Prop :=
  ∀ j≤b, 0<j → 2^(a+j)<3^(h+oddCount j y)

instance (a h b y : Nat) : Decidable (OpenSuffix a h b y) := by
  unfold OpenSuffix
  infer_instance

def screen (a h b r : Nat) : Bool :=
  decide (OpenSuffix a h b ((3^h*r)%2^b))

theorem same_suffix (e : y%2^b=v%2^b) :
    OpenSuffix a h b y ↔ OpenSuffix a h b v := by
  have k (j : Nat) (l : j≤b) : oddCount j y=oddCount j v := by
    have z := congrArg (·%2^j) e
    have d := Nat.pow_dvd_pow 2 l
    rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d] at z
    rw [← binary_odd_mod y,← binary_odd_mod v,z]
  exact forall_congr' (fun j => forall_congr' fun l => by rw [k j l])

theorem grow_split (x a b : Nat) :
    Growing (a+b) x ↔ Growing a x ∧ OpenSuffix a (oddCount a x) b (walk a x) := by
  constructor
  · intro p
    refine ⟨fun j l f => p _ (by omega) f,?_⟩
    intro j l f
    rw [← oddCount_add]
    exact p _ (by omega) (by omega)
  rintro ⟨p,u⟩ j l f
  by_cases z : j≤a
  · exact p j z f
  have c := u (j-a) (by omega) (by omega)
  rwa [← oddCount_add,Nat.add_sub_of_le (by omega : a≤j)] at c

theorem screen_spec (a h b y m : Nat) :
    screen a h b ((phase h b y+m)%2^b)=true ↔ OpenSuffix a h b (y+3^h*m) := by
  rw [screen,decide_eq_true_eq]
  apply same_suffix
  rw [Nat.mod_mod,Nat.mul_mod_mod,Nat.mul_add,Nat.add_mod,phase_spec,← Nat.add_mod]

theorem growing_screen (x a b m : Nat) :
    Growing (a+b) (x+2^a*m) ↔ Growing a x ∧
      screen a (oddCount a x) b ((phase (oddCount a x) b (walk a x)+m)%2^b)=true := by
  rw [grow_split,(walk_lift a x m).1,(walk_lift a x m).2,screen_spec]
  have e : Growing a (x+2^a*m) ↔ Growing a x := by
    exact ⟨fun p i l w => by rw [← Lifted.counts (show Lifted a x (x+2^a*m) from ⟨m,rfl⟩) l]
                             exact p _ l w,fun z => z.lift m⟩
  rw [e]

theorem actual_screen (p : 2≤a+b) (l : a+b≤447) (x m : Nat) :
    Waiting (a+b) (x+2^a*m) ↔ Growing a x ∧
      screen a (oddCount a x) b ((phase (oddCount a x) b (walk a x)+m)%2^b)=true := by
  rw [waiting_iff p (fun v h j r => timely447 v h j (by omega)),growing_screen]

end Collatz.DropScan
