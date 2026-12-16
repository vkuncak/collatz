import Collatz.StreamRotation

/-!
# The coarsest exact abstraction

An observation $P$ may have any set of answers. We call $a$ a
change if $P(a-1)\ne P(a)$ (`Cuts.Change`). Two carries can share
a state exactly when none of the doubled changes separates them.

For one direction, if two future observations differ, there is
a change between the resulting carries. Pull it back. For the
converse, a change between the two answers need not make the answers
different. So wait until the same cut comes around again with a
word long enough to compress the whole bank to two adjacent carries.
We can then force our two states to sit immediately on opposite
sides of that change.
-/

namespace Collatz.Cuts

variable {α : Type} {q x y a n : Nat} {P : Nat → α}

def Change (q : Nat) (P : Nat → α) (a : Nat) :=
  0<a ∧ a<q ∧ P (a-1)≠P a

def Distinct (q : Nat) (P : Nat → α) (x y : Nat) :=
  ∃ n v, v<2^n ∧ P (advance q n v x)≠P (advance q n v y)

private theorem somewhere (le : x≤y) (ne : P x≠P y) :
    ∃ a, x<a ∧ a≤y ∧ P (a-1)≠P a := by
  induction y with
  | zero =>
    have := Nat.eq_zero_of_le_zero le
    exact False.elim (ne (congrArg P this))
  | succ y ih =>
    by_cases e : P y=P (y+1)
    · obtain ⟨a,l,h,c⟩ := ih (by
        rcases Nat.lt_or_eq_of_le le with t|t
        · omega
        · exact False.elim (ne (congrArg P t))) (fun eq => ne (eq.trans e))
      exact ⟨a,l,by omega,c⟩
    · exact ⟨y+1,Nat.lt_of_le_of_ne le (fun g => ne (congrArg P g)),Nat.le_refl _,e⟩

theorem adjacent (h : a<q) (l : y<q) (long : q≤2^n)
    (i : x<(2^n*a)%q) (j : (2^n*a)%q≤y) :
    ∃ v, v<2^n ∧ advance q n v x=a-1 ∧ advance q n v y=a := by
  obtain ⟨v,w,b,e⟩ := (threshold n l h).mpr ⟨i,j⟩
  have step : advance q n v y ≤ advance q n v x+1 := by
    have lt := Nat.div_add_mod (x+q*v) (2^n)
    have small := Nat.mod_lt (x+q*v) (Nat.two_pow_pos n)
    apply Nat.le_of_lt_succ
    rw [advance,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),advance,Nat.succ_mul,Nat.succ_mul]
    rw [Nat.mul_comm (2^n) _] at lt
    omega
  exact ⟨v,w,by omega,by omega⟩

theorem arbitrary_observer {h : Nat} (le : x≤y) (l : y<3^h) :
    Distinct (3^h) P x y ↔
    ∃ a n, Change (3^h) P a ∧ x<(2^n*a)%3^h ∧ (2^n*a)%3^h≤y := by
  constructor
  · rintro ⟨n,v,w,e⟩
    obtain ⟨a,f,g,diff⟩ := somewhere (monotone _ _ _ le) e
    exact ⟨a,n,⟨by omega,Nat.lt_of_le_of_lt g (fits l w),diff⟩,splits l f g⟩
  · rintro ⟨a,n,⟨p,f,diff⟩,i,j⟩
    cases h with
    | zero => simp at f; omega
    | succ d =>
      let m := 3^(d+1)
      let r := 2*3^d*m
      have size : m ≤ 2^(r+n) := by
        have lt : m ≤ r := Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
        exact Nat.le_trans (by omega : m≤r+n) (Nat.le_of_lt Nat.lt_two_pow_self)
      obtain ⟨w,eq,_⟩ := Extremal.four_block d m
      have same : (2^(r+n)*a)%3^(d+1)=(2^n*a)%3^(d+1) := by
        rw [Nat.pow_add,show 2^r=1+3^(d+1)*w from eq,Nat.mul_assoc,Nat.add_mul,
          Nat.one_mul,Nat.mul_assoc,Nat.add_mul_mod_self_left]
      rw [← same] at i j
      obtain ⟨v,vfit,lo,hi⟩ := adjacent f l size i j
      exact ⟨r+n,v,vfit,by rwa [lo,hi]⟩

end Collatz.Cuts
