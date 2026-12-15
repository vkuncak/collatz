import Collatz.RecordWindow

/-!
# Generating possible rivals once

For the rest of this chapter take $D=N$. We need
a short list for those rivals that have saved at
least one fall. By time $k+1$ they must already
have fewer than $b$ falls, since we only need to
test dates $k+2$ or later. The first two inputs must
be odd, so start with the two low bits of 3.

If we have specified $d$ low bits, the two lifts
are $x$ and $x+2^d$. Their entries at $d$ differ by
a power of three (`walk_lift`), hence have
opposite parity. To prescribe a rise choose one
lift. To prescribe a fall choose the other
(`Multiplier.parityLift`).

`Multiplier.lowRows` generates the starts with $m$
additional bits and fewer than $b$ falls. The last
bit chooses between two lists with respective
budgets $b$ and $b-1$. This is Pascal's recursion.
For $m=k-1$ the length is the sum of the first
$b$ binomial coefficients in row $k-1$, counting
missing terms as zero. The coarse bound $k^{b-1}$
for $b,k\ge1$ follows by induction in
`Multiplier.low_size`.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i a b y z k L : Nat}

def parityLift (k p x : Nat) := if walk k x % 2=p then x else x+2^k

def lowRows : Nat → Nat → List Nat
  | 0,0 => []
  | 0,_+1 => [3]
  | _+1,0 => []
  | m+1,c+1 =>
    (lowRows m (c+1)).map (parityLift (m+2) 1) ++
    (lowRows m c).map (parityLift (m+2) 0)

theorem lift_row (x k : Nat) :
    falls (k+2) (x+2^(k+2))=falls (k+2) x ∧
    walk (k+2) (x+2^(k+2))%2 ≠ walk (k+2) x%2 ∧
    (x+2^(k+2))%4=x%4 := by
  obtain ⟨g,h⟩ := walk_lift (k+2) x 1
  simp only [Nat.mul_one] at g h
  refine ⟨by rw [falls,falls,h],?_,?_⟩
  · rw [g]
    have := odd_three_pow (oddCount (k+2) x)
    omega
  rw [Nat.pow_add]
  omega

theorem parity_mem {p : Nat} (h : p<2) {S : List Nat}
    (r : ∀ v, v∈S ↔ v<2^(k+2) ∧ v%4=3 ∧ falls (k+2) v<b) :
    x ∈ S.map (parityLift (k+2) p) ↔
      x<2^(k+1+2) ∧ x%4=3 ∧ falls (k+2) x<b ∧ walk (k+2) x%2=p := by
  rw [List.mem_map,show k+1+2=k+2+1 by omega,Nat.pow_succ]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨m,c,f⟩ := (r v).mp hv
    obtain ⟨z,a,w⟩ := lift_row v k
    unfold parityLift
    split <;> omega
  rintro ⟨m,c,f,e⟩
  by_cases g : x<2^(k+2)
  · exact ⟨x,(r _).mpr ⟨g,c,f⟩,by rw [parityLift,ite_eq_left e]⟩
  let v := x-2^(k+2)
  have u : v+2^(k+2)=x := by unfold v;omega
  obtain ⟨z,a,w⟩ := lift_row v k
  rw [u] at z a w
  refine ⟨v,(r _).mpr ⟨by omega,by omega,by omega⟩,?_⟩
  unfold parityLift
  split <;> omega

theorem low_rows (k b x : Nat) :
    x∈lowRows k b ↔ x<2^(k+2) ∧ x%4=3 ∧ falls (k+2) x<b := by
  induction k generalizing b x with
  | zero =>
    cases b with
    | zero => simp [lowRows]
    | succ b =>
      simp only [lowRows,List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨by decide,by decide,by rw [show falls 2 3=0 from rfl];omega⟩
      rintro ⟨u,v,_⟩
      omega
  | succ k ih =>
    cases b with
    | zero => simp [lowRows]
    | succ b =>
      rw [lowRows,List.mem_append,parity_mem (by decide : 1<2) (ih _),
        parity_mem (by decide : 0<2) (ih _),show k+1+2=k+2+1 by omega]
      have z := split_count (k+2+1) x
      rw [InverseTime.last_count] at z
      have := split_count (k+2) x
      omega

theorem low_size (k b : Nat) : (lowRows k (b+1)).length≤(k+1)^b := by
  induction k generalizing b with
  | zero => simp [lowRows]
  | succ k ih =>
    rw [lowRows,List.length_append,List.length_map,List.length_map]
    cases b with
    | zero =>
      have e : lowRows k 0=[] := by cases k <;> rfl
      have := ih 0
      simp [e] at this ⊢
      exact this
    | succ b =>
      have r := Nat.add_le_add (ih (b+1)) (ih b)
      apply Nat.le_trans r
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end Collatz.Multiplier
