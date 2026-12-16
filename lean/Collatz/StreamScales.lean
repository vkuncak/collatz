import Collatz.StreamObserver

/-!
# Would changing the base help?

The example with repeated blocks contains much more information.
Each input $j_n$ (`ReturnBits.source`) belongs to an entire progression
on which the answer is affine. Write $b_n=F(j_n)$. Then
$$
   F(j_n+1024\cdot 4^n t)=b_n+9^{n+1}t .
$$
Indeed in $3m+2$ the odd cofactor changes from 1 to $1+12t$.
This leaves the final two falls unchanged. Thus consecutive
**slopes** have ratio $9/4$. No positive power of this ratio
is an integer.

We will compare finite collections of these progressions at a
common spacing $1024\cdot4^K$. Their increments can never be
made equal by multiplying either one by a power of an integer
digit base.
-/

namespace Collatz.ReturnBits

theorem progression (n t : Nat) :
    indexStep (source n+1024*4^n*t) = indexStep (source n)+9^(n+1)*t := by
  let m := blocks n+8*4^n*t
  have eq : source n+1024*4^n*t=128*m+83 := by
    unfold source m
    grind
  have a : 3*m+2=2^(2*n+1)*(1+12*t) := by
    have f := forced n
    rw [Nat.pow_succ,Nat.pow_mul] at f ⊢
    change 3*blocks n+2=4^n*2 at f
    change 3*m+2=4^n*2*(1+12*t)
    unfold m
    grind
  have b : 3^(2*n+1)=3*9^n := by rw [Nat.pow_succ',Nat.pow_mul]
  have md : 3*9^n*(1+12*t)%4=3 := by
    have p : 9^n%4=1 := by rw [Nat.pow_mod]; simp
    rw [Nat.mul_mod, Nat.mul_mod 3,p,show (1+12*t)%4=1 by omega]
  rw [eq,seven,a,trade _ _ (by omega),b]
  have h := exit _ md
  have q := image n
  rw [Nat.pow_succ]
  have d : 3*9^n*(1+12*t) = 3*9^n+4*(9^n*9*t) := by grind
  have := h.trans d
  omega

def scale (K i : Nat) := 9^(i+1)*4^(K-i)

theorem same_spacing {i K : Nat} (l : i≤K) (t : Nat) :
    indexStep (source i+1024*4^K*t)=indexStep (source i)+scale K i*t := by
  have e : 1024*4^K*t=1024*4^i*(4^(K-i)*t) := by
    rw [← Nat.mul_assoc, Nat.mul_assoc 1024 (4^i), Nat.mul_comm (4^i),
      Nat.pow_sub_mul_pow _ l]
  rw [e,progression,scale,Nat.mul_assoc (9^(i+1))]

private theorem scale_relation {i j K : Nat} (lt : i<j) (b : j≤K) :
    scale K i * 9^(j-i) = scale K j * 4^(j-i) := by
  unfold scale
  rw [Nat.mul_right_comm,← Nat.pow_add,Nat.mul_assoc (9^(j+1)),← Nat.pow_add,
    show i+1+(j-i)=j+1 by omega, show K-j+(j-i)=K-i by omega]

theorem scale_pos (K i : Nat) : 0<scale K i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

/-- No base change absorbs a nontrivial ratio between the slopes. -/
theorem different_scales {i j K B : Nat} (lt : i<j) (b : j≤K) (p : 1<B)
    (u v : Nat) : scale K i*B^u ≠ scale K j*B^v := by
  intro e
  have f : 4^(j-i)*B^u=9^(j-i)*B^v := by
    apply Nat.eq_of_mul_eq_mul_left (scale_pos K i)
    rw [← Nat.mul_assoc,← Nat.mul_assoc,scale_relation lt b,
      Nat.mul_right_comm, e,Nat.mul_right_comm (scale K j)]
  by_cases h : u≤v
  · have a := Nat.pow_lt_pow_left (by decide : 4<9) (show j-i≠0 by omega)
    have c := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (n:=u) (by omega : 0<B))
    have d := Nat.mul_le_mul_left (9^(j-i)) (Nat.pow_le_pow_right (by omega : 0<B) h)
    omega
  · have pow : B^u=B^(u-v)*B^v := (Nat.pow_sub_mul_pow B (by omega)).symm
    rw [pow,← Nat.mul_assoc] at f
    have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0<B)) f
    have md : 9^(j-i)%2=1 := by rw [Nat.pow_mod]; simp
    obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le (show 1≤j-i by omega)
    rw [show 4^(j-i)=4*4^d by rw [ed,Nat.pow_add,Nat.pow_one], Nat.mul_assoc] at eq
    omega

end Collatz.ReturnBits
