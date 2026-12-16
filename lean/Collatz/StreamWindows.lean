import Collatz.StreamIdentify

/-!
# Reading beyond the clock

After $k+j$ pairs the low $j$ output bits must already match.
Any mismatch makes every continuation fail. Otherwise we are
left with the equation
$$
            3^h u + c = y + 2^k v.
$$
Here $c$ is the carry after $j$ extra input bits. The number $y$
records the last $k$ output bits read. Every carry occurs and
those $k$ output bits can be arbitrary. This explains the
interval of differences $-(2^k-1),\ldots,3^h-1$.
-/

namespace Collatz.Pairs

def after (k d x y u v : Nat) :=
  walk k (x+2^d*u)=y+2^d*v

theorem before (d r x y : Nat) :
    after (d+r) d x y = (Row.mk r (oddCount d x) (walk d x) d y).accepts := by
  funext u v
  rw [after,Row.accepts,walk,orbit_add]
  change (walk r (walk d (x+2^d*u))=y+2^d*v) = (walk r (3^(oddCount d x)*u+walk d x)=y+2^d*v)
  rw [(walk_lift d x u).1,Nat.add_comm (walk d x)]

theorem extend {d x z j : Nat} (l : x<2^d) (h : z<2^j) :
    x+2^d*z<2^(d+j) := by
  have e := Nat.mul_le_mul_left (2^d) h
  rw [Nat.mul_succ] at e
  rw [Nat.pow_add]
  omega

theorem unpack {d j x : Nat} (f : x<2^(d+j)) :
    ∃ a z, a<2^d ∧ z<2^j ∧ x=a+2^d*z := by
  rw [Nat.pow_add,Nat.mul_comm] at f
  exact ⟨x%2^d,x/2^d,Nat.mod_lt _ (Nat.two_pow_pos _),
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr f,(Nat.mod_add_div _ _).symm⟩

theorem after_clock (k j a z p y : Nat) (lp : p<2^j) (u v : Nat) :
    let h := oddCount k a
    let t := walk k a + 3^h*z
    after k (k+j) (a+2^k*z) (p+2^j*y) u v ↔
    t%2^j=p ∧ (Row.mk 0 h (t/2^j) k y).accepts u v := by
  intro h t
  have left : a+2^k*z+2^(k+j)*u=a+2^k*(z+2^j*u) := by
    rw [Nat.pow_add,Nat.mul_add,Nat.mul_assoc (2^k),Nat.add_assoc]
  have right : p+2^j*y+2^(k+j)*v=p+2^j*(y+2^k*v) := by
    rw [Nat.add_comm k,Nat.pow_add,Nat.mul_add,Nat.mul_assoc (2^j),Nat.add_assoc]
  have eq : walk k a+3^(oddCount k a)*(z+2^j*u) =
      t%2^j + 2^j*(3^h*u+t/2^j) := by
    have split := Nat.mod_add_div t (2^j)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (3^(oddCount k a)) (2^j)]
    unfold t h at *
    omega
  rw [after,left,right,(walk_lift k _ _).1,eq]
  simp only [Row.accepts,walk,orbit]
  constructor
  · intro e
    have m := congrArg (fun n => n%2^j) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_eq_of_lt lp] at m
    rw [m] at e
    exact ⟨m,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) (Nat.add_left_cancel e)⟩
  · rintro ⟨m,e⟩
    rw [m,e]

theorem any_count {k h : Nat} (le : h≤k) :
    ∃ x, x<2^k ∧ oddCount k x=h := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm h]
  have := Nat.two_pow_pos h
  let a := 2^h-1
  refine ⟨2^r*a,?_,?_⟩
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by unfold a; omega) (Nat.two_pow_pos _)
  · have z := (walk_lift r 0 a).2
    rw [Nat.zero_add,zeros] at z
    have e : walk r (2^r*a)=a := Stream.even_run false _ _
    rw [oddCount_add,z,e,Nat.zero_add]
    exact ones h

theorem all_offsets {k h c y : Nat} (le : h≤k) (hc : c<3^h) (hy : y<2^k) :
    ∃ d x b, x<2^d ∧ b<2^d ∧ after k d x b=(Row.mk 0 h c k y).accepts := by
  obtain ⟨a,l,e⟩ := any_count le
  have wc : walk k a<3^h := by
    rw [← e]
    exact Stream.available_valid (Stream.low_state false a k 0 l)
  let j := 3^h
  obtain ⟨z,fit,t⟩ := Stream.hit_carry wc hc (Nat.le_of_lt Nat.lt_two_pow_self)
  let p := (walk k a + 3^h*z)%2^j
  have low : p<2^j := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨k+j,a+2^k*z,p+2^j*y,extend l fit,?_,?_⟩
  · rw [Nat.add_comm k]
    exact extend low hy
  · funext u v
    apply propext
    have link := after_clock k j a z p y low u v
    dsimp only at link
    rw [link,e,t]
    exact and_iff_right rfl

end Collatz.Pairs
