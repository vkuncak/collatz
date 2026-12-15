import Collatz.BandArrow

/-!
# What 25 odd transitions buy us

After $i$ transitions the current odd value is fixed
modulo $3^i$ by the choices so far. Multiplying by
three in each transition gains one ternary digit.
Division by two or four loses none because both are
invertible modulo every power of three.

We store a **scaled** representative $r$ of the
current odd value $x$ (`Band.Key`). With $D=2^{33}$
our invariant is
$$
             r\equiv xD^{-1}\pmod {3^i},
                  \qquad 0\le r<3^{25}.
$$
At first this requires agreement only modulo 1.
For a clear step update $3r$ by adding $D^{-1}$,
then halve modulo $P=3^{25}$. Add $P$ before
halving an odd residue (`Band.half_id`). For a
pair halve twice. For an overflow add
$(1-2^{64})D^{-1}$ instead (`Band.Key.wrap`).
We will see why the scaling saves work when
searching the table.
-/

namespace Collatz.Band

def Key (i x r : Nat) : Prop := r<P ∧ r%3^i=x*unit%3^i

variable {i x y r v c : Nat}

theorem half_small (l : r<P) : half r<P := by
  unfold half P at *
  omega

theorem half_id (r : Nat) : 2*half r%P=r%P := by
  have q : 2*half r=r+P*(r%2) := by unfold half P;omega
  rw [q,Nat.add_mul_mod_self_left]

theorem undouble {a b : Nat} (e : 2*a%3^i=2*b%3^i) :
    a%3^i=b%3^i := by
  have odd : 3^i%2=1 := by rw [Nat.pow_mod];simp
  let u := 3^i/2+1
  have h : u*2=3^i+1 := by unfold u;omega
  have k (t : Nat) : u*(2*t%3^i)%3^i=t%3^i := by
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,h,Nat.succ_mul,Nat.add_comm,Nat.add_mul_mod_self_left]
  rw [← k a,e,k]

theorem Key.even (h : Key i (2*y) r) (l : i≤25) : Key i y (half r) := by
  have d : 3^i ∣ P := Nat.pow_dvd_pow _ l
  refine ⟨half_small h.1,undouble ?_⟩
  rw [← Nat.mod_mod_of_dvd _ d,half_id,Nat.mod_mod_of_dvd _ d,h.2,Nat.mul_assoc]

theorem Key.odd (h : Key i x r) (l : i<25) (e : 2*y+c=3*x+1)
    (w : (v+c*unit)%P=unit) : Key (i+1) y (half ((3*r+v)%P)) := by
  have d : 3^(i+1) ∣ P := Nat.pow_dvd_pow _ l
  refine Key.even (y:=y) ?_ l
  refine ⟨Nat.mod_lt _ (by decide),?_⟩
  have q : 3*r%3^(i+1)=3*(x*unit)%3^(i+1) := by
    rw [Nat.pow_succ',Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,h.2]
  have t : (v+c*unit)%3^(i+1)=unit%3^(i+1) := by
    rw [← Nat.mod_mod_of_dvd _ d,w]
  rw [Nat.mod_mod_of_dvd _ d]
  let m := 3^(i+1)
  have lift : (3*r+v+c*unit)%m = (2*y*unit+c*unit)%m := by
    rw [Nat.add_assoc,← Nat.add_mul,e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3,
        Nat.add_mod,q,t,← Nat.add_mod]
  have lift' : 3*r+v+m*((2*y*unit+c*unit)/m) =
      2*y*unit+m*((3*r+v+c*unit)/m) := by
    have := Nat.mod_add_div (3*r+v+c*unit) m
    have := Nat.mod_add_div (2*y*unit+c*unit) m
    omega
  simpa only [Nat.add_mul_mod_self_left] using congrArg (·%m) lift'

theorem Key.rise (h : Key i x r) (l : i<25) (e : 2*y=3*x+1) :
    Key (i+1) y (half ((3*r+unit)%P)) :=
  h.odd l (c:=0) e (by decide)

theorem Key.pair (h : Key i x r) (l : i<25) (e : 4*y=3*x+1) :
    Key (i+1) y (half (half ((3*r+unit)%P))) :=
  (h.rise l (y:=2*y) (by omega)).even l

theorem Key.wrap (h : Key i x r) (l : i<25) (e : 2*y+2*L=3*x+1) :
    Key (i+1) y (half ((3*r+moved)%P)) :=
  h.odd l e (by decide)

end Collatz.Band
