import Collatz.StreamIsolation

/-!
# No crossed pair can succeed

Take a family of distinct units $a$ reaching 1 at time $r$.
For each one divide
$$
                 2^s a=3^r q_a+c_a,\qquad 0\le c_a<3^r .
$$
The remainders are units and distinct. Indeed multiplication by
$2^s$ is invertible modulo $3^r$, and every $a$ lies between 1
and $2^r<3^r$.

By the column construction choose $d$ low bits of value $p_a$
with $r$ rises and endpoint $c_a$. On appending high digits of
value $q_a$ we obtain at time $d$ the height $2^s a$. So the
result is at 1 at time $d+s+r$.

If we use the low bits $p_b$ of a different member, the height
at time $d$ becomes $3^r q_a+c_b$. The difference from the
intended height is nonzero and smaller than $3^r$ in absolute
value. By isolation, even a visit to 1 **at any earlier time**
is impossible through the deadline. This works for both ways
of crossing the pair.

For example take $d=s=8$ and $r=2$. Both 1 and 4 are at 1
at time 2. Their remainders are 4 and 7 modulo 9. We can
use low values 96 and 196 and high values 28 and 113.
The entries of the table are **starts**, with the two matches
in bold. The kernel checks all four answers below.

| Low part | High part 28 | High part 113 |
|---:|---:|---:|
| 96 | **7264** | 29024 |
| 196 | 7364 | **29124** |
-/

namespace Collatz.Basin

open InverseTime

def rem (s r a : Nat) := (2^s*a)%3^r

def high (s r a : Nat) := (2^s*a)/3^r

variable {s r a b d m : Nat}

theorem decompose (s r a : Nat) : rem s r a+3^r*high s r a=2^s*a := Nat.mod_add_div ..

theorem rem_unit (s : Nat) (p : 0<r) (u : a%3≠0) : Column r (rem s r a) := by
  refine .inr ⟨p,Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
  have dv : 3 ∣ 3^r := Nat.dvd_trans (by decide : 3 ∣ 3^1) (Nat.pow_dvd_pow _ p)
  rw [rem,Nat.mod_mod_of_dvd _ dv]
  exact Cuts.unit_mul (Cuts.binary_unit _) u

theorem rem_inj (p : 0<r) (left : Exact r a) (right : Exact r b)
    (e : rem s r a=rem s r b) : a=b := by
  have short {x : Nat} (h : Exact r x) : x<3^r :=
    Nat.lt_of_le_of_lt (largest (n:=r) ⟨r,Nat.le_refl _,h⟩)
      (Nat.pow_lt_pow_left (by decide) (Nat.ne_zero_of_lt p))
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨v,t,_,u⟩ := Cuts.rotate (Cuts.binary_unit s) (b:=1) (by decide) r 0
    have undo {x : Nat} (h : Exact (r+1) x) :
        (2^v*rem s (r+1) x)%3^(r+1)=x := by
      rw [rem,Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod,← Nat.mul_assoc,u,Nat.add_mul,
        Nat.one_mul,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (short h)]
    exact (undo left).symm.trans ((congrArg (fun z => (2^v*z)%3^(r+1)) e).trans (undo right))

theorem match_only (p : 0<r) (long : 4*r≤s) (left : Exact r a) (right : Exact r b)
    (yes : Within (s+r) (rem s r b+3^r*high s r a)) : b=a := by
  have one : rem s r a<3^r := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have two : rem s r b<3^r := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have dec := decompose s r a
  have e := isolated (nonzero ⟨r,left⟩) p long yes (by omega) (by omega)
  exact rem_inj (s:=s) p right left (by omega)

theorem on_time (s : Nat) (left : Exact r a) :
    Exact (s+r) (rem s r a+3^r*high s r a) := by
  rw [decompose,Exact,walk,orbit_add,show orbit T s (2^s*a)=a from (skip_halves s a).1]
  exact left

theorem sample_square :
    Exact 18 (96+256*28) ∧ Exact 18 (196+256*113) ∧
    ¬Within 18 (96+256*113) ∧ ¬Within 18 (196+256*28) := by decide +kernel

def Between (n : Nat) (S : Question) :=
  (∀ x, Exact n x → S x) ∧ (∀ x, S x → Within n x)

def Matrix (S : Question) (d t m : Nat) :=
  ∃ low upper : Nat → Nat,
    (∀ i, i<m → low i<2^d ∧ upper i<2^t) ∧
    ∀ i j, i<m → j<m → (S (low i+2^d*upper j) ↔ i=j)

theorem identity {S : Question} (test : Between (d+(s+r)) S) (p : 0<r)
    (time : 4*r≤d) (long : 4*r≤s) {a : Nat → Nat} (fam : Family r m a) :
    Matrix S d (s+r) m := by
  have exists_x (i : Nat) : ∃ x, i<m → x<2^d ∧
      ∀ q, walk d (x+2^d*q)=rem s r (a i)+3^r*q ∧ oddCount d (x+2^d*q)=r := by
    by_cases l : i<m
    · obtain ⟨x,e⟩ := all_columns (rem_unit s p (fam.1 i l).1) time
      exact ⟨x,fun _ => e⟩
    · exact ⟨0,fun t => False.elim (l t)⟩
  let low i := Classical.choose (exists_x i)
  have spec (i : Nat) := Classical.choose_spec (exists_x i)
  refine ⟨low,fun j => high s r (a j),?_,?_⟩
  · intro i l
    have h := largest (n:=r) ⟨r,Nat.le_refl _,(fam.1 i l).2⟩
    have le := Nat.mul_le_mul_left (2^s) h
    rw [← Nat.pow_add] at le
    refine ⟨(spec _ l).1,(Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<3))).mpr
      (Nat.lt_of_le_of_lt le ?_)⟩
    have h3 := Nat.pow_lt_pow_right (by decide : 1<3) p
    simpa using Nat.mul_lt_mul_of_pos_left h3 (Nat.two_pow_pos (s+r))
  · intro i j l k
    have eq : walk d (low i+2^d*high s r (a j))=_ := ((spec i l).2 (high s r (a j))).1
    constructor
    · intro yes
      have e := (consume d (show 0<s+r by omega) _).mp (test.2 _ yes)
      rw [eq] at e
      exact fam.2 i j l k (match_only p long (fam.1 j k).2 (fam.1 i l).2 e)
    · rintro rfl
      apply test.1
      rw [Exact,show walk (d+(s+r)) _=walk (s+r) (walk d _) from orbit_add ..,eq]
      exact on_time s (fam.1 i l).2

end Collatz.Basin
