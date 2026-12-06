import CollatzAffineSoundness

/-!
# Internal affine transport with the original target retained

Two exact finite affine equations compose algebraically.  The endpoint
criterion is then applied to the original start n, not an intermediate x.
All numbers and iteration indices are internal finite ordinals.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- From d*x=A*n+b and e*y=U*x+c derive
(d*e)*y=(U*A)*n+(U*b+d*c).  No descent assumption is used in composition. -/
theorem affine_equation_compose {A b d U c e n x y : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hU : U ∈ˢ (omega : V))
    (hc : c ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hx : x ∈ˢ (omega : V)) (hy : y ∈ˢ (omega : V))
    (hfirst : AffineEquation A b d n x)
    (hsecond : AffineEquation U c e x y) :
    AffineEquation (ordinalMul U A)
      (ordinalAdd (ordinalMul U b) (ordinalMul d c)) (ordinalMul d e) n y := by
  have hAO := ordinal_natural hA
  have hbO := ordinal_natural hb
  have hdO := ordinal_natural hd
  have hUO := ordinal_natural hU
  have hcO := ordinal_natural hc
  have heO := ordinal_natural he
  have hnO := ordinal_natural hn
  have hxO := ordinal_natural hx
  have hyO := ordinal_natural hy
  unfold AffineEquation affineNumerator at hfirst hsecond ⊢
  rw [← ordinalMul_assoc hdO heO hyO, hsecond,
    ordinalMul_add hdO (ordinal_mul hUO hxO) hcO,
    ordinalMul_left_comm_finite hd hU hx, hfirst,
    ordinalMul_add hUO (ordinal_mul hAO hnO) hbO,
    ordinalMul_assoc hUO hAO hnO,
    ordinalAdd_assoc (ordinal_mul (ordinal_mul hUO hAO) hnO)
      (ordinal_mul hUO hbO) (ordinal_mul hdO hcO)]

/-- Exact composed-threshold soundness.  The least/lower representative m
and the comparison y<n refer to the original start n throughout. -/
theorem composed_affine_descent {A b d U c e m n x y : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hU : U ∈ˢ (omega : V))
    (hc : c ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V))
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hx : x ∈ˢ (omega : V)) (hy : y ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n)
    (hbase : affineNumerator (ordinalMul U A)
      (ordinalAdd (ordinalMul U b) (ordinalMul d c)) m ∈ˢ ordinalMul (ordinalMul d e) m)
    (hfirst : AffineEquation A b d n x)
    (hsecond : AffineEquation U c e x y) : y ∈ˢ n :=
  affine_descent_sound (ordinalMul_mem_omega hU hA)
    (ordinalAdd_mem_omega (ordinalMul_mem_omega hU hb) (ordinalMul_mem_omega hd hc))
    (ordinalMul_mem_omega hd he) hm hn hy hmn hbase
    (affine_equation_compose hA hb hd hU hc he hn hx hy hfirst hsecond)

/-- Composition agrees with actual internal shortcut iteration at k+j.
The two block identities are assumptions, not an unproved parity evaluator. -/
theorem shortcut_affine_equation_compose {A b d U c e n k j : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hU : U ∈ˢ (omega : V))
    (hc : c ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V))
    (hn : Positive n) (hk : k ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V))
    (hfirst : AffineEquation A b d n (iterate shortcut n k))
    (hsecond : AffineEquation U c e (iterate shortcut n k)
      (iterate shortcut (iterate shortcut n k) j)) :
    AffineEquation (ordinalMul U A)
      (ordinalAdd (ordinalMul U b) (ordinalMul d c)) (ordinalMul d e)
      n (iterate shortcut n (ordinalAdd k j)) := by
  have hx := iterate_positive shortcut (fun _ h => shortcut_positive h) hn hk
  have hy := iterate_positive shortcut (fun _ h => shortcut_positive h) hx hj
  rw [iterate_add shortcut n hk hj]
  exact affine_equation_compose hA hb hd hU hc he hn.1 hx.1 hy.1 hfirst hsecond

theorem shortcut_composed_affine_descent {A b d U c e m n k j : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hU : U ∈ˢ (omega : V))
    (hc : c ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V))
    (hm : m ∈ˢ (omega : V)) (hn : Positive n)
    (hk : k ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n)
    (hbase : affineNumerator (ordinalMul U A)
      (ordinalAdd (ordinalMul U b) (ordinalMul d c)) m ∈ˢ ordinalMul (ordinalMul d e) m)
    (hfirst : AffineEquation A b d n (iterate shortcut n k))
    (hsecond : AffineEquation U c e (iterate shortcut n k)
      (iterate shortcut (iterate shortcut n k) j)) :
    iterate shortcut n (ordinalAdd k j) ∈ˢ n := by
  exact affine_descent_sound (ordinalMul_mem_omega hU hA)
    (ordinalAdd_mem_omega (ordinalMul_mem_omega hU hb) (ordinalMul_mem_omega hd hc))
    (ordinalMul_mem_omega hd he) hm hn.1
    (iterate_positive shortcut (fun _ h => shortcut_positive h) hn (ordinalAdd_mem_omega hk hj)).1
    hmn hbase (shortcut_affine_equation_compose hA hb hd hU hc he hn hk hj hfirst hsecond)

/-- The composed criterion applies uniformly to every member of a guard
whose lower-bound and both exact block equations have been proved. -/
theorem shortcut_composed_affine_class_descent {A b d U c e m k j : V}
    {eligible : V → Prop}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hU : U ∈ˢ (omega : V))
    (hc : c ∈ˢ (omega : V)) (he : e ∈ˢ (omega : V))
    (hm : m ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V))
    (hbase : affineNumerator (ordinalMul U A)
      (ordinalAdd (ordinalMul U b) (ordinalMul d c)) m ∈ˢ ordinalMul (ordinalMul d e) m)
    (hlower : ∀ n, Positive n → eligible n → m ⊆ˢ n)
    (hfirst : ∀ n, Positive n → eligible n →
      AffineEquation A b d n (iterate shortcut n k))
    (hsecond : ∀ n, Positive n → eligible n →
      AffineEquation U c e (iterate shortcut n k)
        (iterate shortcut (iterate shortcut n k) j)) :
    ∀ n, Positive n → eligible n → iterate shortcut n (ordinalAdd k j) ∈ˢ n := by
  intro n hn hguard
  exact shortcut_composed_affine_descent hA hb hd hU hc he hm hn hk hj
    (hlower n hn hguard) hbase (hfirst n hn hguard) (hsecond n hn hguard)

end CollatzOrdinal

#print axioms CollatzOrdinal.affine_equation_compose
#print axioms CollatzOrdinal.composed_affine_descent
#print axioms CollatzOrdinal.shortcut_composed_affine_class_descent
