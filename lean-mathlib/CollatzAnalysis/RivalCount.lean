import CollatzAnalysis.SavingSplit
import Collatz.MarginCode

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# The cost of a better earlier arrival

At a strict improvement of the earlier ratio on a live word,
hold fixed the arrival time $s$ of the earlier rival. The
same set of addresses suffices as for a loss. Only the
proof that the word can be paid for by a pair changes.
-/

def raised (s : ℕ) (w : Word) :=
  Improved w ∧ ∃ v, v.length=s ∧ Pursues v w

theorem close_bridge {z : ℝ} (hz : 1≤z) {p u v : Word}
    (l : u.length=v.length) (b : Pursues v (p++u)) :
    wt z (p++u)≤bridge z u v := by
  have f : ones p ≤ p.length := List.count_le_length
  have e : (p++u).length=u.length+p.length := by rw [List.length_append,add_comm]
  have a := wt_cancel hz e (by rw [ones_append];omega)
  have h := e.trans (by rw [l] : u.length+p.length=v.length+p.length)
  have m := wt_cancel hz h (b.rises h)
  have hp : 0<z := by linarith
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul a m (wt_nonneg hp _) (wt_nonneg hp _)

theorem rival_address {s n : ℕ} {z : ℝ} (hz : 1≤z) (w : Word)
    (h : w ∈ pool (raised s) n) :
    ∃ t ∈ entries n s, original t=w ∧ wt z w≤charge z t := by
  obtain ⟨l,f,v,k,g⟩ := mem_pool.mp h
  let p := w.take (n-s)
  let u := w.drop (n-s)
  have eq : p++u=w := List.take_append_drop ..
  have l1 : p.length=n-s := by simp [p,l]
  have m := g.2.2.1
  have l2 : u.length=v.length := by unfold u;rw [List.length_drop];omega
  have t : Pursues v (p++u) := by rwa [eq]
  have a := t.meet (by rwa [eq]) l2
  obtain ⟨c,r,o⟩ := t.codes a
  refine ⟨⟨(p,ones u,ones v,c),u,v⟩,?_,eq,?_⟩
  · have l3 : ones u ≤ u.length := List.count_le_length
    have l4 : ones v ≤ v.length := List.count_le_length
    rw [eq,l,l1] at r
    have q : |c|≤(n:ℤ)*3^(n-s) := by simpa using Int.ofNat_le.mpr r
    simp only [entries,addresses,mem_sigma,mem_product,mem_range,mem_words,
      mem_Icc,pairs,mem_filter]
    exact ⟨⟨l1,by omega,by omega,abs_le.mp q⟩,⟨l2.trans k,k⟩,a,
      by simp [label,triple,o]⟩
  exact (congrArg (wt z) eq.symm).trans_le (close_bridge hz l2 t)

theorem short_save {z ρ : ℝ} (hz : 1≤z) (hρ : 0<ρ)
    (bound : ∀ s a, joint z s a≤2*ρ^s) (n s : ℕ) :
    mass z (raised s) n ≤ 4*(n+1:ℝ)^3*(6:ℝ)^(n-s)*ρ^s := by
  have c := cover_sum (pool (raised s) n) (entries n s) original (wt z) (charge z)
    (fun _ => sqrt_nonneg _) (rival_address hz)
  refine c.trans ?_
  rw [entries,sum_sigma]
  calc
    _ ≤ ∑ _i ∈ addresses n s, 2*ρ^s := sum_le_sum fun i _ => bound s (triple i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h := Nat.cast_le (α:=ℝ) |>.mpr (count_addresses n s)
      push_cast at h
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0≤2*ρ^s)).trans_eq (by ring)

/-!
Use the relaxed score bound $g+1$ to charge long savings.
Count the missing $g$ falls as before. We only pay one
extra factor $\exp r$ for the larger set of prefixes.
-/

def rivalTickets (n s : ℕ) : Finset Ticket :=
  (range (n-s+1)).sigma fun g =>
    pool (front (g+1)) (n-s-g) ×ˢ (pool Live s ×ˢ range ((n+1)*2^g))

def rivalCode (w : Word) : Ticket → Prop
  | ⟨g,p,v,j⟩ => ∃ u, w=p++u ∧ Split [] u v g ∧ tag u=j

theorem rival_decode {r : Ticket} {w w' : Word} (a : rivalCode w r)
    (b : rivalCode w' r) : w=w' := by
  obtain ⟨g,p,v,j⟩ := r
  obtain ⟨u,rfl,k,t⟩ := a
  obtain ⟨u',rfl,l,s⟩ := b
  rw [k.identify l (t.trans s.symm)]

theorem rival_ticket {n s : ℕ} (z : ℝ) (w : Word) (h : w ∈ pool (raised s) n) :
    ∃ r ∈ rivalTickets n s, rivalCode w r ∧ wt z w=fee z (slipOf r) := by
  obtain ⟨l,_,v,t,h⟩ := mem_pool.mp h
  obtain ⟨p,u,g,rfl,f,k,d,b⟩ := h.cut
  refine ⟨⟨g,p,v,tag u⟩,?_,⟨u,rfl,k,rfl⟩,?_⟩
  · have a := lg_le (Nat.pow_pos (by decide : 0<3)) d
    rw [lg_mul (by positivity) (by positivity),lg_pow,lg_pow,lg_pow,lg_two,
      mul_one,mul_one] at a
    have u1 : score p≤g+1 := by unfold score kappa;push_cast at a;linarith
    rw [l] at b
    obtain ⟨_,c,_,_,m,_⟩ := k
    rw [List.length_append] at l
    simp only [rivalTickets,mem_sigma,mem_range,mem_product,mem_pool]
    exact ⟨by omega,⟨by omega,f,by push_cast;exact u1⟩,⟨t,c⟩,b⟩
  obtain ⟨_,_,j,_,m,_⟩ := k
  simp only [slipOf,fee,wt,ones_append,List.length_append,j,m,pow_add,div_pow,
    one_pow,div_mul_div_comm,mul_one,mul_assoc]

theorem rival_paid (n s : ℕ) (z : ℝ) :
    (∑ r ∈ rivalTickets n s, fee z (slipOf r)) =
      ∑ g ∈ range (n-s+1),
        (n+1:ℝ)*(2/(1+z))^g * mass z (front (g+1)) (n-s-g) * wins z s := by
  rw [rivalTickets,sum_sigma]
  apply sum_congr rfl
  intro g _
  rw [sum_product,wins,mass,mass]
  conv => rhs; lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [slipOf,fee,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,div_pow,one_pow]
  ring

theorem long_save {z r : ℝ} (hz : 0<z) (hr : 0≤r)
    (n s : ℕ) :
    mass z (raised s) n≤exp r*(n+1:ℝ)^2 * (max (shrink z r) (tilt z r))^(n-s) := by
  have c : mass z (raised s) n≤∑ u ∈ rivalTickets n s, fee z (slipOf u) := by
    apply charging _ _ (wt z) (fun u => fee z (slipOf u)) rivalCode
      _ (rival_ticket z) (fun a b => rival_decode a b)
    rintro ⟨g,p,v,j⟩ _
    exact mul_nonneg (mul_nonneg (wt_nonneg hz p) (wt_nonneg hz v)) (by positivity)
  rw [rival_paid] at c
  refine c.trans ?_
  let ρ := max (shrink z r) (tilt z r)
  have f := shrink_pos hz r
  have g := tilt_pos hz r
  have p : 0<ρ := f.trans_le (le_max_left ..)
  calc
    _ ≤ ∑ _i ∈ range (n-s+1), exp r*(n+1:ℝ)*ρ^(n-s) := by
      apply sum_le_sum
      intro j hj
      have l := Nat.le_of_lt_succ (mem_range.mp hj)
      have a := front_le hz hr (n-s-j) (j+1)
      have b : wins z s ≤ 1 := mass_le_one hz _ _
      have t := mass_nonneg hz (front (j+1)) (n-s-j)
      refine (mul_le_of_le_one_right (by positivity) b).trans ?_
      refine (mul_le_mul_of_nonneg_left a (by positivity)).trans ?_
      rw [pow_succ' (exp r) j, show ((n:ℝ)+1)*(2/(1+z))^j*(exp r*exp r^j*tilt z r^(n-s-j))=
          exp r*(n+1)*((2/(1+z))^j*exp r^j*tilt z r^(n-s-j)) by ring,← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ρ^j*ρ^(n-s-j) := mul_le_mul
          (pow_le_pow_left₀ f.le (le_max_left ..) j)
          (pow_le_pow_left₀ g.le (le_max_right ..) _) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add,Nat.add_sub_of_le l]
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,pow_two]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← mul_assoc (exp r),mul_comm _ (exp r*(n+1))]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.add_le_add_right (Nat.sub_le n s) 1)) (by positivity)

end

end CollatzAnalysis.Survival
