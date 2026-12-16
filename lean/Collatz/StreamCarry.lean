import Collatz.StreamList

/-!
# Every permitted multiplier needs all its carries

Can an unusually small set of starting carries make the machines
smaller? At any positive remaining clock the two input bits give
opposite parities, because $3^h$ is odd. We can ask for a rise or
a fall at will (`Stream.extend_rises`). Thus every permitted multiplier occurs.

Once the clock reads zero, put $q=3^h$. The new carry after a block
of $j$ bits with value $v$ is
$$
             \left\lfloor\frac{c+qv}{2^j}\right\rfloor.
$$
For $2^j\ge q$ the expression starts at zero, goes up in steps
of at most one and ends at $q-1$. So it visits **every** carry
in the component starting from any one of them. We give an
explicit choice of $v$ for each target.
-/

namespace Collatz.Stream

variable {slow : Bool} {k h c : Nat}

theorem choose_bit (h c a : Nat) (small : a<2) :
    ∃ b, b<2 ∧ (3^h*b+c)%2=a := by
  have o := WordGrowth.odd_three_pow h
  by_cases e : c%2=a
  · exact ⟨0,by decide,by simpa using e⟩
  · exact ⟨1,by decide,by rw [Nat.mul_one]; omega⟩

theorem extend_rises {r j : Nat} (hs : Available slow k ⟨r,h,c⟩)
    (ok : budget slow r j) : ∃ w, Available slow k ⟨0,h+j,w⟩ := by
  induction r using Nat.strongRecOn generalizing h c j with
  | ind r ih =>
    cases r with
    | zero =>
      have e : j=0 := by unfold budget at ok; split at ok <;> omega
      subst j
      exact ⟨c,hs⟩
    | succ r =>
      cases j with
      | zero =>
        obtain ⟨b,l,e⟩ := choose_bit h c 0 (by decide)
        have v := available_read hs l
        simp only [read,Nat.succ_ne_zero,↓reduceIte,e,Nat.add_sub_cancel] at v
        exact ih r (by omega) v (j:=0) (by simp [budget])
      | succ j =>
        obtain ⟨b,l,e⟩ := choose_bit h c 1 (by decide)
        have v := available_read hs l
        rw [show h+j.succ=h+1+j by omega]
        cases slow <;> simp [read,e] at v <;> simp [budget] at ok
        · exact ih r (by omega) v (j:=j) (by simp [budget]; omega)
        · exact ih (r-1) (by omega) v (j:=j) (by simp [budget]; omega)

/-- A whole word of low bits can be read at once in a carry component. -/
theorem carry_word (hs : Available slow k ⟨0,h,c⟩) {j v : Nat} (l : v<2^j) :
    Available slow k ⟨0,h,(c+3^h*v)/2^j⟩ := by
  induction j generalizing c v with
  | zero =>
    have : v=0 := by simpa using l
    simpa [this] using hs
  | succ j ih =>
    have a := available_read hs (b:=v%2) (by omega)
    simp [read] at a
    have b : v/2 < 2^j := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      rw [Nat.pow_succ] at l; exact l)
    have t := ih a b
    have eq : (3^h*(v%2)+c)/2+3^h*(v/2) = (c+3^h*v)/2 := by
      conv => rhs; rw [← Nat.mod_add_div v 2,Nat.mul_add, Nat.mul_left_comm (3^h) 2]
      rw [← Nat.add_assoc,Nat.add_comm c, Nat.add_mul_div_left _ _ (by decide)]
    rw [eq,Nat.div_div_eq_div_mul,← Nat.pow_succ'] at t
    exact t

theorem hit_carry {q p t : Nat} (a : c<q) (b : t<q) (l : q≤p) :
    ∃ v, v<p ∧ (c+q*v)/p=t := by
  -- The largest v with c+qv < (t+1)p also satisfies tp ≤ c+qv.
  let n := (t+1)*p-1-c
  have qp : 0<q := by omega
  have upper : n<q*p := by
    have bound : (t+1)*p ≤ q*p := Nat.mul_le_mul_right p b
    have := Nat.mul_pos qp (show 0<p by omega)
    unfold n; omega
  have bounds := Nat.mod_add_div n q
  have small := Nat.mod_lt n qp
  have expand : n+c+1=t*p+p := by unfold n; rw [Nat.succ_mul]; omega
  refine ⟨n/q,Nat.div_lt_of_lt_mul upper,Nat.div_eq_of_lt_le ?_ ?_⟩
  · omega
  · rw [Nat.succ_mul]; omega

theorem full_component (ok : budget slow k h) (hc : c<3^h) :
    Available slow k ⟨0,h,c⟩ := by
  have s : Available slow k ⟨k,0,0⟩ := available_iff.mpr ⟨0,0,rfl⟩
  obtain ⟨w,p⟩ := extend_rises s ok
  rw [Nat.zero_add] at p
  have wt : w<3^h := available_valid p
  obtain ⟨v,l,e⟩ := hit_carry wt hc (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [← e]
  exact carry_word p l

theorem exact_list {s : State} : Available slow k s ↔ Listed slow k s := by
  refine ⟨available_listed,?_⟩
  rintro (a|⟨z,b,v⟩)
  · exact initial_available a
  · cases s with
    | mk r h c =>
      change r=0 at z
      subst r
      exact full_component b v

end Collatz.Stream
