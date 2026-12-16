import Collatz.StreamTargetPower

/-!
# One success excludes all higher slopes

For a column $(h,c)$ use the high part $q$ just constructed.
It fits in $t$ bits because $2^s a<2^{s+r}$. Consider another
column $(j,b)$ with $j\ge h$. Its value on the same $q$ is
$$
       2^s(3^{j-h}a)+b-3^{j-h}c .
$$
Both $b$ and $3^{j-h}c$ are below $3^j\le3^r$. The new
value is too close to the multiple of $2^s$ to reach 1 by
$t=s+r$, unless $b=3^{j-h}c$. If $j>h$, that would make
$b$ a multiple of three, which is impossible. If $j=h$,
the two columns were identical.

Thus each column has a test it passes and that **every
other column of at least its slope fails**. This is
stronger than distinguishing one pair at a time.
-/

namespace Collatz.Basin

variable {d t c h b j r a s q : Nat}

theorem Column.bound (v : Column h c) : c<3^h := by
  rcases v with ⟨rfl,rfl⟩|v
  · decide
  exact v.2.1

theorem choose_high (v : Column h c) (f : h≤d) (l : 5*reserve d≤t) :
    ∃ q s r a, q<2^t ∧ s+r=t ∧ d+4≤r ∧ 4*r≤s ∧ 0<a ∧ Exact r a ∧
      c+3^h*q=2^s*a := by
  obtain ⟨u,p,m⟩ : ∃ u, u%3≠0 ∧ u%3^h=c := by
    rcases v with ⟨rfl,rfl⟩|⟨_,b,n⟩
    · exact ⟨1,by decide,by decide⟩
    exact ⟨c,n,Nat.mod_eq_of_lt b⟩
  obtain ⟨s,r,a,e,y,z,small,onTime,ok⟩ := rotate_at p l
  have div : 3^h ∣ 3^(d+1) := Nat.pow_dvd_pow _ (by omega)
  have rem := congrArg (fun x => x%3^h) ok
  simp only [Nat.mod_mod_of_dvd _ div,m] at rem
  have b : 2^s*a<2^t := by
    rw [← e,Nat.pow_add]
    have big : 2^4≤2^r := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  exact ⟨(2^s*a)/3^h,s,r,a,Nat.lt_of_le_of_lt (Nat.div_le_self ..) b,e,y,z,by omega,onTime,
    by rw [← rem,Nat.mod_add_div]⟩

theorem Column.unique (v : Column j b) (l : h≤j) (e : b=3^(j-h)*c) : j=h ∧ b=c := by
  by_cases k : j=h
  · simp [k] at e
    exact ⟨k,e⟩
  have u : b%3≠0 := by rcases v with v|v <;> omega
  rw [show j-h=(j-h-1)+1 by omega,Nat.pow_succ',Nat.mul_assoc] at e
  omega

theorem crossed (v : Column h c) (w : Column j b) (l : h≤j) (m : j≤r)
    (p : 0<a) (u : 0<r) (z : 4*r≤s) (eq : c+3^h*q=2^s*a)
    (yes : Within (s+r) (b+3^j*q)) : j=h ∧ b=c := by
  have factor : 3^(j-h)*3^h=3^j := by rw [← Nat.pow_add,Nat.sub_add_cancel l]
  have k : 2^s*(3^(j-h)*a)=3^(j-h)*c+3^j*q := by
    rw [Nat.mul_left_comm,← eq,Nat.mul_add,← Nat.mul_assoc,factor]
  have a₁ := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=j-h)) p
  have b₁ := w.bound
  have c₁ := Nat.mul_lt_mul_of_pos_left v.bound (Nat.pow_pos (by decide : 0<3) (n:=j-h))
  rw [factor] at c₁
  have u₁ := Nat.pow_le_pow_right (by decide : 0<3) m
  have e := isolated a₁ u z yes (by omega) (by omega)
  exact w.unique l (by omega)

theorem distinguish (v : Column h c) (f : h≤d) (l : 5*reserve d≤t) :
    ∃ q, q<2^t ∧ Exact t (c+3^h*q) ∧
      ∀ j b, Column j b → h≤j → j≤d → Within t (b+3^j*q) → j=h ∧ b=c := by
  obtain ⟨q,s,r,a,fit,rfl,y,z,p,onTime,eq⟩ := choose_high v f l
  refine ⟨q,fit,?_,fun j b w lo hi yes => crossed v w lo (by omega) p (by omega) z eq yes⟩
  rw [eq,Exact,walk,orbit_add,show orbit T s (2^s*a)=a from (InverseTime.skip_halves s a).1]
  exact onTime

end Collatz.Basin
