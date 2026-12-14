import CollatzAnalysis.TiltedWords

/-!
# The cost of sharing a destination with a shorter inverse path

Fix a word $v$ from a shallower level. Split the longer words
after their extra rises, and fix the prefix $a$. The suffixes
have one length and one residue class. The correction bound
leaves at most $6\lambda(a)$ possibilities. Each accounts for
at most $4/\lambda(a)^2$ times the product of the prefix weight
and the shallow word's weight. We can sum the resulting bounds
over all such pairs.
-/

namespace CollatzAnalysis.Tilt

open Collatz.ResidueProduct Finset
open scoped Classical

theorem cover {α β : Type} (A : Finset α) (B : Finset β)
    (g : α → ℝ) (p : β → α → Prop) [∀ b, DecidablePred (p b)]
    (hg : ∀ a, 0≤g a) (incl : ∀ a ∈ A, ∃ b ∈ B, p b a) :
    ∑ a ∈ A, g a ≤ ∑ b ∈ B, ∑ a ∈ A.filter (p b), g a := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  obtain ⟨b,hb,ab⟩ := incl a ha
  apply le_trans _ (single_le_sum (f:= fun c => if p c a then g a else 0)
    (fun c _ => by split; exact hg _; exact le_rfl) hb)
  simp [ab]

def rivals (v w : Word) : Prop :=
  Root v (residue w) ∧ ∃ i, Tag i v ∧ Tag i w

def pair (a v w : Word) := rivals v w ∧ ∃ z, w=a++z

def tail (a w : Word) := w.drop a.length

def number (a v w : Word) := C (tail a w) / 3^ones v

theorem pair_tail {a v w : Word} (p : pair a v w) :
    w=a++tail a w := by
  obtain ⟨z,rfl⟩ := p.2
  simp [tail]

theorem same_length {v w w' : Word} (p : rivals v w) (q : rivals v w')
    (eq : ones w = ones w') : w.length=w'.length := by
  obtain ⟨_,i,a,b⟩ := p
  obtain ⟨_,j,c,d⟩ := q
  obtain rfl := a.unique c
  exact b.length d eq

theorem pair_info {a v w : Word} (p : pair a v w) (eq : ones w=ones a + ones v) :
    ones (tail a w)=ones v ∧ Root (tail a w) (residue v) := by
  have e := pair_tail p
  have h : ones (tail a w)=ones v := by
    have d := congrArg ones e
    rw [ones_append] at d
    omega
  have d : Root (a++tail a w) (residue w) := by rw [← e]; exact root_residue w
  have f := (root_iff _ _).mp d.suffix
  have l := (root_iff _ _).mp p.1.1
  rw [h,l] at f
  refine ⟨h,(root_iff _ _).mpr ?_⟩
  rw [h,Nat.mod_eq_of_lt (residue_lt v),f]

theorem pair_inj {a v w w' : Word} (p : pair a v w) (q : pair a v w')
    (h : ones w=ones a + ones v) (h' : ones w'=ones a + ones v)
    (e : number a v w = number a v w') : w=w' := by
  have l := same_length p.1 q.1 (h.trans h'.symm)
  have len : (tail a w).length=(tail a w').length := by simp [tail,l]
  obtain ⟨f,r⟩ := pair_info p h
  obtain ⟨g,s⟩ := pair_info q h'
  unfold Root at r s
  rw [f,len] at r
  rw [g] at s
  unfold number at e
  have b := Nat.mod_add_div (C (tail a w)) (3^ones v)
  rw [← r,s,e,Nat.mod_add_div] at b
  exact (pair_tail p).trans ((congrArg (a ++ ·)
    (C_inj len (f.trans g.symm) b.symm)).trans (pair_tail q).symm)

theorem number_lt {a v w : Word} (p : pair a v w) (c : Credit 0 w)
    (h : ones w=ones a+ones v) : (number a v w : ℝ)<5*gain a := by
  have e := pair_tail p
  have b : 2^a.length * C (tail a w) ≤ C w := by
    have d := congrArg C e
    rw [C_append] at d
    omega
  have t := c.correction.2
  change C w + 2^w.length < 5 * 3^ones w at t
  have d : 3^ones v * number a v w ≤ C (tail a w) := Nat.mul_div_le _ _
  have k := (Nat.mul_le_mul_left (2^a.length) d).trans b
  have r : 2^a.length*(3^ones v*number a v w) < 5*3^ones w :=
    lt_of_le_of_lt (k.trans (Nat.le_add_right _ _)) t
  rw [h,pow_add] at r
  have u : (2:ℝ)^a.length*(3^ones v*(number a v w:ℝ)) <
      5*(3^ones a*3^ones v) := by exact_mod_cast r
  rw [gain,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 3^ones v)
  linarith only [u]

theorem card_pair {a v : Word} {A : Finset Word} (l : 1≤gain a)
    (p : ∀ w∈A, pair a v w ∧ Credit 0 w ∧ ones w=ones a+ones v) :
    (A.card:ℝ) ≤ 6*gain a := by
  have c : A.card ≤ (range (⌊5*gain a⌋₊+1)).card := by
    apply card_le_card_of_injOn (number a v)
    · intro w hw
      obtain ⟨b,d,e⟩ := p w hw
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (number_lt b d e).le))
    intro w hw z hz u
    exact pair_inj (p w hw).1 (p z hz).1 (p w hw).2.2 (p z hz).2.2 u
  rw [card_range] at c
  have d : (A.card:ℝ) ≤ (⌊5*gain a⌋₊:ℝ)+1 := by exact_mod_cast c
  linarith [Nat.floor_le (by linarith : 0≤5*gain a)]

theorem weight_pair {a v w : Word} (p : pair a v w)
    (h : ones w=ones a+ones v) :
    weight w ≤ 4*weight a*weight v/(gain a)^2 := by
  obtain ⟨i,t,u⟩ := p.1.2
  have f := u.lt_twice t
  have x := gain_pos a
  have z := gain_pos w
  rw [cost,cost,cost,h,pow_add]
  have r : gain w ^ 2 ≤ 4 * gain v ^ 2 := by nlinarith
  field_simp
  nlinarith

theorem sum_pair {a v : Word} {A : Finset Word} (l : 1≤gain a)
    (p : ∀ w∈A, pair a v w ∧ Credit 0 w ∧ ones w=ones a+ones v) :
    ∑ w ∈ A, weight w ≤ 24*weight a*weight v/gain a := by
  have x := gain_pos a
  have n := weight_pos a
  have m := weight_pos v
  calc
    _ ≤ ∑ _w ∈ A, 4*weight a*weight v/gain a^2 :=
      sum_le_sum fun w hw => weight_pair (p w hw).1 (p w hw).2.2
    _ = (A.card:ℝ)*(4*weight a*weight v/gain a^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (6*gain a)*(4*weight a*weight v/gain a^2) :=
      mul_le_mul_of_nonneg_right (card_pair l p) (by positivity)
    _ = _ := by field_simp; ring

/-!
## From one pair to a whole level

The loss from a single earlier level decays geometrically in
the difference of the two rise counts. The proof charges each
discarded word to at least one pair. It is safe to charge a
word several times.
-/

def shadow (j : ℕ) (w : Word) := ∃ v ∈ good j 0, rivals v w

theorem loss {d j h : ℕ} (e : h=100*d+j) (A : Finset Word)
    (p : ∀ w ∈ A, w ∈ good h 0 ∧ shadow j w) :
    ∑ w ∈ A, weight w ≤ 24/256^d := by
  let B := good (100*d) 0 ×ˢ good j 0
  let f := fun b : Word × Word => pair b.1 b.2
  have cov : ∀ w ∈ A, ∃ b ∈ B, f b w := by
    intro w ha
    obtain ⟨hw,v,hv,b⟩ := p w ha
    obtain ⟨a,g,z,l⟩ := first_rises hw (by omega : 100*d≤h)
    exact ⟨(a,v),mem_product.mpr ⟨g,hv⟩,b,z,l⟩
  apply (cover A B weight f (fun w => (weight_pos w).le) cov).trans
  calc
    _ ≤ ∑ b ∈ B, (24/256^d)*weight b.1*weight b.2 := by
      apply sum_le_sum
      rintro ⟨a,v⟩ t
      obtain ⟨g,u⟩ := mem_product.mp t
      have s : (256:ℝ)^d≤gain a := sparse_gain g
      have r := (one_le_pow₀ (by norm_num : (1:ℝ)≤256)).trans s
      refine (sum_pair (v:=v) r ?_).trans ?_
      · intro w hw
        obtain ⟨l,m⟩ := mem_filter.mp hw
        obtain ⟨o,c⟩ := data (p w l).1
        exact ⟨m,c,by rw [o,(data g).1,(data u).1,e]⟩
      simp only
      have x := weight_pos a
      have y := weight_pos v
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) s
    _ = (24/256^d)*mass (100*d) 0*mass j 0 := by
      unfold B mass
      rw [sum_product]
      simp only [← mul_sum,← sum_mul]
    _ ≤ _ := by
      have n : 0 ≤ mass (100*d) 0 := sum_nonneg (fun w _ => (weight_pos _).le)
      have k : 0 ≤ mass j 0 := sum_nonneg (fun w _ => (weight_pos _).le)
      have l := (mass_bounds (100*d) 0).2
      have r := (mass_bounds j 0).2
      calc
        _ ≤ (24/256^d:ℝ)*1*1 := by gcongr
        _ = _ := by ring

theorem geo (n : ℕ) : ∑ i ∈ range n, (24:ℝ)/256^(i+1) ≤ 1/10 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    have f (i : ℕ) : (24:ℝ)/256^(i+1+1) = (24/256^(i+1))/256 := by
      rw [pow_succ _ (i+1),div_div]
    simp_rw [f]
    rw [← sum_div]
    norm_num
    linarith

def level (n : ℕ) := 100*(n+1)

def marked (n : ℕ) (w : Word) := ∃ i ∈ range n, shadow (100*(n-i)) w

noncomputable def keep (n : ℕ) := (good (level n) 0).filter (fun w => ¬ marked n w)

theorem kept_mass (n : ℕ) : 1/10 ≤ ∑ w ∈ keep n, weight w := by
  let A := (good (level n) 0).filter (marked n)
  have paid : ∑ w ∈ A, weight w ≤ 1/10 := by
    refine (cover A (range n) weight (fun i => shadow (100*(n-i)))
      (fun w => (weight_pos w).le) (fun w hw => (mem_filter.mp hw).2)).trans ?_
    apply le_trans _ (geo n)
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    apply loss (h:=level n) (j:=100*(n-i)) (by unfold level; omega)
    intro w hw
    exact ⟨(mem_filter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
  have s : ∑ w ∈ A, weight w + ∑ w ∈ keep n, weight w = mass (level n) 0 :=
    sum_filter_add_sum_filter_not _ _ _
  linarith [fifth (level n)]

/-!
## What the surviving words buy us

At any fixed scale a root can accept only one surviving
word. This is the part where we use both same-level
separation and the exclusion across levels.
-/

theorem kept_data {n : ℕ} {w : Word} (h : w ∈ keep n) :
    ones w = level n ∧ Credit 0 w :=
  data (mem_filter.mp h).1

theorem rivals_of_root {i y : ℕ} {v w : Word}
    (a : Tag i v) (b : Tag i w) (p : Root v y) (q : Root w y)
    (l : ones v≤ones w) : rivals v w := by
  refine ⟨(root_iff _ _).mpr ?_,i,a,b⟩
  rw [← (root_iff _ _).mp q,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ l)]
  exact (root_iff _ _).mp p

theorem level_le {i y m n : ℕ} {v w : Word} (hv : v ∈ keep m) (hw : w ∈ keep n)
    (a : Tag i v) (b : Tag i w) (p : Root v y) (q : Root w y) : n≤m := by
  by_contra! l
  apply (mem_filter.mp hw).2
  refine ⟨n-(m+1),mem_range.mpr (by omega),v,?_,rivals_of_root a b p q ?_⟩
  · rw [show 100*(n-(n-(m+1)))=level m by unfold level; omega]
    exact (mem_filter.mp hv).1
  rw [(kept_data hv).1,(kept_data hw).1]
  unfold level
  omega

theorem separated {i y m n : ℕ} {v w : Word} (hv : v ∈ keep m) (hw : w ∈ keep n)
    (a : Tag i v) (b : Tag i w) (p : Root v y) (q : Root w y) :
    m=n ∧ v=w := by
  have e := le_antisymm (level_le hw hv b a q p) (level_le hv hw a b p q)
  obtain ⟨u,f⟩ := kept_data hv
  obtain ⟨z,g⟩ := kept_data hw
  have h : ones v = ones w := by rw [u,e,z]
  have l := a.length b h
  refine ⟨e,f.separate g l h ?_⟩
  unfold Root at p q
  rw [← p,l,h,q]

end CollatzAnalysis.Tilt
