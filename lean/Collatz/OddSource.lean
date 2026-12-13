import Collatz.Retained

/-!
# An odd source for each nondecreasing first landing of an even input

The target in a replacement problem already comes with a known source.
Use that extra information to bound the size of the new one. For a
positive even index $k$, we either descend immediately or can find an
odd index $j\le144k+115$ with $F(j)=F(k)$. Compare this with computing
a preimage of an arbitrary target from scratch.

The potential decreases weakly until the first visit to residue 26.
Reversing odd steps there, followed by an adjacent run comparison,
gives one source class for all nondecreasing returns.
We compute the witness directly, without scanning an interval of indices.
-/

namespace Collatz.OddSource

/-- Zero means unreachable before the first 26 or the first stop. -/
def scale : Nat → Nat
  | 1 | 7 | 10 | 16 | 19 | 25 => 27
  | 2 | 5 | 11 | 14 | 23 => 18
  | 4 | 22 => 21
  | 8 | 17 => 12
  | 20 => 14
  | 26 => 8
  | _ => 0

/-- Multiply the shifted value $n+1$ by the factor for its residue modulo 27. This
controls the path before residue 26. -/
def mass (n : Nat) := scale (n%27) * (n+1)

private def slope (i : Nat) := if i%2 = 0 then 27 else 81

-- Check both coefficients on each progression i + 54m.
private theorem edges : ∀ i : Fin 54,
    0 < scale (i.val%27) → i.val%27 ≠ 20 → i.val%27 ≠ 26 →
    0 < scale (T i.val%27) ∧ mass (T i.val) ≤ mass i.val ∧
    scale (T i.val%27) * slope i.val ≤ scale (i.val%27) * 54 := by
  decide

private theorem mass_step {n : Nat} (p : 0 < scale (n%27))
    (s : n%27 ≠ 20) (e : n%27 ≠ 26) :
    0 < scale (T n%27) ∧ mass (T n) ≤ mass n := by
  let i := n%54
  let m := n/54
  have r : n%27 = i%27 := by unfold i; omega
  have r' : T n%27 = T i%27 := step_mod n
  have decomp : n = i+54*m := by unfold i m; omega
  have step : T n = T i + slope i*m := by
    unfold T slope
    split <;> split <;> omega
  rw [r] at p s e
  obtain ⟨pos,b,c⟩ := edges ⟨i,Nat.mod_lt n (by decide)⟩ p s e
  change 0 < scale (T i%27) at pos
  change mass (T i) ≤ mass i at b
  change scale (T i%27)*slope i ≤ scale (i%27)*54 at c
  refine ⟨by rwa [r'],?_⟩
  have d := Nat.mul_le_mul_right m c
  rw [Nat.mul_assoc, Nat.mul_assoc (scale (i%27))] at d
  unfold mass at b ⊢
  rw [r',r,show T n + 1 = T i+1+slope i*m by omega,
      show n+1 = i+1+54*m by omega, Nat.mul_add, Nat.mul_add (scale (i%27))]
  exact Nat.add_le_add b d

private structure Safe (x n : Nat) : Prop where
  pos : 0 < n
  live : 0 < scale (n%27)
  bound : 2*mass n ≤ 27*(x+2)

private theorem Safe.step {x n : Nat} (h : Safe x n) (s : n%27 ≠ 20)
    (e : n%27 ≠ 26) : Safe x (T n) := by
  obtain ⟨a,b⟩ := mass_step h.live s e
  have c := h.bound
  exact ⟨T_pos h.pos,a,by omega⟩

/-- Stop at one, a return, or the start of the final run. -/
def locate : Nat → Nat → Nat
  | 0, n => n
  | t+1, n => if n = 1 ∨ n%27 = 20 ∨ n%27 = 26 then n else locate t (T n)

private theorem locate_spec {x n : Nat} (h : Safe x n) (t : Nat) (ht : rank n ≤ t) :
    let u := locate t n
    Safe x u ∧ entry u = entry n ∧ (u = 1 ∨ u%27 = 20 ∨ u%27 = 26) := by
  induction t generalizing n with
  | zero =>
    refine ⟨h,rfl,?_⟩
    change n = 1 ∨ n%27 = 20 ∨ n%27 = 26
    by_cases a : n = 1
    · exact .inl a
    by_cases b : n%27 = 20
    · exact .inr (.inl b)
    have := rank_drop h.pos a b
    omega
  | succ t ih =>
    rw [locate]
    split
    · rename_i done; exact ⟨h,rfl,done⟩
    · rename_i go
      have hn := h.pos
      have s : n%27 ≠ 20 := by omega
      have := rank_drop hn (by omega) s
      obtain ⟨safe,eq,endAt⟩ := ih (h.step s (by omega)) (by omega)
      exact ⟨safe,eq.trans (entry_step (by omega) s).symm,endAt⟩

private theorem double {n : Nat} (h : 0 < n) (s : (2*n)%27 ≠ 20) :
    entry (2*n) = entry n := by
  rw [entry_step (by omega) s, show T (2*n) = n by simp [T]]

-- Inverse word E^6 O, starting at a point congruent to 53 modulo 81.
private theorem lifted {v : Nat} (r : v%27 = 26) :
    entry (64*v) = entry v := by
  have d (a : Nat) (ha : 0 < a) (s : (2*a)%27 ≠ 20) := double ha s
  have h₂ := d v (by omega) (by omega)
  have h₄ := d (2*v) (by omega) (by omega)
  have h₈ := d (4*v) (by omega) (by omega)
  have h₁₆ := d (8*v) (by omega) (by omega)
  have h₃₂ := d (16*v) (by omega) (by omega)
  have h₆₄ := d (32*v) (by omega) (by omega)
  simp only [← Nat.mul_assoc] at h₄ h₈ h₁₆ h₃₂ h₆₄
  exact h₆₄.trans (h₃₂.trans (h₁₆.trans (h₈.trans (h₄.trans h₂))))

/-- For $v\equiv53\pmod{81}$ this source takes one odd step to $64v$, then halves
six times to $v$. -/
def short (v : Nat) := (128*v-1)/3

theorem short_spec {v : Nat} (h : v%81 = 53) :
    InS (short v) ∧ short v%128 = 85 ∧ 3*short v+1 = 128*v ∧
    landing (short v) = entry v := by
  have e : T (short v) = 64*v := by unfold T short; split <;> omega
  refine ⟨by unfold InS short; omega,by unfold short; omega,by unfold short; omega,?_⟩
  rw [← entry_T,e,lifted (by omega)]

private theorem exit {n : Nat} (h : n%27 = 26) (e : n%2 = 0) :
    entry n = T (n/2) := by
  have a : n/2%27 = 13 := by omega
  have b : InS (T (n/2)) := by unfold InS T; split <;> omega
  rw [entry_step (x := n) (by omega) (by unfold InS; omega),
      show T n = n/2 by rw [T,ite_eq_left e],
      entry_step (x := n/2) (by omega) (by unfold InS; omega), entry_inS b]

private theorem neighbor {n : Nat} (h : n%27 = 26) (e : n%4 = 2) :
    entry (2*n+1) = entry n := by
  have t : T (2*n+1) = 3*n+2 := by unfold T; split <;> omega
  rw [entry_step (x := 2*n+1) (by omega) (by unfold InS; omega), t,
      exit (n := 3*n+2) (by omega) (by omega), exit h (by omega)]
  unfold T
  split <;> split <;> omega

private def adjacent (n : Nat) : Nat :=
  if n%2 = 1 ∧ entry n = entry ((n-1)/2) then (n-1)/2 else 2*n+1

private theorem adjacent_spec {n : Nat} (h : n%81 = 26) (ne : n%4 ≠ 0) :
    (adjacent n)%81 = 53 ∧ adjacent n ≤ 2*n+1 ∧ entry (adjacent n) = entry n := by
  unfold adjacent
  split
  · rename_i b
    exact ⟨by omega,by omega,b.2.symm⟩
  · rename_i b
    refine ⟨by omega,by omega,?_⟩
    by_cases hn : n%2 = 1
    · exact ((adjacent_entry_mod9 (by omega) hn).resolve_left (fun e => b ⟨hn,e⟩)).symm
    · exact neighbor (by omega) (by omega)


-- Strip a factor of three from the shifted value while n ≡ −1 mod 81.
-- The new point still lies in 26 modulo 27 and maps to n.
private def strip (n : Nat) : Nat :=
  if n%81 = 80 then strip ((2*n-1)/3) else n
termination_by n
decreasing_by omega

private theorem strip_spec {n : Nat} (h : n%27 = 26) :
    strip n ≤ n ∧ (strip n%81 = 26 ∨ strip n%81 = 53) ∧ entry (strip n) = entry n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [strip]
    split
    · let u := (2*n-1)/3
      have t : T u = n := by unfold T u; split <;> omega
      have l : u < n := by unfold u; omega
      have r : u%27 = 26 := by unfold u; omega
      obtain ⟨a,b,c⟩ := ih u l r
      have e : entry u = entry n := by rw [entry_step (by omega) (by unfold InS; omega),t]
      exact ⟨Nat.le_trans a (Nat.le_of_lt l),b,c.trans e⟩
    · exact ⟨Nat.le_refl _,by omega,rfl⟩

private def candidate (n : Nat) :=
  let u := strip n
  if u%81 = 53 then short u else short (adjacent u)

private def Valid (z y b : Nat) :=
  InS y ∧ y%128 = 85 ∧ y ≤ b ∧ landing y = z

private theorem last {x n b : Nat} (r : n%27 = 26) (ge : x ≤ entry n)
    (small : n < 4*x) (size : 256*(n+1) ≤ 3*b+129) :
    Valid (entry n) (candidate n) b := by
  obtain ⟨le,h,e⟩ := strip_spec r
  unfold candidate
  dsimp only
  split
  · rename_i q
    obtain ⟨m,p,c,t⟩ := short_spec q
    exact ⟨m,p,by omega,t.trans e⟩
  · have res : strip n%81 = 26 := by omega
    have ne : strip n%4 ≠ 0 := by
      intro hn
      rw [← e,exit (n := strip n) (by omega) (by omega)] at ge
      unfold T at ge
      split at ge <;> omega
    obtain ⟨res',le',eq⟩ := adjacent_spec res ne
    obtain ⟨m,p,c,t⟩ := short_spec res'
    exact ⟨m,p,by omega,t.trans (eq.trans e)⟩

private def after (v : Nat) := candidate (locate (rank v) v)

private theorem after_spec {x v : Nat} (big : 27 ≤ x) (start : Safe x v)
    (ge : x ≤ entry v) : Valid (entry v) (after v) (144*x+245) := by
  let n := locate (rank v) v
  obtain ⟨safe,eq,stop⟩ := locate_spec start _ (Nat.le_refl _)
  have ex : entry n = entry v := eq
  rw [← ex] at ge ⊢
  have b : 2*mass n ≤ 27*(x+2) := safe.bound
  unfold mass at b
  have must : n%27 = 26 := by
    have h : n = 1 ∨ n%27 = 20 ∨ n%27 = 26 := stop
    rcases h with a | a | a
    · rw [a,show entry 1 = 1 by decide] at ge
      omega
    · rw [entry_inS a] at ge
      rw [a, show scale 20 = 14 from rfl] at b
      omega
    · exact a
  rw [must, show scale 26 = 8 from rfl] at b
  exact last must ge (by omega) (by omega)

/-- Replace an even section value with a nondecreasing return by an odd section
source with the same landing. -/
def source (x : Nat) := after (x/2)

theorem source_spec {x : Nat} (s : InS x) (even : x%2 = 0) (ge : x ≤ landing x) :
    InS (source x) ∧ source x%128 = 85 ∧ source x ≤ 144*x+245 ∧
    landing (source x) = landing x := by
  unfold InS at s
  have big : 27 ≤ x := by
    by_cases e : x = 20
    · rw [e,landing_twenty] at ge
      omega
    · omega
  have v : x/2%27 = 10 := by omega
  have start : Safe x (x/2) := by
    refine ⟨by omega,?_,?_⟩
    · rw [v]; decide
    · unfold mass
      rw [v, show scale 10 = 27 from rfl]
      omega
  have ex : landing x = entry (x/2) := by rw [← entry_T,show T x = x/2 by rw [T,ite_eq_left even]]
  rw [ex] at ge ⊢
  exact after_spec big start ge

private def fromOdd (a : Nat) :=
  if a%2 = 1 then candidate (T a)
  else if (a/2)%2 = 1 then short (4*T (a/2)) else after (a/4)

set_option maxHeartbeats 600000 in
private theorem fromOdd_spec {x a : Nat} (s : x%27 = 20) (eq : 2*a = 3*x+1)
    (ge : x ≤ entry a) : Valid (entry a) (fromOdd a) (192*x+149) := by
  have ha : a%27 = 17 := by omega
  have step := entry_step (x := a) (by omega) (by unfold InS; omega)
  rw [step] at ge ⊢
  unfold fromOdd
  split
  · have t : 2*T a = 3*a+1 := by unfold T; split <;> omega
    exact last (by omega) ge (by omega) (by omega)
  · have t : T a = a/2 := by unfold T; split <;> omega
    rw [t,entry_step (x := a/2) (by omega) (by unfold InS; omega)] at ge ⊢
    split
    · have z : 2*T (a/2) = 3*(a/2)+1 := by rw [T]; split <;> omega
      have d := double (n := T (a/2)) (by omega) (by omega)
      have d' := double (n := 2*T (a/2)) (by omega) (by omega)
      rw [← Nat.mul_assoc] at d'
      obtain ⟨m,p,c,t'⟩ := short_spec (v := 4*T (a/2)) (by omega)
      exact ⟨m,p,by omega,t'.trans (d'.trans d)⟩
    · have q : T (a/2) = a/4 := by unfold T; split <;> omega
      rw [q] at ge ⊢
      have v : a/4%27 = 11 := by omega
      have start : Safe x (a/4) := by
        refine ⟨by omega,?_,?_⟩
        · rw [v]; decide
        · unfold mass
          rw [v, show scale 11 = 18 from rfl]
          omega
      obtain ⟨m,p,c,t'⟩ := after_spec (by omega) start ge
      exact ⟨m,p,by omega,t'⟩

/-- The same replacement for either initial parity. Its guarantee applies when the
section value does not decrease at the landing. -/
def universal (x : Nat) := if x%2 = 0 then source x else fromOdd (T x)

theorem universal_spec {x : Nat} (s : InS x) (ge : x ≤ landing x) :
    InS (universal x) ∧ universal x%128 = 85 ∧ universal x ≤ 192*x+149 ∧
    landing (universal x) = landing x := by
  unfold universal
  split
  · rename_i e
    obtain ⟨m,p,c,t⟩ := source_spec s e ge
    unfold InS at s
    exact ⟨m,p,by omega,t⟩
  · have eq : 2*T x = 3*x+1 := by unfold T; split <;> omega
    exact fromOdd_spec s eq ge

/-- For positive $k$ with $F(k)\ge k$, this index is $83$ modulo 128 and has the
same image under $F$. -/
def choose (k : Nat) := universal (point k) / 27

theorem choose_spec {k : Nat} (p : 0 < k) (ge : k ≤ indexStep k) :
    choose k%128 = 83 ∧ choose k ≤ 192*k+147 ∧ indexStep (choose k) = indexStep k := by
  have le : point k ≤ landing (point k) := by
    have stop := (gap_spec (x := point k) (by unfold point; omega)).2.2.1
    unfold indexStep at ge
    unfold Stop InS at stop
    unfold point at *
    omega
  obtain ⟨s,o,b,land⟩ := universal_spec (point_mem k) le
  have eq : point (choose k) = universal (point k) := point_index s
  have same : indexStep (choose k) = indexStep k := by rw [indexStep,eq,land]; rfl
  unfold point at eq o b
  exact ⟨by omega,by omega,same⟩

theorem single_class {k : Nat} (p : 0 < k) :
    indexStep k < k ∨ ∃ j, j%128 = 83 ∧ j ≤ 192*k+147 ∧ indexStep j = indexStep k := by
  by_cases lt : indexStep k < k
  · exact .inl lt
  exact .inr ⟨choose k,choose_spec p (by omega)⟩

/-- The replacement index with the sharper size bound $144k+115$ for positive even
$k$ and $F(k)\ge k$. -/
def pick (k : Nat) := source (point k) / 27

theorem pick_spec {k : Nat} (e : k%2 = 0) (p : 0 < k) (ge : k ≤ indexStep k) :
    pick k%2 = 1 ∧ pick k ≤ 144*k+115 ∧ indexStep (pick k) = indexStep k := by
  have le : point k ≤ landing (point k) := by
    have stop := (gap_spec (x := point k) (by unfold point; omega)).2.2.1
    unfold indexStep at ge
    unfold Stop InS at stop
    unfold point at *
    omega
  obtain ⟨s,o,b,land⟩ := source_spec (point_mem k) (by unfold point; omega) le
  have eq : point (pick k) = source (point k) := point_index s
  have same : indexStep (pick k) = indexStep k := by rw [indexStep,eq,land]; rfl
  unfold point at eq o b
  exact ⟨by omega,by omega,same⟩

theorem replace_index {k : Nat} (e : k%2 = 0) (p : 0 < k) :
    indexStep k < k ∨ ∃ j, j%2 = 1 ∧ j ≤ 144*k+115 ∧ indexStep j = indexStep k := by
  by_cases lt : indexStep k < k
  · exact .inl lt
  exact .inr ⟨pick k,pick_spec e p (by omega)⟩

/-- Omit positive even indices. If the next index is no smaller, use the bounded odd replacement. -/
def rule : Deletion where
  omitted k := k%2 = 0 ∧ 0 < k
  test := fun _ => inferInstance
  bound k := 144*k+115
  zero := by decide
  large := by intro k; omega
  mono := by intro k j h; omega
  replace_index := by
    intro k h
    rcases replace_index h.1 h.2 with lt | ⟨j,o,b,t⟩
    · exact .inl lt
    · exact .inr ⟨j,by omega,b,t⟩

end Collatz.OddSource
