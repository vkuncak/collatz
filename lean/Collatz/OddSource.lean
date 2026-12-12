import Collatz.Retained

/-! # An odd source for each nondecreasing first landing of an even input

The potential decreases weakly until the first visit to residue 26.
From there two adjacent odd runs and two fixed inverse words suffice.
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

/-- The extra bound records the halving from 25 when entering 80 modulo 81. -/
private structure Safe (x n : Nat) : Prop where
  pos : 0 < n
  live : 0 < scale (n%27)
  bound : 2*mass n ≤ 27*(x+2)
  special : n%81 = 80 → 4*n ≤ x

private theorem Safe.step {x n : Nat} (h : Safe x n) (s : n%27 ≠ 20)
    (e : n%27 ≠ 26) : Safe x (T n) := by
  obtain ⟨a,b⟩ := mass_step h.live s e
  have c := h.bound
  refine ⟨T_pos h.pos,a,by omega,?_⟩
  intro r
  have v : n%27 = 25 := by unfold T at r; split at r <;> omega
  unfold mass at c
  rw [v,show scale 25 = 27 from rfl] at c
  unfold T at *
  split <;> split at r <;> omega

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

def short (v : Nat) := (128*v-1)/3

private theorem short_spec {v : Nat} (h : v%81 = 53) :
    InS (short v) ∧ short v%2 = 1 ∧ 3*short v+1 = 128*v ∧
    landing (short v) = entry v := by
  have e : T (short v) = 64*v := by unfold T short; split <;> omega
  refine ⟨by unfold InS short; omega,by unfold short; omega,by unfold short; omega,?_⟩
  rw [← entry_T,e,lifted (by omega)]

-- Inverse word E^6 O E^2 O from T n. The penultimate inverse
-- segment reaches 11 modulo 27. No intervening point is a stop.
def long (n : Nat) := (1024*T n-11)/9

private theorem long_spec {n : Nat} (h : n%81 = 80) (ho : n%2 = 1) :
    InS (long n) ∧ long n%2 = 1 ∧ 9*long n+11 = 1024*T n ∧
    landing (long n) = entry n := by
  have r : T n%243 = 242 := by unfold T; split <;> omega
  let v := (128*T n-1)/3
  have hv : v%27 = 11 := by unfold v; omega
  have tv : T v = 64*T n := by unfold v; rw [T]; split <;> omega
  have ty : T (long n) = 4*v := by unfold long v; rw [T]; split <;> omega
  have hv' : entry (4*v) = entry v := by
    have a := double (n := 2*v) (by omega) (by omega)
    rw [← Nat.mul_assoc] at a
    exact a.trans (double (by omega) (by omega))
  refine ⟨by unfold InS long; omega,by unfold long; omega,by unfold long; omega,?_⟩
  have q : T n%27 = 26 := by omega
  have chain := lifted q
  rw [← entry_T,ty,hv',entry_step (x := v) (by omega) (by unfold InS; omega),tv,
      chain,entry_step (x := n) (by omega) (by unfold InS; omega)]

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

private def candidate (n : Nat) :=
  if n%81 = 80 then long n
  else if n%81 = 53 then short n else short (adjacent n)

private theorem last {x n : Nat} (safe : Safe x n) (r : n%27 = 26)
    (ge : x ≤ entry n) :
    InS (candidate n) ∧ candidate n%2 = 1 ∧ candidate n ≤ 144*x+245 ∧
    landing (candidate n) = entry n := by
  have b := safe.bound
  unfold mass at b
  rw [r, show scale 26 = 8 from rfl] at b
  unfold candidate
  split
  · rename_i h
    have small := safe.special h
    have hn : n%2 = 1 := by
      by_cases he : n%2 = 0
      · rw [exit r he] at ge
        unfold T at ge
        split at ge <;> omega
      · omega
    obtain ⟨m,p,e,t⟩ := long_spec h hn
    have step : 2*T n = 3*n+1 := by unfold T; split <;> omega
    exact ⟨m,p,by omega,t⟩
  split
  · rename_i h
    obtain ⟨m,p,e,t⟩ := short_spec h
    exact ⟨m,p,by omega,t⟩
  · have ne : n%4 ≠ 0 := by
      intro hn
      rw [exit r (by omega)] at ge
      unfold T at ge
      split at ge <;> omega
    obtain ⟨res,le,eq⟩ := adjacent_spec (n := n) (by omega) ne
    obtain ⟨m,p,e,t⟩ := short_spec res
    exact ⟨m,p,by omega,t.trans eq⟩

def source (x : Nat) := candidate (locate (rank (x/2)) (x/2))

theorem source_spec {x : Nat} (s : InS x) (even : x%2 = 0) (ge : x ≤ landing x) :
    InS (source x) ∧ source x%2 = 1 ∧ source x ≤ 144*x+245 ∧
    landing (source x) = landing x := by
  unfold InS at s
  have big : 27 ≤ x := by
    by_cases e : x = 20
    · rw [e,landing_twenty] at ge
      omega
    · omega
  have v : x/2%27 = 10 := by omega
  have start : Safe x (x/2) := by
    refine ⟨by omega,?_,?_,by omega⟩
    · rw [v]; decide
    · unfold mass
      rw [v, show scale 10 = 27 from rfl]
      omega
  let n := locate (rank (x/2)) (x/2)
  obtain ⟨safe,eq,stop⟩ := locate_spec start _ (Nat.le_refl _)
  have ex : entry n = landing x := eq.trans (by rw [← entry_T,show T x = x/2 by rw [T,ite_eq_left even]])
  rw [← ex] at ge ⊢
  have must : n%27 = 26 := by
    have h : n = 1 ∨ n%27 = 20 ∨ n%27 = 26 := stop
    rcases h with a | a | a
    · rw [a,show entry 1 = 1 by decide] at ge
      omega
    · rw [entry_inS a] at ge
      have b : 2*mass n ≤ 27*(x+2) := safe.bound
      unfold mass at b
      rw [a, show scale 20 = 14 from rfl] at b
      omega
    · exact a
  exact last safe must ge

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
