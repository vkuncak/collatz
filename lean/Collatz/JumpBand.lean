import Collatz.Arrivals
import Collatz.FloorRank
import Collatz.Lift

/-!
# Growing jumps close to a protected starting value

Call an endpoint protected at level $n$ if every positive source
reaching it within ten steps is at least $n$. Consider a nondecreasing
jump between consecutive marks above the base with start at least
$n$. If the endpoint $y$ is protected and $8y<9n+5$, the length must
be exactly 11 and the start must pass the six-residue test modulo
2048. These binary residues serve a different role from Chapter 5.

A small table of competing arms is checked on residues. The lifting
argument works on the full progressions and compares the competitor
with the original source, which may precede the jump being tested.
-/

namespace Collatz.JumpBand

open Excursion

/-- One of six residues modulo 2048 allowed at the start of a protected low jump. -/
def Six (r : Nat) : Prop := r ∈ [191,303,927,935,1095,2031]

instance (r : Nat) : Decidable (Six r) := by unfold Six; infer_instance

/-- Three exceptional pairs of jump length and starting residue that are handled
before the eleven-step case. -/
def Short (t r : Nat) : Prop :=
  (t = 1 ∧ r = 1) ∨ (t = 3 ∧ r = 3) ∨ (t = 6 ∧ r = 7)

instance (t r : Nat) : Decidable (Short t r) := by unfold Short; infer_instance

/-- For x = r + 2^t q, use u steps from b + 2^u c q. -/
private def rival : Nat → Nat × Nat × Nat
  | 15 => (5,7,1)
  | 231 => (1,165,729)
  | 383 => (10,191,1)
  | 463 => (10,231,1)
  | 543 => (1,387,729)
  | 615 => (6,519,27)
  | 879 => (3,835,243)
  | 1071 => (1,763,729)
  | 1087 => (10,543,1)
  | 1231 => (5,519,27)
  | 1247 => (10,623,1)
  | 1511 => (6,1275,27)
  | 1647 => (1,1173,729)
  | 1703 => (1,1213,729)
  | 1823 => (3,1731,243)
  | 1855 => (10,927,1)
  | 1863 => (4,1179,81)
  | 2015 => (10,1007,1)
  | _ => (0,0,0)

private def Valid (t r u b c : Nat) : Prop :=
  u ≤ 10 ∧ 0 < b ∧ b < r ∧ 2^u*c ≤ 2^t ∧
  walk u b = walk t r ∧ 3^(oddCount u b)*c = 3^(oddCount t r) ∧
  9*b+5 ≤ 8*walk t r ∧ 9*(2^u*c) ≤ 8*3^(oddCount t r)

private instance (t r u b c : Nat) : Decidable (Valid t r u b c) := by
  unfold Valid; infer_instance

private def Check (t r : Nat) : Prop :=
  let a := rival r
  let h := oddCount t r
  2187*r+1024 ≤ 2048*walk t r ∧ 2187*2^t ≤ 2048*3^h ∧
  ((t = 11 ∧ Six r) ∨
   (Short t r ∧ 9*r+5 ≤ 8*walk t r ∧ 9*2^t ≤ 8*3^h) ∨
   Valid t r a.1 a.2.1 a.2.2)

private instance (t r : Nat) : Decidable (Check t r) := by
  unfold Check; dsimp only; infer_instance

private def Test (t h : Nat) : Prop :=
  ∀ r < 2^t, oddCount t r = h →
    (∀ i < t+1, 0 < i → 5*h + 3*i ≤ 5*oddCount i r + 3*t) → Check t r

private instance (t h : Nat) : Decidable (Test t h) := by
  unfold Test; infer_instance

private theorem table : Test 1 1 ∧ Test 3 2 ∧ Test 6 4 ∧ Test 11 7 := by
  native_decide

private theorem scale {a b c d k l e q : Nat}
    (start : k*a+e ≤ l*b) (slope : k*c ≤ l*d) :
    k*(a+c*q)+e ≤ l*(b+d*q) := by
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc k,← Nat.mul_assoc l]
  have := Nat.mul_le_mul_right q slope
  omega

private theorem classify {t r : Nat} (h : Check t r) (q : Nat) :
    let x := r+2^t*q
    let y := walk t x
    2187*x+1024 ≤ 2048*y ∧
    ((t = 11 ∧ Six r) ∨ (Short t r ∧ 9*x+5 ≤ 8*y) ∨
      ∃ m u, 0 < m ∧ m < x ∧ u ≤ 10 ∧ walk u m = y ∧ 9*m+5 ≤ 8*y) := by
  dsimp only
  rw [(walk_lift t r q).1]
  obtain ⟨g,s,alt⟩ := h
  refine ⟨scale g s,?_⟩
  rcases alt with a|⟨short,b,d⟩|good
  · exact Or.inl a
  · exact Or.inr (Or.inl ⟨short,scale b d⟩)
  · let u := (rival r).1
    let b := (rival r).2.1
    let c := (rival r).2.2
    change Valid t r u b c at good
    obtain ⟨le,pos,lt,slope,arr,factor,small,speed⟩ := good
    refine Or.inr (Or.inr ⟨b+2^u*(c*q),u,by omega,?_,le,?_,?_⟩)
    · rw [← Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right q slope)
    · rw [(walk_lift u b (c*q)).1,← Nat.mul_assoc,factor,arr]
    · rw [← Nat.mul_assoc]
      exact scale small speed


private theorem odd_mod {t i : Nat} (x : Nat) (le : i ≤ t) :
    oddCount i (x % 2^t) = oddCount i x := by
  have e : x % 2^t + 2^i * (2^(t-i) * (x / 2^t)) = x := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le,Nat.mod_add_div]
  exact ((walk_lift i _ _).2.symm.trans (congrArg (oddCount i) e))

/-- Any nondecreasing marked jump either has one of six long residues,
has one of three short residues with a large gain, or meets a smaller
positive source with a specified gain relative to that source. -/
theorem cases_of_growth {x t : Nat} (pos : 0 < t) (start : Exceptional x)
    (endpt : Exceptional (walk t x))
    (before : ∀ i, 0 < i → i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x))
    (grow : x ≤ walk t x) :
    2187*x+1024 ≤ 2048*walk t x ∧
    ((t = 11 ∧ Six (x % 2^t)) ∨ (Short t (x % 2^t) ∧ 9*x+5 ≤ 8*walk t x) ∨
      ∃ m u, 0 < m ∧ m < x ∧ u ≤ 10 ∧ walk u m = walk t x ∧ 9*m+5 ≤ 8*walk t x) := by
  obtain ⟨cases,prefixes⟩ := jump_growth_cases pos start endpt before grow
  have test : Test t (oddCount t x) := by
    rcases cases with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;> rw [e]
    · exact table.1
    · exact table.2.1
    · exact table.2.2.1
    · exact table.2.2.2
  have ok := test (x % 2^t) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (odd_mod x (Nat.le_refl t)) (fun i le p => by
      rw [odd_mod x (Nat.le_of_lt_succ le)]
      exact prefixes i p (Nat.le_of_lt_succ le))
  have out := classify ok (x / 2^t)
  dsimp only at out
  rw [Nat.mod_add_div] at out
  exact out

/-- The endpoint is protected against starts below n for the first
ten steps on the visiting arm. The time on the main orbit is unrestricted. -/
def Protected (n y : Nat) := ∀ m u, 0 < m → u ≤ 10 → walk u m = y → n ≤ m

theorem low {n x t : Nat} (pos : 0 < t) (start : Exceptional x)
    (endpt : Exceptional (walk t x))
    (before : ∀ i, 0 < i → i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x))
    (grow : x ≤ walk t x) (floor : n ≤ x)
    (safe : Protected n (walk t x)) (near : 8*walk t x < 9*n+5) :
    t = 11 ∧ Six (x % 2048) := by
  rcases (cases_of_growth pos start endpt before grow).2 with b|b|⟨m,u,p,_,le,e,h⟩
  · obtain ⟨rfl,r⟩ := b
    exact ⟨rfl,r⟩
  · omega
  · have := safe m u p le e
    omega

theorem low_miss {D : Nat → Nat} (mon : FloorRank.Mono D) (long : FloorRank.Long D)
    {n x : Nat} (ex : Exceptional x)
    (miss : ¬ TupleBound.Lex (FloorRank.rank D (jump x)) (FloorRank.rank D x))
    (floor : n ≤ x) (safe : Protected n (jump x)) (near : 8*jump x < 9*n+5) :
    walk 11 x = jump x ∧ Six (x % 2048) := by
  obtain ⟨grow,endpt⟩ := FloorRank.miss_grows mon long ex miss
  obtain ⟨t,pos,_,eq,_,before⟩ := jump_spec ex
  rw [← eq] at grow endpt safe near
  obtain ⟨rfl,r⟩ := low pos ex endpt before grow floor safe near
  exact ⟨eq,r⟩

/-- A low miss lies in a narrow interval of possible *sources*.
The rounding constants cancel. -/
theorem low_source {D : Nat → Nat} (mon : FloorRank.Mono D) (long : FloorRank.Long D)
    {n x : Nat} (ex : Exceptional x)
    (miss : ¬ TupleBound.Lex (FloorRank.rank D (jump x)) (FloorRank.rank D x))
    (floor : n ≤ x) (safe : Protected n (jump x)) (near : 8*jump x < 9*n+5) :
    243*x ≤ 256*n ∧ Six (x % 2048) := by
  refine ⟨?_,(low_miss mon long ex miss floor safe near).2⟩
  obtain ⟨grow,endpt⟩ := FloorRank.miss_grows mon long ex miss
  obtain ⟨t,pos,_,eq,_,before⟩ := jump_spec ex
  rw [← eq] at grow endpt near
  have := (cases_of_growth pos ex endpt before grow).1
  omega

/-- After ten steps of a constant arrival count, the monitored
interval supplies a new comparison floor, even far above the initial
source. The repetition test looks only a bounded distance ahead. -/
theorem flat_miss {D : Nat → Nat} (mon : FloorRank.Mono D) (long : FloorRank.Long D)
    {n i j a L B : Nat} (pos : 0 < n) (start : a < i) (later : i < j) (gap : a+10 < j)
    (flat : Arrivals.missing n L j B = Arrivals.missing n L a B)
    (simple : ∀ s t, a ≤ s → s < t → t ≤ j+a+L → walk s n ≠ walk t n)
    (ex : Exceptional (walk i n)) (dest : jump (walk i n) = walk j n)
    (miss : ¬ TupleBound.Lex (FloorRank.rank D (walk j n)) (FloorRank.rank D (walk i n)))
    (near : 8*walk j n < 9*(B+1)+5) :
    243*walk i n ≤ 256*(B+1) ∧ Six (walk i n % 2048) := by
  have eq : Arrivals.missing n L i B = Arrivals.missing n L a B :=
    Nat.le_antisymm (Arrivals.weak (Nat.le_of_lt start) _ _ _)
      (by rw [← flat]; exact Arrivals.weak (Nat.le_of_lt later) _ _ _)
  have floor := Arrivals.protected_of_flat (k := 0) start eq
    (fun s t l h b => simple s t l h (by omega)) _ 0 (walk_pos pos i) (by decide) rfl
  apply low_source mon long ex _ floor
  · rw [dest]
    exact Arrivals.protected_of_flat gap flat simple
  · rw [dest]; exact near
  · rw [dest]; exact miss

end Collatz.JumpBand
