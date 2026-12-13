import Collatz.Compression
import Collatz.Nine

/-!
# The first record of odd steps over even steps

## A walk of heights

Draw an up-step for each odd input and a down-step for each even
input. With $h$ odd inputs among $t$ steps the height, or balance,
is $h-(t-h)=2h-t$. Stop on reaching 1 or first attaining height
$+1$. This is a new kind of record. The earlier score with coefficients
317 and 200 is no longer used to define the sampling times.

For $n=7$ the raw walk is $62\to31\to47\to71$. The heights after
each step are $-1,0,1$. Thus the record step sends 7 to 8.

Starting at a positive point congruent to 8 modulo 9, follow the shortcut
orbit until it reaches 1 or the number of odd inputs first exceeds the
number of even inputs. The latter event returns to 8 modulo 9. Earlier
visits to that class are allowed. The search carries a signed count and
uses only logarithmically many steps.
-/

namespace Collatz.Record

/-- Odd minus even inputs among the first t steps, excluding the endpoint. -/
def excess (t x : Nat) : Int := 2 * (oddCount t x : Int) - t

theorem excess_succ (t x : Nat) :
    excess (t+1) x = excess t x + 2 * ((walk t x % 2 : Nat) : Int) - 1 := by
  unfold excess
  rw [oddCount_add, show oddCount 1 (walk t x) = walk t x % 2 by simp [oddCount]]
  omega

theorem excess_add (s t x : Nat) :
    excess (s+t) x = excess s x + excess t (walk s x) := by
  unfold excess
  rw [oddCount_add]
  omega

private def seek : Nat → Nat → Nat → Int → Nat
  | 0, i, _, _ => i
  | fuel+1, i, v, e =>
    if v = 1 ∨ e = 1 then i
    else seek fuel (i+1) (T v) (e + 2 * ((v%2 : Nat) : Int) - 1)

private def pairs (x : Nat) := 7 * (x.log2 + 1)

/-- Search for the first record or 1, allowing time zero at 1. -/
def gap (x : Nat) : Nat := seek (2*pairs x + 1) 0 x 0

/-- The state when the odd count first exceeds the even count by one, or when the
path stops at 1. -/
def landing (x : Nat) := walk (gap x) x

private theorem seek_spec (x fuel i : Nat) :
    let j := seek fuel i (walk i x) (excess i x)
    i ≤ j ∧ (j = i+fuel ∨ walk j x = 1 ∨ excess j x = 1) ∧
    ∀ t, i ≤ t → t < j → ¬ (walk t x = 1 ∨ excess t x = 1) := by
  induction fuel generalizing i with
  | zero =>
    dsimp only [seek, Nat.add_zero]
    exact ⟨Nat.le_refl _, .inl rfl, by intros; omega⟩
  | succ fuel ih =>
    dsimp only [seek]
    split
    · rename_i hit
      exact ⟨Nat.le_refl _, .inr hit, by intros; omega⟩
    · rename_i miss
      have h := ih (i+1)
      dsimp only at h
      rw [excess_succ, show walk (i+1) x = T (walk i x) from orbit_succ T i x,
          show i+1+fuel = i+(fuel+1) by omega] at h
      refine ⟨Nat.le_trans (by omega) h.1,h.2.1,?_⟩
      intro t he lt
      by_cases e : t = i
      · exact e.symm ▸ miss
      exact h.2.2 t (by omega) lt

theorem gap_le {x i : Nat} (hit : walk i x = 1 ∨ excess i x = 1) : gap x ≤ i := by
  apply Nat.le_of_not_lt
  intro lt
  exact (seek_spec x (2*pairs x + 1) 0).2.2 i (Nat.zero_le _) lt hit

private theorem before {x t : Nat} (lt : t < gap x) :
    walk t x ≠ 1 ∧ excess t x ≠ 1 :=
  ⟨fun h => Nat.not_le.mpr lt (gap_le (.inl h)), fun h => Nat.not_le.mpr lt (gap_le (.inr h))⟩

-- A balanced nonempty prefix must end in an odd step. Its endpoint
-- is then 2 modulo 3, so the next odd step leads to 8 modulo 9.
private theorem carry {x t : Nat} (hx : x%9 = 8) (le : t ≤ gap x) :
    excess t x ≤ 1 ∧ (excess t x = 0 → walk t x%3 = 2) ∧
    (excess t x = 1 → walk t x%9 = 8) := by
  induction t with
  | zero =>
    have e : excess 0 x = 0 := rfl
    rw [e,show walk 0 x = x from rfl]
    omega
  | succ t ih =>
    obtain ⟨bound,bal,_⟩ := ih (by omega)
    have ne := (before (x := x) (t := t) le).2
    rw [excess_succ, show walk (t+1) x = T (walk t x) from orbit_succ T t x, T]
    split <;> omega

theorem initial {x i : Nat} (hx : x%9 = 8) (lt : i < gap x) :
    walk i x ≠ 1 ∧ excess i x ≤ 0 := by
  have h := (carry hx (Nat.le_of_lt lt)).1
  obtain ⟨a,b⟩ := before lt
  exact ⟨a,by omega⟩

/-- Before either stopping event, each even step has input at least 4.
It therefore multiplies the shifted value by at most 3/5, while each
odd step has multiplier 3/2. -/
theorem contraction {x t : Nat} (hx : x%9 = 8) (ht : t < gap x) :
    (walk t x + 1) * 2^(oddCount t x) * 5^(t - oddCount t x) ≤ 3^t * (x+1) := by
  induction t with
  | zero => simp [walk, orbit, oddCount]
  | succ t ih =>
    let v := walk t x
    let j := oddCount t x
    have hp : 0 < v := walk_pos (by omega) t
    have hw : walk (t+1) x = T v := orbit_succ T t x
    have hn : T v ≠ 1 := hw ▸ (before ht).1
    have hj : j ≤ t := by
      have h := (initial hx (i := t) (by omega)).2
      unfold excess at h
      unfold j
      omega
    have h := Nat.mul_le_mul_left 3 (ih (by omega))
    rw [show oddCount (t+1) x = j + v%2 by
      rw [oddCount_add]; simp [v,j,oddCount], hw, Nat.pow_succ' (m := 3), Nat.mul_assoc 3]
    apply Nat.le_trans _ h
    by_cases ev : v%2 = 0
    · have hb : (T v+1)*5 ≤ 3*(v+1) := by rw [T,ite_eq_left ev] at hn ⊢; omega
      rw [ev,Nat.add_zero j,show t+1-j = t-j+1 by omega,Nat.pow_succ]
      calc
        _ = (T v+1)*5*(2^j * 5^(t-j)) := by ac_rfl
        _ ≤ 3*(v+1)*(2^j * 5^(t-j)) := Nat.mul_le_mul_right _ hb
        _ = 3*((v+1)*2^j*5^(t-j)) := by ac_rfl
    · have hb : (T v+1)*2 = 3*(v+1) := by rw [T,ite_eq_right ev]; omega
      rw [show v%2 = 1 by omega, show t+1-(j+1) = t-j by omega, Nat.pow_succ']
      change _ ≤ 3*((v+1)*2^j*5^(t-j))
      rw [← Nat.mul_assoc (T v+1),hb]
      exact Nat.le_of_eq (by ac_rfl)

/-- Every two steps together contract the shifted value by 9/10 on
average as long as the record and terminal tests both fail. -/
theorem contraction_even {x s : Nat} (hx : x%9 = 8) (ht : 2*s < gap x) :
    10^s * (walk (2*s) x + 1) ≤ 9^s * (x+1) := by
  let j := oddCount (2*s) x
  have hj : j ≤ s := by
    have h := (initial hx ht).2
    unfold excess at h
    unfold j
    omega
  have hc : 10^s ≤ 2^j * 5^(2*s-j) := by
    have h := Nat.pow_le_pow_left (show 2 ≤ 5 by decide) (s-j)
    rw [show 10 = 2*5 from rfl, Nat.mul_pow, show 2*s-j = (s-j)+s by omega,
        Nat.pow_add, ← Nat.mul_assoc, show 2^s = 2^j*2^(s-j) by rw [← Nat.pow_add]; congr; omega]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  have he := contraction hx ht
  rw [Nat.pow_mul 3 2 s, Nat.mul_assoc, Nat.mul_comm (walk (2*s) x+1)] at he
  exact Nat.le_trans (Nat.mul_le_mul_right _ hc) he

-- Seven pairs shrink by at least a factor of two.
theorem deadline {x : Nat} (hx : x%9 = 8) : gap x ≤ 14*(x.log2+1) := by
  apply Nat.le_of_not_lt
  intro bad
  have lt : 2*pairs x < gap x := by unfold pairs; omega
  have hc := contraction_even hx lt
  have hh : 9^pairs x * (x+1) ≤ 10^pairs x := by
    have h : x+1 ≤ 2^(x.log2+1) := Nat.lt_log2_self
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    unfold pairs
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hp : 0 < walk (2*pairs x) x := walk_pos (by omega) _
  have hle : 10^pairs x * (walk (2*pairs x) x + 1) ≤ 10^pairs x * 1 := by
    rw [Nat.mul_one]
    exact Nat.le_trans hc hh
  have e := Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide))
  omega

theorem hit {x : Nat} (hx : x%9 = 8) : landing x = 1 ∨ excess (gap x) x = 1 := by
  have h : gap x = 0 + (2*pairs x+1) ∨ landing x = 1 ∨ excess (gap x) x = 1 :=
    (seek_spec x (2*pairs x+1) 0).2.1
  have := deadline hx
  exact h.resolve_left (by unfold pairs; omega)

/-- First-record contract on physical inputs. No restriction is placed on
earlier visits to the same residue with nonpositive excess. -/
theorem spec {x : Nat} (hx : x%9 = 8) :
    0 < gap x ∧ (landing x = 1 ∨ landing x%9 = 8) ∧
    (landing x ≠ 1 → excess (gap x) x = 1) ∧
    ∀ i, 0 < i → i < gap x → walk i x ≠ 1 ∧ excess i x ≤ 0 := by
  have h := hit hx
  refine ⟨?_, h.imp_right (carry hx (Nat.le_refl _)).2.2, h.resolve_left,
    fun _ _ lt => initial hx lt⟩
  by_cases e : gap x = 0
  · unfold landing at h
    rw [e, show excess 0 x = 0 from rfl, show walk 0 x = x from rfl] at h
    omega
  omega

theorem gap_pos {x : Nat} (h : x ≠ 1) : 0 < gap x := by
  have e : gap x = 0 + (2*pairs x+1) ∨ landing x = 1 ∨ excess (gap x) x = 1 :=
    (seek_spec x (2*pairs x+1) 0).2.1
  by_cases hz : gap x = 0
  · unfold landing at e
    rw [hz, show excess 0 x = 0 from rfl, show walk 0 x = x from rfl] at e
    omega
  omega

theorem reaches_iff (x : Nat) : Reaches landing x 1 ↔ Reaches T x 1 := by
  constructor
  · rintro ⟨t,h⟩
    induction t generalizing x with
    | zero => exact ⟨0,h⟩
    | succ t ih => exact Reaches.trans ⟨gap x,rfl⟩ (ih (x := landing x) h)
  · rintro ⟨t,h⟩
    induction t using Nat.strongRecOn generalizing x with
    | ind t ih =>
      by_cases e : x = 1
      · exact ⟨0,e⟩
      have pos := gap_pos e
      have le := gap_le (x := x) (i := t) (.inl h)
      have eq : walk (t-gap x) (landing x) = 1 := by
        unfold landing walk
        rw [← orbit_add, Nat.add_sub_of_le le]
        exact h
      obtain ⟨i,hi⟩ := ih (t-gap x) (by omega) (landing x) eq
      exact ⟨i+1,hi⟩

/-- Index zero represents the terminal state 1. -/
def step (n : Nat) := Nine.index (landing (Nine.point n))

theorem step_zero : step 0 = 0 := by decide

theorem point_step (n : Nat) : Nine.point (step n) = landing (Nine.point n) := by
  apply Nine.point_index
  by_cases e : n = 0
  · subst n; decide
  have h := Nine.point_eq (n := n) (by omega)
  exact (spec (x := Nine.point n) (by omega)).2.1

theorem point_orbit (n i : Nat) :
    Nine.point (orbit step i n) = orbit landing i (Nine.point n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [orbit,ih,point_step,orbit]

theorem step_reaches_iff (n : Nat) : Reaches step n 0 ↔ Reaches T (Nine.point n) 1 := by
  rw [← reaches_iff]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i,by rw [← point_orbit,e]; rfl⟩
  · rintro ⟨i,e⟩
    rw [← point_orbit] at e
    exact ⟨i,by rw [← Nine.index_point (orbit step i n),e]; rfl⟩

theorem step_conjecture_iff : (∀ n, Reaches step n 0) ↔ CollatzConjecture := by
  rw [← Nine.step_conjecture_iff]
  exact forall_congr' (fun n => (step_reaches_iff n).trans (Nine.step_reaches_iff n).symm)

end Collatz.Record
