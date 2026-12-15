import CollatzAnalysis.WholeWeights

/-!
# A finite comparison where mismatches are predictable

A tree can reveal bits with varying probabilities. At each
node the decision whether the rival flips the bit is made
before the bit is revealed. The left branch sees zero.
A conditioning node divides retained probabilities by the
normalizer q. Failed paths are represented by closed leaves.
One can omit an entire independent block when no bits in it
are used. There is then no conditioning charge for that block.

This file checks the weighted bound for such a tree. Relating
the trees to the families of events in the infinite construction
is part of the written argument.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

inductive Trial where
  | stop (wins : Bool)
  | bit (p : ℝ) (flip : Bool) (zero one : Trial)
  | conditionOn (q : ℝ) (rest : Trial)

noncomputable def Trial.mass : Trial → ℝ
  | .stop wins => if wins then 1 else 0
  | .bit p _ u v => (1-p)*u.mass + p*v.mass
  | .conditionOn q u => u.mass/q

def Trial.valid (t ρ : ℝ) : Trial → Prop
  | .stop _ => True
  | .bit p f u v => 0≤p ∧ p≤1 ∧ (f=true → (1-p)*t+p/t≤ρ) ∧ u.valid t ρ ∧ v.valid t ρ
  | .conditionOn q u => 0<q ∧ u.valid t ρ

def Trial.paid (t ρ b : ℝ) : Trial → ℝ → Prop
  | .stop wins, w => wins=true → b≤w
  | .bit _ false u v, w => u.paid t ρ b w ∧ v.paid t ρ b w
  | .bit _ true u v, w => u.paid t ρ b (w*t/ρ) ∧ v.paid t ρ b (w/t/ρ)
  | .conditionOn q u, w => u.paid t ρ b (w*q)

theorem Trial.bound {t ρ : ℝ} (T : Trial) (a : 0<t) (c : 0<ρ) (v : T.valid t ρ)
    {b w : ℝ} (h : 0≤w) (p : T.paid t ρ b w) : b*T.mass≤w := by
  induction T generalizing w with
  | stop wins =>
    cases wins <;> simp [paid,mass] at p ⊢
    · exact h
    exact p
  | conditionOn q u ih =>
    obtain ⟨d,r⟩ := v
    rw [mass,← mul_div_assoc,div_le_iff₀ d]
    exact ih r (mul_nonneg h d.le) p
  | bit x f u r ihu ihr =>
    obtain ⟨l,m,g,gu,gr⟩ := v
    have i := sub_nonneg.mpr m
    rw [mass]
    cases f with
    | false =>
      have ju := mul_le_mul_of_nonneg_left (ihu gu h p.1) i
      have jr := mul_le_mul_of_nonneg_left (ihr gr h p.2) l
      linarith only [ju,jr]
    | true =>
      have ju := mul_le_mul_of_nonneg_left (ihu gu (w:=w*t/ρ) (by positivity) p.1) i
      have jr := mul_le_mul_of_nonneg_left (ihr gr (w:=w/t/ρ) (by positivity) p.2) l
      have z := mul_le_mul_of_nonneg_left ((div_le_one c).mpr (g rfl)) h
      calc
        _ ≤ (1-x)*(w*t/ρ) + x*(w/t/ρ) := by linarith only [ju,jr]
        _ = w*(((1-x)*t+x/t)/ρ) := by ring
        _ ≤ w := by simpa only [mul_one] using z

theorem Trial.tail {t ρ b : ℝ} (T : Trial) (a : 0<t) (c : 0<ρ) (v : T.valid t ρ)
    (l : 0<b) (p : T.paid t ρ b 1) : T.mass≤1/b := by
  rw [le_div_iff₀' l]
  exact T.bound a c v zero_le_one p

theorem raw_coin {p : ℝ} (l : 63/100≤p) :
    (1-p)*(4/3)+p/(4/3)≤97/100 := by linarith

theorem block_coin {p : ℝ} (l : 55/100≤p) :
    (1-p)*(11/10)+p/(11/10)≤199/200 := by linarith

/-!
The first condition below absorbs the count of initial offsets
in the transition calculation. The second absorbs the conditioning
cost when at least one mismatch occurs per ten
revealed blocks on average. Written as a comparison of powers it
says that even ten charges cost less than a single mismatch saves.
-/

theorem mismatch_prices :
    3*(97/100:ℝ)^100 < 1 ∧
    (199/200:ℝ)<(999999/1000000:ℝ)^10 := by norm_num

theorem tilt_prices {p : ℝ} (a : 63/100≤p) (b : p≤64/100) :
    let u := p+1/10000
    2*(1-u)*((u/(1-u))/(p/(1-p)))^100 < 4/5 := by
  dsimp
  let u := p+1/10000
  have l : 0<p := by linarith
  have v : 0<u := by unfold u; positivity
  have g : 35/100<1-u := by unfold u; linarith
  have h : 0<1-u := by linarith
  have t : 0<1-p := by linarith
  have f : (u/(1-u))/(p/(1-p)) ≤ 2001/2000 := by
    field_simp
    have k : 1/5≤p*(1-u) := by nlinarith
    unfold u at *
    linarith
  have w : 1-u≤37/100 := by unfold u; linarith
  change 2*(1-u)*((u/(1-u))/(p/(1-p)))^100 < _
  calc
    _ ≤ 2*(37/100:ℝ)*(2001/2000)^100 := by gcongr
    _ < _ := by norm_num

end CollatzAnalysis.Survival
