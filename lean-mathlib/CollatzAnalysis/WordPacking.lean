import CollatzAnalysis.FiniteLaw
import Collatz.WinnerWord

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier

/-!
# Weight of a family of surviving words

Give each rise probability $z/(1+z)$ and each fall
probability $1/(1+z)$. This is the word distribution
`Mixing.draw`. The real score of a prefix is the base
two logarithm of its multiplier. In a split of a ballot
word into a prefix and an ending represented by a live
rival, only $g$ falls disappear from the two counts.

We count a whole family at once. Keep ballot words
with bounded additive correction and with terminal score
in a prescribed set. The result bounds their weight by
a sum of products. Each product has a prefix factor, a
surviving rival factor and the price of $g$ missing falls.
-/

def score (w : Word) := (ones w:ℝ) * kappa - w.length

def wt (z : ℝ) (w : Word) := z^ones w / (1+z)^w.length

def pool (P : Word → Prop) (n : ℕ) := (words n).filter P

def mass (z : ℝ) (P : Word → Prop) (n : ℕ) := ∑ w ∈ pool P n, wt z w

def budget (K : ℕ) (P : ℝ → Prop) (w : Word) :=
  Ballot w ∧ C w < K*3^ones w ∧ P (score w)

def front (g : ℕ) (w : Word) := Ballot w ∧ score w ≤ g

def back (Q : ℝ → Prop) (w : Word) := Live w ∧ Q (score w)

theorem mem_pool {P : Word → Prop} {w : Word} {n : ℕ} :
    w ∈ pool P n ↔ w.length=n ∧ P w := by
  simp only [pool,mem_filter,mem_words]

theorem wt_nonneg {z : ℝ} (hz : 0<z) (w : Word) : 0 ≤ wt z w := by
  unfold wt
  positivity

theorem mass_nonneg {z : ℝ} (hz : 0<z) (P : Word → Prop) (n : ℕ) :
    0≤mass z P n := sum_nonneg fun w _ => wt_nonneg hz w

theorem score_nonneg {w : Word} (b : Ballot w) : 0≤score w := by
  have a := lg_le (Nat.two_pow_pos _) b.bound
  rw [lg_pow,lg_pow,lg_two,mul_one] at a
  exact sub_nonneg.mpr a

theorem score_split {p u v : Word} {g : ℕ} (b : Split p u v g) :
    score p≤g ∧ score (p++u)≤score v ∧ score v≤score (p++u)+g := by
  have c := score_nonneg b.1
  obtain ⟨_,_,r,_,l,d⟩ := b
  have a := lg_le (Nat.pow_pos (by decide : 0<3)) d
  rw [lg_mul (by positivity) (by positivity),lg_pow,lg_pow,lg_pow,lg_two,
    mul_one,mul_one] at a
  unfold score kappa at *
  rw [ones_append,r,List.length_append,l]
  push_cast
  constructor
  · linarith
  constructor <;> linarith

theorem wt_split {z : ℝ} {p u v : Word} {g : ℕ} (b : Split p u v g) :
    wt z (p++u)=wt z p * wt z v * (1/(1+z))^g := by
  obtain ⟨_,_,r,_,l,_⟩ := b
  simp only [wt,ones_append,List.length_append,r,l,pow_add,div_pow,
    one_pow,div_mul_div_comm,mul_one,mul_assoc]

/-- Assign each object a distinct code that can pay its weight. -/
theorem charging {A B : Type} (S : Finset A) (T : Finset B)
    (f : A → ℝ) (j : B → ℝ) (R : A → B → Prop)
    (pay : ∀ b ∈ T, 0 ≤ j b)
    (exists_code : ∀ a ∈ S, ∃ b ∈ T, R a b ∧ f a = j b)
    (inj : ∀ {a a' b}, R a b → R a' b → a=a') :
    (∑ a ∈ S, f a) ≤ ∑ b ∈ T, j b := by
  classical
  have pick (a : S) : ∃ b ∈ T, R a.val b ∧ f a.val=j b := exists_code a a.property
  choose code prop using pick
  have sub : S.attach.image code ⊆ T := by
    intro i h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact (prop a).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun b h _ => pay b h))
  have c : Function.Injective code := by
    intro a d h
    exact Subtype.ext (inj (prop a).2.1 (by rw [h]; exact (prop d).2.1))
  rw [sum_image c.injOn,← sum_attach S f]
  exact sum_le_sum fun a _ => (prop a).2.2.le

abbrev Slip := Σ _ : ℕ, Σ _ : ℕ, Word × Word × ℕ

def slips (K n : ℕ) (Q : ℕ → ℝ → Prop) : Finset Slip :=
  (range (n+1)).sigma fun g =>
    (range (n-g+1)).sigma fun m =>
      pool (front g) m ×ˢ (pool (back (Q g)) (n-g-m) ×ˢ range (K*2^g))

def records (w : Word) : Slip → Prop
  | ⟨g,_,p,v,j⟩ => ∃ u, w=p++u ∧ Split p u v g ∧ tag u=j

def fee (z : ℝ) : Slip → ℝ
  | ⟨g,_,p,v,_⟩ => wt z p * wt z v * (1/(1+z))^g

theorem decode {r : Slip} {w w' : Word} (a : records w r) (b : records w' r) : w=w' := by
  obtain ⟨g,m,p,v,j⟩ := r
  obtain ⟨u,rfl,a,e⟩ := a
  obtain ⟨u',rfl,b,f⟩ := b
  rw [a.identify b (e.trans f.symm)]

theorem enough_slips {K n : ℕ} {P : ℝ → Prop} {Q : ℕ → ℝ → Prop} (z : ℝ)
    (a : ∀ {g : ℕ} {x y : ℝ}, P x → x≤y → y≤x+g → Q g y)
    (w : Word) (h : w ∈ pool (budget K P) n) :
    ∃ r ∈ slips K n Q, records w r ∧ wt z w=fee z r := by
  obtain ⟨l,b,c,d⟩ := mem_pool.mp h
  obtain ⟨p,u,v,g,rfl,x⟩ := selected_split b
  obtain ⟨e,f,j⟩ := score_split x
  refine ⟨⟨g,p.length,p,v,tag u⟩,?_,⟨u,rfl,x,rfl⟩,wt_split x⟩
  have i := x.tag_lt c
  obtain ⟨s,t,_,_,q,_⟩ := x
  rw [List.length_append,q] at l
  simp only [slips,mem_sigma,mem_range,mem_product,mem_pool]
  exact ⟨by omega,by omega,⟨trivial,s,e⟩,⟨by omega,t,a d f j⟩,i⟩

theorem total_fee (K n : ℕ) (Q : ℕ → ℝ → Prop) (z : ℝ) :
    (∑ r ∈ slips K n Q, fee z r) =
      ∑ g ∈ range (n+1), ∑ m ∈ range (n-g+1),
        K*(2/(1+z))^g * mass z (front g) m * mass z (back (Q g)) (n-g-m) := by
  rw [slips,sum_sigma]
  apply sum_congr rfl
  intro g _
  rw [sum_sigma]
  apply sum_congr rfl
  intro m _
  rw [sum_product,mass,mass]
  conv => rhs;lhs;rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [fee,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow]
  ring

theorem packing {K n : ℕ} {P : ℝ → Prop} {Q : ℕ → ℝ → Prop} {z : ℝ} (hz : 0<z)
    (a : ∀ {g : ℕ} {x y : ℝ}, P x → x≤y → y≤x+g → Q g y) :
    mass z (budget K P) n ≤
      ∑ g ∈ range (n+1), ∑ m ∈ range (n-g+1),
        K*(2/(1+z))^g * mass z (front g) m * mass z (back (Q g)) (n-g-m) := by
  rw [← total_fee]
  apply charging _ _ (wt z) (fee z) records _ (enough_slips z a) decode
  rintro ⟨g,m,p,v,j⟩ _
  exact mul_nonneg (mul_nonneg (wt_nonneg hz p) (wt_nonneg hz v)) (by positivity)

theorem packing_interval (K n : ℕ) (u v : ℝ) {z : ℝ} (hz : 0<z) :
    mass z (budget K (fun x => u≤x ∧ x≤v)) n ≤
      ∑ g ∈ range (n+1), ∑ m ∈ range (n-g+1),
        K*(2/(1+z))^g * mass z (front g) m *
        mass z (back (fun y => u≤y ∧ y≤v+g)) (n-g-m) := by
  apply packing (Q:=fun g y => u≤y ∧ y≤v+g) hz
  intro g x y h f l
  exact ⟨h.1.trans f,l.trans (add_le_add_left h.2 _)⟩

end

end CollatzAnalysis.Survival
