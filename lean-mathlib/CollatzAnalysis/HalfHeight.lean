import CollatzAnalysis.MeanHeight

/-!
# Almost all the values carry half the sum

For $0\le x<256^n$ and $0\le i\le8n$ collect each value
$T^i(x)$ once. Split at the integer $432^n$. The part below
the split has asymptotic proportion one by count, one half
by sum. The exact exponential rate of the complementary
count uses the same $K$ as the inverse profile.
-/

namespace CollatzAnalysis.Table

open Real Finset Filter Topology Visits

def sample (n : ℕ) := destinations (256^n) (8*n)

def small (n : ℕ) := (sample n).filter (fun y => y < 432^n)

def large (n : ℕ) := (sample n).filter (fun y => 432^n ≤ y)

theorem eight_top : Tendsto (fun n : ℕ => 8*n) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n => by dsimp; omega) tendsto_id

theorem eight_start (n : ℕ) : (2:ℕ)^(8*n) = 256^n := by rw [pow_mul]; norm_num

theorem eight_exp (n : ℕ) : exp (speed/2*(8*n:ℕ)) = (27:ℝ)^n/16^n := by
  rw [show speed/2*(8*n:ℕ) = speed*(4*n:ℕ) by push_cast; ring,central_exp]

theorem eight_cut (n : ℕ) :
    (↑(256^n:ℕ):ℝ)*exp (speed/2*(8*n:ℕ)) = 432^n := by
  rw [eight_exp]
  push_cast
  rw [← mul_div_assoc,← mul_pow,← div_pow]
  norm_num

theorem eight_count (n : ℕ) :
    count (256^n) (8*n) (exp (speed/2*(8*n:ℕ))) = (large n).card := by
  unfold count large sample
  congr 2
  ext y
  rw [eight_cut]
  norm_cast

theorem eight_sum (n : ℕ) :
    lowerSum (256^n) (8*n) (speed/2*(8*n:ℕ)) = ∑ y ∈ small n, (y:ℝ) := by
  unfold small sample lowerSum
  rw [sum_filter]
  apply sum_congr rfl
  intro y _
  rw [eight_cut]
  norm_cast

theorem large_rare :
    Tendsto (fun n => ((large n).card:ℝ)/(sample n).card) atTop (𝓝 0) := by
  have p := speed_pos
  apply ((dyadic.few (b:=speed/2) (by positivity)).comp eight_top).congr
  intro n
  simp only [Function.comp_apply,eight_start,eight_count,sample]

theorem sample_nonempty (n : ℕ) : 0 < (sample n).card := by
  rw [sample,count_one]
  positivity

theorem small_many :
    Tendsto (fun n => ((small n).card:ℝ)/(sample n).card) atTop (𝓝 1) := by
  have k := large_rare.const_sub 1
  rw [sub_zero] at k
  apply k.congr
  intro n
  have c := card_filter_add_card_filter_not (s:=sample n) (fun y => y<432^n)
  simp only [not_lt] at c
  change (small n).card+(large n).card=(sample n).card at c
  have e : ((small n).card:ℝ)+(large n).card=(sample n).card := by exact_mod_cast c
  have p := sample_nonempty n
  field_simp
  linarith

theorem small_half :
    Tendsto (fun n => (∑ y ∈ small n, (y:ℝ))/(∑ y ∈ sample n, (y:ℝ))) atTop (𝓝 (1/2)) := by
  apply (half_height.comp eight_top).congr
  intro n
  simp only [Function.comp_apply,eight_start,eight_sum,heightSum,Nat.cast_sum,sample]

theorem half_the_sum :
    Tendsto (fun n => ((small n).card:ℝ)/(sample n).card) atTop (𝓝 1) ∧
    Tendsto (fun n => (∑ y ∈ small n, (y:ℝ))/∑ y ∈ sample n, (y:ℝ)) atTop (𝓝 (1/2)) :=
  ⟨small_many,small_half⟩

theorem large_count {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun n => (large n).card * ((27:ℝ)/4096)^n) atTop (𝓝 K) := by
  have p := speed_pos
  have a := scaled_below dyadic l (show 0<speed/2 by positivity) (by linarith)
  apply (a.comp eight_top).congr
  intro n
  simp only [Function.comp_apply,scaledCount,eight_start,eight_count]
  rw [eight_exp]
  push_cast
  rw [show (4096:ℝ) = 16*256 by norm_num,div_pow,mul_pow]
  ring

end CollatzAnalysis.Table
