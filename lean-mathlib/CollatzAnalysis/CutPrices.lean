import CollatzAnalysis.BasicAccount

/-!
# Turning small counts into an upper bound on the correction

Put $M=2^{71}$. Divide the recorded values into five ranges, at
$11.25M,90M,2880M,92160M$. For a cut in each successive range
the scaled payment $10^6 M\cdot 2/(w-1)$ is at most
$$
   2001000,\quad178000,\quad22300,\quad700,\quad22.
$$
Charge every entry 22, then add the differences at each
threshold it falls below. Summation only needs the four counts.
In particular if these counts are at most $b,b+1,b+2,b+3$ and
there are at most 97 entries, the sum is at most
$203068+2000978b$.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger Gelfond

set_option maxRecDepth 4000

def threshold : ℕ → ℕ
  | 0 => 45*2^69
  | 1 => 45*2^72
  | 2 => 45*2^77
  | 3 => 45*2^82
  | _ => 2^90

def toll (e : Entry) : ℕ :=
  22 + 678*(if e.value<threshold 3 then 1 else 0)
    + 21600*(if e.value<threshold 2 then 1 else 0)
    + 155700*(if e.value<threshold 1 then 1 else 0)
    + 1823000*(if e.value<threshold 0 then 1 else 0)

theorem toll_bound {e : Entry} (big : 2^71≤e.value) :
    2001000*2^71 ≤ toll e*e.value := by
  simp only [toll,threshold]
  split <;> split <;> split <;> split <;> norm_num <;> omega

theorem single_price {e : Entry} (big : 2^71≤e.value) :
    payment e * (1000000*2^71) ≤ (toll e:ℝ) := by
  have h := payment_bound (e:=e) (by omega)
  have b : (2001000:ℝ)*2^71 ≤ toll e*(e.value:ℝ) := by exact_mod_cast toll_bound big
  have pos : (0:ℝ)<e.value := by exact_mod_cast (show 0<e.value by omega)
  apply le_of_mul_le_mul_right _ pos
  linarith only [h,b]

theorem total_toll (r : List Entry) :
    (r.map toll).sum = 22*r.length + 678*below (threshold 3) r
      + 21600*below (threshold 2) r + 155700*below (threshold 1) r
      + 1823000*below (threshold 0) r := by
  induction r with
  | nil => simp [below]
  | cons e r ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,below_cons,toll]
    omega

theorem all_prices {r : List Entry} (big : ∀ e ∈ r, 2^71≤e.value) :
    (r.map payment).sum * (1000000*2^71) ≤ ((r.map toll).sum:ℝ) := by
  induction r with
  | nil => simp
  | cons e r ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (single_price (big e List.mem_cons_self))
      (ih (fun b h => big b (List.mem_cons_of_mem _ h)))

theorem Account.price_limit {P O J b : ℕ} {r : List Entry} (a : Account P O J r)
    (few : J≤97) (rare : ∀ i : ℕ, i<4 → below (threshold i) r≤b+i) :
    Lam P O*(1000000*2^71) < 203068 + 2000978*(b:ℝ) := by
  have h := all_prices (r:=r) (fun e m => (a.good e m).1)
  have y := (mul_lt_mul_of_pos_right a.price (by norm_num : (0:ℝ)<1000000*2^71)).trans_le h
  have v : (r.map toll).sum ≤ 203068+2000978*b := by
    rw [total_toll,a.size]
    have b0 := rare 0 (by decide)
    have b1 := rare 1 (by decide)
    have b2 := rare 2 (by decide)
    have b3 := rare 3 (by decide)
    omega
  exact y.trans_le (by exact_mod_cast v)

end CollatzAnalysis.Lap
