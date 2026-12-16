import CollatzAnalysis.PowerSeparation
import Collatz.StreamCountWords

/-!
# Symmetry of time and rank for actual integer heights

The verified gap removes the premise of the elementary proofs.
The sampling convention is one block of full length with any
odd stride. We can restrict to any set of total rise counts.
-/

namespace CollatzAnalysis.StreamOrder

open Collatz Collatz.OrderWalk Collatz.WordComparison

variable {k i j t x N p q a c : ℕ}

theorem order (big : 2^k≤x) (l : i+t≤k) (pos : 0<t) :
    (walk i x<walk (i+t) x ↔ 2^t<3^oddCount t (walk i x)) ∧
    (walk (i+t) x<walk i x ↔ 3^oddCount t (walk i x)<2^t) :=
  OrderWalk.order power_gap big l pos

theorem no_equal (big : 2^k≤x) (l : i+t≤k) (pos : 0<t) :
    walk i x≠walk (i+t) x :=
  OrderWalk.no_equal power_gap big l pos

theorem by_score (big : 2^k≤x) (l : i+t≤k) (pos : 0<t) (price : Separates p q k) :
    walk i x<walk (i+t) x ↔ score p q x i<score p q x (i+t) :=
  OrderWalk.by_score power_gap big l pos price

theorem paired (pos : 0<N) (l : i≤k) (small : x<2^k) :
    let X := x+2^k*N
    let j := rank k X i
    let y := partner k i x
    j≤k ∧ y<2^k ∧ rank k (y+2^k*N) j=i ∧
      oddCount k (y+2^k*N)=oddCount k X ∧ partner k j y=x :=
  OrderWalk.paired power_gap pos l small

theorem symmetry (pos : 0<N) (l : i≤k) (r : j≤k) (keep : ℕ → Bool) :
    number N k i j keep=number N k j i keep :=
  OrderWalk.symmetry power_gap pos l r keep

theorem all_strides (odd : a%2=1) (big : 2^k≤c)
    (u : i≤k) (v : j≤k) (keep : ℕ → Bool) :
    survey a c k i j keep=survey a c k j i keep :=
  OrderWalk.all_strides power_gap odd big u v keep

theorem peak_count (pos : 0<N) (i n : ℕ) :
    number N (i+n) i 0 (fun _ => true)=positivePaths i*negativeAll n :=
  OrderWalk.peak_count power_gap pos i n

theorem occupation (pos : 0<N) (i n : ℕ) :
    number N (i+n) 0 i (fun _ => true)=positivePaths i*negativeAll n :=
  OrderWalk.occupation power_gap pos i n

end CollatzAnalysis.StreamOrder
