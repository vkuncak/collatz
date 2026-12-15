import Collatz.RivalRows

/-!
# Searching without knowing the height

The usual case $D=N$ needs $2b\le N$ and
$8(b-1)\le N$. First filter the possible rivals
by $v<N$ and $3v+1\ge2N$ (`Multiplier.watch`).
For each, test only the relevant dates among the
last $3b$ (`Multiplier.checkLag`). For ties at the
same fall count, [the list from Chapter 43](Chapter43.html)
has at most $\lceil b/8\rceil$ rows by `Multiplier.try_budget`.

That last list also supplies **every possible
winner**. We can try the height of each as the
proposed $y$. The resulting decision procedure
(`Multiplier.foundRecord`) uses at most
$k^{b-1}+\lceil b/8\rceil$ distinct starting rows.
This is polynomial in bit length for fixed $b$.
The count refers to distinct paths. The simple
Lean decision procedure may recompute entries.
The proof (`Multiplier.find_record`) makes no
claim that $b$ stays small as $t$ grows.
-/

namespace Collatz.Multiplier
open FirstRows WordGrowth

variable {N x v t i a b y z k L : Nat}

def watch (N k b : Nat) :=
  (lowRows (k-1) b).filter fun x => decide (x<N ∧ 2*N≤3*x+1)

def checkLag (N k t b y : Nat) :=
  ∀ v ∈ watch N k b, ∀ j<3*b, let i := t-j
                              k+2≤i → falls i v<b → t<i+3*(b-falls i v) → walk i v<y

def checkEdge (N t b y : Nat) :=
  ∀ j<tries N ((b+1)/2), let v := tryRow N j
                         falls t v=b → walk t v ≤ y

def rowTest (N k t b y : Nat) :=
  k+2≤t ∧ 3^k≤y ∧ 3^(t-b)*N≤2^t*y ∧ checkLag N k t b y ∧ checkEdge N t b y

instance (N k t b y : Nat) : Decidable (rowTest N k t b y) := by
  unfold rowTest checkLag checkEdge
  infer_instance

theorem watch_size (p : 0<k) (N b : Nat) : (watch N k (b+1)).length≤k^b := by
  have r := low_size (k-1) b
  rw [Nat.sub_add_cancel p] at r
  exact Nat.le_trans (List.length_filter_le ..) r

theorem check_lag (h : N<2^(k+1)) : checkLag N k t b y ↔ lagRivals N k t b y := by
  constructor
  · intro u v e a c i r l q m
    have g := falls_add (k-1+2) (i-(k-1+2)) v
    rw [Nat.add_sub_of_le (by omega)] at g
    have p : v<2^(k-1+2) := Nat.lt_of_lt_of_le (Nat.lt_trans e h)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have w : v ∈ watch N k b := List.mem_filter.mpr
      ⟨(low_rows ..).mpr ⟨p,a,by omega⟩,decide_eq_true ⟨e,c⟩⟩
    have z := u v w (t-i) (by omega)
    dsimp only at z
    rw [show t-(t-i)=i by omega] at z
    exact z r q m
  intro u v e j _
  obtain ⟨w,c⟩ := List.mem_filter.mp e
  obtain ⟨p,d⟩ := of_decide_eq_true c
  exact fun r f m => u v p ((low_rows ..).mp w).2.1 d (t-j) r (by omega) f m

theorem check_edge : checkEdge N t b y ↔ edgeRivals N N t b y := by
  constructor
  · intro u v e a c w f
    obtain ⟨j,p,rfl⟩ := (tries_iff N ((b+1)/2) v).mpr ⟨e,a,by omega,c⟩
    exact u j p f
  intro u j l
  obtain ⟨e,a,w,c⟩ := (tries_iff N ((b+1)/2) _).mp ⟨j,l,rfl⟩
  exact u _ e a c (by omega)

theorem row_test (l : 2^k≤N) (h : N<2^(k+1))
    (d : 2*b≤N) (m : 8*(b-1)≤N) (e : x<N) (c : falls t x=b) (pos : 0<b) :
    TableRecord N t (walk t x) ∧ ¬Predicted N t (walk t x) ↔
    rowTest N k t b (walk t x) := by
  rw [test_rivals l h (Nat.le_refl _) (by omega) (by omega) e c pos,
    rowTest, check_lag h, check_edge]
  rfl

def foundRecord (N k t b : Nat) :=
  ∃ j<tries N ((b+1)/2), let v := tryRow N j
                         falls t v=b ∧ rowTest N k t b (walk t v)

instance (N k t b : Nat) : Decidable (foundRecord N k t b) := by
  unfold foundRecord
  infer_instance

theorem find_record (l : 2^k≤N) (h : N<2^(k+1)) (d : 2*b≤N) (m : 8*(b-1)≤N)
    (pos : 0<b) :
    foundRecord N k t b ↔
      ∃ x<N, falls t x=b ∧ TableRecord N t (walk t x) ∧ ¬Predicted N t (walk t x) := by
  constructor
  · rintro ⟨j,q,f,r⟩
    have e := ((tries_iff N ((b+1)/2) _).mp ⟨j,q,rfl⟩).1
    exact ⟨_,e,f,(row_test l h d m e f pos).mpr r⟩
  rintro ⟨x,e,f,p,w⟩
  obtain ⟨a,c,r⟩ := outside_miss p.early.stays e (Nat.le_refl _) w
  obtain ⟨j,g,rfl⟩ := (tries_iff N ((b+1)/2) x).mpr ⟨e,c,by omega,r⟩
  exact ⟨j,g,f,(row_test l h d m e f pos).mp ⟨p,w⟩⟩

end Collatz.Multiplier
