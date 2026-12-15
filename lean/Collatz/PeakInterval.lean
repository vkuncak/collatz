import Collatz.TwoFallCover

/-!
# Two endpoints tell us every table size

Suppose a table of $N$ rows has just one visit to
its strict record $y$ through date $t$, from $x$ at
$t$. Suppose adding the next start $N$ gives a larger
entry at $t$. What happens for any table of $m$ rows?

* If $m\le x$, even the only visiting row has disappeared.
* If $x<m\le N$, the winner is still present and all
  the comparisons hold.
* If $m>N$, the larger rival is present.

Therefore exactly the same interval of table sizes
works for the maximum in column $t$ (`FallResidue.peakAt`),
the maximum through $t$ (`FallResidue.peakThrough`)
and the strict record at $t$ (`Multiplier.TableRecord`).
We can also read off the answer on a binary band if
the winning row belongs to it (`FallResidue.table_to_band`).
-/

namespace Collatz.FallResidue

open FirstRows WordGrowth Multiplier WordComparison BandRecord

variable {x t i j n v D N k y m : Nat}

def peakThrough (m t y : Nat) :=
  y∈seen T m t ∧ ∀ z∈seen T m t, z≤y

def peakAt (m t y : Nat) :=
  (∃ v<m, walk t v=y) ∧ ∀ v<m, walk t v≤y

theorem enlarge (l : m≤N) (a : y∈seen T m t) : y∈seen T N t := by
  obtain ⟨v,i,b,s,p⟩ := all_seen.mp a
  exact all_seen.mpr ⟨v,i,Nat.lt_of_lt_of_le b l,s,p⟩

theorem plateau (p : TableRecord N t y) (u : ∀ v<N, ∀ j≤t, walk j v=y → v=x ∧ j=t)
    (w : walk t x=y) (z : y<walk t N) (m : Nat) :
    (peakAt m t y ↔ x<m ∧ m≤N) ∧
    (peakThrough m t y ↔ x<m ∧ m≤N) ∧ (TableRecord m t y ↔ x<m ∧ m≤N) := by
  have a (b : peakThrough m t y) : x<m ∧ m≤N := by
    have e : m≤N := Nat.le_of_not_gt (fun c => Nat.not_lt_of_ge
      (b.2 _ (all_seen.mpr ⟨N,t,c,Nat.le_refl _,rfl⟩)) z)
    obtain ⟨v,j,h,l,s⟩ := all_seen.mp b.1
    exact ⟨(u v (Nat.lt_of_lt_of_le h e) j l s).1 ▸ h,e⟩
  have b (g : x<m ∧ m≤N) : TableRecord m t y :=
    ⟨all_seen.mpr ⟨x,t,g.1,Nat.le_refl _,w⟩,
      fun y e => p.2.1 y (enlarge g.2 e),
      fun i r y e => p.2.2 i r y (enlarge g.2 e)⟩
  have z' : peakAt m t y ↔ x<m ∧ m≤N := by
    constructor
    · rintro ⟨⟨v,hv,e⟩,z'⟩
      have h := Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (z' N h) z)
      exact ⟨(u v (Nat.lt_of_lt_of_le hv h) t (Nat.le_refl _) e).1 ▸ hv,h⟩
    exact fun g => ⟨⟨x,g.1,w⟩,fun v h =>
      (b g).2.1 _ (all_seen.mpr ⟨v,t,h,Nat.le_refl _,rfl⟩)⟩
  exact ⟨z',⟨a,fun g => ⟨(b g).1,(b g).2.1⟩⟩,⟨fun r => a ⟨r.1,r.2.1⟩,b⟩⟩

theorem table_to_band (hk : 0<k) (p : TableRecord (2^k) t y)
    (sx : bits k x) (w : walk t x=y) :
    runningMax k t=y ∧ M k t=y ∧ Fresh k t := by
  have l := (maximum hk t).2 _ sx
  have h := (running_spec hk t).2 t (Nat.le_refl _)
  have q := (maximum_iff hk t).mpr p.2.1
  rw [w] at l
  refine ⟨by omega,by omega,?_⟩
  intro i d
  obtain ⟨v,hv,e⟩ := (maximum hk i).1
  rw [e]
  exact Nat.lt_of_lt_of_le (p.2.2 i d _ (all_seen.mpr ⟨v,i,hv.2,Nat.le_refl _,rfl⟩)) l

end Collatz.FallResidue
