import CollatzAnalysis.GridValues
import CollatzAnalysis.GridHits

/-!
# A short cycle must leave many witnesses

Let $M=2^{71}$. Suppose a shortcut cycle has minimum at least
$M$. If its length is below 332,185,122,221 or it has fewer
than 209,585,477,303 odd inputs, the earlier list leaves three
possible pairs of counts. The first pair and its double have
the same reduced ratio. The harder case here is the middle
pair, with 137,528,045,312 odd inputs. It has a much smaller
logarithmic gap per odd input.

We bound the number of **different odd values** below $16M$,
$32M$ and $64M$. The calculation covers all three pairs. In
particular, a lower bound on odd count from the literature is
unnecessary here.
-/

namespace CollatzAnalysis.Grid

open Finset Collatz FloorRank Gelfond

namespace Second

abbrev steps : ℕ := 217976794617
abbrev odds : ℕ := 137528045312
abbrev D : ℕ := 1112774251000

theorem cop : steps.Coprime odds := by decide +kernel

theorem gap : 1/(D:ℝ) < Lam steps odds :=
  logGap (by decide) (by decide) (by decide +kernel)

end Second

def margin (k B q D d : ℕ) : Bool :=
  decide ((B:ℚ)*(2^k-1) < 3*(↑(2^(71+k):ℕ):ℚ)/(D+d)-
    q/(2*(6931471803/10000000000:ℚ))-1/2)

def ok (k B : ℕ) : Bool :=
  margin k B First.odds First.D 1 && margin k B First.odds First.D 2 &&
  margin k B Second.odds Second.D 1

theorem count {x P k B : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (short : P<332185122221 ∨ oddCount P x<209585477303) (cert : ok k B) :
    B+1 ≤ #(values (2^(71+k)) P x) := by
  have size (i : ℕ) : 2^(71+k)≤2^k*walk i x := by
    rw [Nat.add_comm,Nat.pow_add]
    exact Nat.mul_le_mul_left _ (floor.trans (c.lower i))
  simp only [ok,margin,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨a,b⟩,e⟩ := cert
  rcases CyclePair.counts c (by omega) with ⟨rfl,o⟩|⟨rfl,o⟩|⟨rfl,o⟩|other
  · exact different (p:=First.steps) (q:=First.odds) (d:=1) (k:=k) (B:=B) (D:=First.D)
      (H:=2^(71+k)) (x:=x) c.loop o First.cop (by decide) (by decide)
      (by decide) (by decide) First.gap size a
  · exact different (p:=Second.steps) (q:=Second.odds) (d:=1) (k:=k) (B:=B) (D:=Second.D)
      (H:=2^(71+k)) (x:=x) c.loop o Second.cop (by decide) (by decide)
      (by decide) (by decide) Second.gap size e
  · exact different (p:=First.steps) (q:=First.odds) (d:=2) (k:=k) (B:=B) (D:=First.D)
      (H:=2^(71+k)) (x:=x) c.loop o First.cop (by decide) (by decide)
      (by decide) (by decide) First.gap size b
  · omega

theorem profile {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (short : P<332185122221 ∨ oddCount P x<209585477303) :
    176343254 ≤ #(values (2^75) P x) ∧ 3370832650 ≤ #(values (2^76) P x) ∧
    4892018076 ≤ #(values (2^77) P x) :=
  ⟨count (k:=4) (B:=176343253) c floor short (by decide +kernel),
   count (k:=5) (B:=3370832649) c floor short (by decide +kernel),
   count (k:=6) (B:=4892018075) c floor short (by decide +kernel)⟩

theorem witness {x P H y : ℕ} (c : MinCycle x P) (member : y ∈ values H P x) :
    x≤y ∧ y<H ∧ y%2=1 ∧ ¬ Reaches T y 1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp member
  obtain ⟨_,odd,small⟩ := mem_filter.mp hi
  refine ⟨c.lower i,small,odd,?_⟩
  rintro ⟨j,e⟩
  change walk j (walk i x)=1 at e
  have h := c.lower (i+j)
  rw [show walk (i+j) x=walk j (walk i x) from orbit_add T _ _ _,e] at h
  have a := c.big
  omega

/-!
## A verification may have holes

Assume convergence below $2^{71}$. In a further interval of
odd starts it suffices to cover all except a set of bounded
size. A short cycle would supply too many different exceptions.
This is an implication about a hypothetical verification. We
do not have this additional coverage.
-/

def Coverage (k B : ℕ) : Prop :=
  ∃ A : Finset ℕ, #A ≤ B ∧ ∀ y, 2^71≤y → y<2^(71+k) → y%2=1 → y ∉ A → Reaches T y 1

/-- Pass from a verified interval to a lap based at its minimum,
preserving both counts. -/
theorem at_start {x P M : ℕ} (big : 32<M) (verified : LapPeriod.Below M)
    (cycle : NontrivialCycle x) (pos : 0<P) (loop : walk P x=x) :
    ∃ y, MinCycle y P ∧ M≤y ∧ oddCount P y=oddCount P x := by
  obtain ⟨t,least⟩ := LapPeriod.minimum x
  obtain ⟨back,odd,_⟩ := Anchor.rotate loop t
  have floor : M≤walk t x := by
    apply Nat.le_of_not_gt
    intro low
    exact cycle.avoids_one (Reaches.trans ⟨t,rfl⟩ (verified _ (walk_pos cycle.1 t) low))
  have c : MinCycle (walk t x) P := ⟨big.trans_le floor,pos,back,fun i _ => least i⟩
  exact ⟨_,c,floor,odd⟩

theorem exceptions {x P M H : ℕ} {A : Finset ℕ} (c : MinCycle x P) (floor : M≤x)
    (test : ∀ y, M≤y → y<H → y%2=1 → y ∉ A → Reaches T y 1) :
    values H P x ⊆ A := by
  intro y hy
  obtain ⟨large,small,r,never⟩ := witness c hy
  by_contra other
  exact never (test y (floor.trans large) small r other)

theorem sparse {x P k B : ℕ} (verified : LapPeriod.Below (2^71))
    (covered : Coverage k B) (cert : ok k B) (cycle : NontrivialCycle x)
    (pos : 0<P) (loop : walk P x=x) :
    332185122221≤P ∧ 209585477303≤oddCount P x := by
  obtain ⟨y,c,floor,odd⟩ := at_start (by decide) verified cycle pos loop
  by_contra! bad
  have lo := count c floor (by omega) cert
  obtain ⟨A,size,test⟩ := covered
  have sub := exceptions c floor test
  have h := (card_le_card sub).trans size
  omega

theorem sparse75 {x P : ℕ} (base : LapPeriod.Below (2^71))
    (extra : Coverage 4 176343253) (cycle : NontrivialCycle x)
    (pos : 0<P) (loop : walk P x=x) :
    332185122221≤P ∧ 209585477303≤oddCount P x :=
  sparse base extra (by decide +kernel) cycle pos loop

end CollatzAnalysis.Grid
