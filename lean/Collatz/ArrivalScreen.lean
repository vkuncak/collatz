import Collatz.FiveSources
import Collatz.Lift

/-!
# What can the extra steps tell us?

Keep the balance and endpoint fixed (`Padded.Meets`). Both starts are in
$S=20+27\mathbb N$. Now also count the visits to $S$ at times $1$ through
the end (`VisitPieces.arrivals`). Can a second start match that count?

Suppose a rival takes $2e$ extra steps. Cut them off the **front**.
This leaves two paths of the same length. How much information
about the remaining competition can we get by reading just those
$2e$ steps? We will use reduction modulo powers of both two and
three. The first fixes the word. The second will determine the
only possible state (`Spread.State`).
-/

namespace Collatz.VisitPieces

theorem arrivals_last (t x : Nat) :
    arrivals (t+1) x = arrivals t x + if (walk (t+1) x)%27=20 then 1 else 0 := by
  rw [arrivals_add]
  have eq : walk (t+1) x = T (walk t x) := orbit_succ _ _ _
  rw [eq,arrivals,arrivals,arriving,Nat.add_zero]

theorem positive_arrivals {t x : Nat} (pos : 0<t) (last : InS (walk t x)) :
    0 < arrivals t x := by
  cases t with
  | zero => omega
  | succ t =>
    unfold InS at last
    rw [arrivals_last,ite_eq_left last]
    omega

/-- A lift preserving the first $t$ parities and the initial residue modulo 27
preserves every visit up to that time. -/
theorem arrivals_lift (t x k : Nat) :
    arrivals t (x+2^t*(27*k)) = arrivals t x := by
  suffices ∀ u, u≤t → arrivals u (x+2^t*(27*k)) = arrivals u x from this t (Nat.le_refl _)
  intro u
  induction u with
  | zero => intros; rfl
  | succ u ih =>
    intro l
    rw [arrivals_last,arrivals_last,ih (by omega),walk_lift_section x t k _ l]
    rw [Nat.add_mul_mod_self_left]

end Collatz.VisitPieces

namespace Collatz.Spread

open VisitPieces Padded

/-!
## Reading a prefix at the small representative

Write $y=27i+20$. All indices $i$ with the same low $2e$ bits
give the same rise count $h$ in the prefix, and the same visits.
If $h=e$, the remaining paths have equal rise counts. Under our
spacing condition (`Spread.Spaced`) this makes the rival reach $x$
after the prefix. This would add a visit.

So put $h=e+r$ with $r>0$. At the cut, the value $z$ must satisfy
$$
 z+2^r=3^r(x+1)+a.
$$
Because $x+1\equiv21\bmod27$, we recover $a$ by taking the
remainder of $z+2^r+6\cdot3^r$ modulo $27\cdot3^r$. Indeed
the bound on $a$ is smaller than this modulus. Increasing $i$ by
$2^{2e}$ adds $27\cdot3^h$ to $z$, which leaves that remainder alone.
-/

/-- Read a rival prefix at section index $v$. Keep the required state
if it loses at least one rise in the suffix, obeys the size bound and
is outside the finite set of impossible states. -/
def screen (e v : Nat) : Option State :=
  let h := oddCount (2*e) (point v)
  if h≤e then none else
  let r := h-e
  let z := walk (2*e) (point v)
  let s : State := ⟨r,(z+2^r+6*3^r)%(27*3^r)⟩
  if s.Valid ∧ s ∉ excluded then some s else none

/-!
## Six, eight and ten extra steps

The finite test (`Spread.screen`) leaves no candidates for six or
eight extra steps. For ten it leaves just indices 841 and 209
modulo 1024. The check uses kernel reduction. We still have to show
that the test applies to **all** possible indices.
-/

private theorem six : ∀ v : Fin 64, screen 3 v.val = none := by decide +kernel
private theorem eight : ∀ v : Fin 256, screen 4 v.val = none := by decide +kernel

set_option maxRecDepth 8192 in
private theorem ten : ∀ v : Fin 1024, screen 5 v.val =
    (if v.val=841 then some ⟨1,1⟩ else if v.val=209 then some ⟨2,5⟩ else none) := by
  decide +kernel

theorem offset_mod {r a x z : Nat} (mem : InS x) (v : State.Valid ⟨r,a⟩)
    (eq : z+2^r=3^r*(x+1)+a) : (z+2^r+6*3^r)%(27*3^r)=a := by
  have small : a<27*3^r := by
    have b : a+1<4*3^r+2^r := v.1
    have c : 2^r≤3^r := Nat.pow_le_pow_left (by decide) _
    omega
  obtain ⟨i,rfl⟩ : ∃ i, point i=x := ⟨_,point_index mem⟩
  have form : z+2^r+6*3^r = a+27*3^r*(i+1) := by
    rw [eq]
    unfold point
    rw [Nat.add_assoc  _ 20 1,Nat.mul_add _ (27*i),Nat.mul_add (27*3^r),
        Nat.mul_one,Nat.mul_left_comm (3^r) 27 i,← Nat.mul_assoc 27,Nat.mul_comm (3^r) (20+1)]
    omega
  rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

/-- Split a section index into its low bits $v$ and a quotient $k$. -/
theorem point_lift (n v k : Nat) :
    point (v+2^n*k)=point v+2^n*(27*k) := by
  unfold point
  rw [Nat.mul_add,Nat.mul_left_comm 27 (2^n)]
  omega

theorem screen_of {x t e v k r a : Nat} (p : Spaced t x) (mem : InS x) (pr : 0<r)
    (h : oddCount (2*e) (point (v+2^(2*e)*k))=e+r)
    (fits : State.Fits ⟨r,a⟩ t x (walk (2*e) (point (v+2^(2*e)*k)))) :
    screen e v=some ⟨r,a⟩ := by
  have va := State.valid p fits
  have ok : (⟨r,a⟩ : State) ∉ excluded :=
    fun bad => State.reject excludes bad p fits
  have eq : walk (2*e) (point (v+2^(2*e)*k))+2^r=3^r*(x+1)+a := fits.2.2
  rw [point_lift,(walk_lift _ _ _).2] at h
  rw [point_lift,(walk_lift _ _ _).1,h,Nat.add_comm e,Nat.pow_add] at eq
  have mod := offset_mod mem va eq
  have change :
      walk (2*e) (point v)+3^r*3^e*(27*k)+2^r+6*3^r =
      (walk (2*e) (point v)+2^r+6*3^r)+(27*3^r)*(3^e*k) := by ac_rfl
  rw [change,Nat.add_mul_mod_self_left] at mod
  simp only [screen,h,show ¬ e+r≤e by omega,↓reduceIte,Nat.add_sub_cancel_left,mod]
  exact ite_eq_left ⟨va,ok⟩

theorem screen_cases {e v r a : Nat} (lo : 3≤e) (hi : e≤5) (small : v<2^(2*e))
    (h : screen e v = some ⟨r,a⟩) :
    e=5 ∧ ((v=841 ∧ r=1 ∧ a=1) ∨ (v=209 ∧ r=2 ∧ a=5)) := by
  rcases (show e=3 ∨ e=4 ∨ e=5 by omega) with rfl|rfl|rfl
  · exact nomatch (six ⟨v,small⟩).symm.trans h
  · exact nomatch (eight ⟨v,small⟩).symm.trans h
  have c : screen 5 v =
      (if v=841 then some ⟨1,1⟩ else if v=209 then some ⟨2,5⟩ else none) :=
    ten ⟨v,small⟩
  have g := c.symm.trans h
  clear h c
  split at g
  · rename_i hv
    cases g
    exact ⟨rfl,.inl ⟨hv,rfl,rfl⟩⟩
  split at g
  · rename_i hv
    cases g
    exact ⟨rfl,.inr ⟨hv,rfl,rfl⟩⟩
  exact nomatch g

/-!
## Which pairs remain?

Say the two paths match if the starts lie in $S$ and the paths
agree on endpoint, balance and number of visits (`Spread.ArrivalMatch`).
We do not require the endpoint itself to lie in $S$. Nor do we
require the rival to obey the spacing rule.

For six to ten extra steps the screen leaves two possible pairs
of starting values. The large coefficients come directly from
lifting by $1024$ in the rival index. Both extra prefixes make one
visit. In the next section we will follow the two suffixes to
check whether they compensate for it.
-/

/-- Compare paths from the section with the same endpoint, balance and
number of subsequent section visits, counting an arrival at the endpoint. -/
structure ArrivalMatch (x t y u : Nat) : Prop where
  start : InS x
  rival : InS y
  meet : Meets x t y u
  visits : arrivals u y=arrivals t x

theorem nonzero_deficit {t x e y r : Nat} (p : Spaced t x) (mem : InS x)
    (pos : 0<e) (v : arrivals (t+2*e) y=arrivals t x)
    (m : Missing t x (walk (2*e) y) r) : 0<r := by
  by_cases h : 0<r
  · exact h
  have eq := (zero_missing p).mp (show Missing t x (walk (2*e) y) 0 by
    rwa [show 0=r by omega])
  have s : InS (walk (2*e) y) := eq.symm ▸ mem
  have := positive_arrivals (by omega) s
  rw [Nat.add_comm,arrivals_add,eq] at v
  omega

theorem visit_prefix_left (k : Nat) :
    let y := 22727+27648*k
    walk 10 y=16181+19683*k ∧ oddCount 10 y=6 ∧ arrivals 10 y=1 := by
  intro y
  have eq : y=22727+2^10*(27*k) := by unfold y; omega
  rw [eq,(walk_lift _ _ _).1,(walk_lift _ _ _).2,arrivals_lift]
  have a : walk 10 22727=16181 ∧ oddCount 10 22727=6 ∧ arrivals 10 22727=1 := by decide
  rw [a.1,a.2.1,a.2.2]
  omega

theorem visit_prefix_right (k : Nat) :
    let y := 5663+27648*k
    walk 10 y=12097+59049*k ∧ oddCount 10 y=7 ∧ arrivals 10 y=1 := by
  intro y
  have eq : y=5663+2^10*(27*k) := by unfold y; omega
  rw [eq,(walk_lift _ _ _).1,(walk_lift _ _ _).2,arrivals_lift]
  have a : walk 10 5663=12097 ∧ oddCount 10 5663=7 ∧ arrivals 10 5663=1 := by decide
  rw [a.1,a.2.1,a.2.2]
  omega

theorem short_prefixes {x t y e : Nat} (p : Spaced t x)
    (m : ArrivalMatch x t y (t+2*e)) (lo : 3≤e) (hi : e≤5) :
    e=5 ∧ ∃ k,
      (x=5393+6561*k ∧ y=22727+27648*k) ∨
      (x=1343+6561*k ∧ y=5663+27648*k) := by
  obtain ⟨r,_,h,z⟩ := (extra_iff p).mp m.meet
  have pr := nonzero_deficit p m.start (by omega) m.visits z
  obtain ⟨a,f⟩ := State.encode p z.1 z.2
  have lift : ∃ v k, v<2^(2*e) ∧ y=point (v+2^(2*e)*k) := by
    let i := y/27
    let q := 2^(2*e)
    refine ⟨i%q,i/q,Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
    rw [Nat.mod_add_div]
    exact (point_index m.rival).symm
  obtain ⟨v,k,b,form⟩ := lift
  have start := m.start
  rw [form] at h f
  have scr := screen_of p start pr h f
  obtain ⟨rfl,c⟩ := screen_cases lo hi b scr
  refine ⟨rfl,k,?_⟩
  have eq : walk 10 (point (v+2^10*k))+2^r=3^r*(x+1)+a := f.2.2
  clear scr f h
  rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have vy : point (841+2^10*k)=22727+27648*k := by unfold point; omega
    rw [vy,(visit_prefix_left k).1] at eq
    exact .inl ⟨by omega,form.trans vy⟩
  · have vy : point (209+2^10*k)=5663+27648*k := by unfold point; omega
    rw [vy,(visit_prefix_right k).1] at eq
    exact .inr ⟨by omega,form.trans vy⟩

end Collatz.Spread
