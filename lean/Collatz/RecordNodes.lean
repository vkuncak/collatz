import Collatz.RecordCount

/-!
# Avoiding a replay of the prefix

The tree need not recompute the sequence from each new start.
Store the low bits $x$, current value $y=T^d x$ and the two
powers $p=3^h$ and $q=3^e$, counting rises and falls separately.
At depth $d$ the two children have starting values $x$ and
$x+2^d$. Their states **before** the extra step are $y$ and
$y+p$ (`walk_lift`). One is odd, one even. Multiply the
corresponding power by three.

The tests are $2^d<p$ and $2^r q<3^r$ at the **new** depth.
The root alone does not require strict growth. At the last
step we must set the high bit. This gives the state at time
$k=d+1$ directly. All earlier columns have a known maximum.
-/

namespace Collatz.BandRecord

open WordGrowth

structure Node where
  x : Nat
  y : Nat
  p : Nat
  q : Nat

/-- The mathematical meaning of the four fields. -/
def state (d x : Nat) : Node :=
  ⟨x, walk d x, 3^oddCount d x, 3^falls d x⟩

/-- Lift the start by $2^d b$ and apply one more shortcut. -/
def Node.child (d b : Nat) (w : Node) : Node :=
  let y := w.y + w.p*b
  ⟨w.x + 2^d*b, T y, w.p*3^(y%2), w.q*3^(1-y%2)⟩

def Node.ok (d r : Nat) (w : Node) : Bool :=
  decide (2^d < w.p ∧ w.q*2^r < 3^r)

theorem child_state (d b x : Nat) :
    Node.child d b (state d x) = state (d+1) (x+2^d*b) := by
  obtain ⟨a,c⟩ := walk_lift d x b
  have f : falls d (x+2^d*b) = falls d x := by rw [falls,c]; rfl
  have z : ∀ y, oddCount 1 y = y%2 := fun _ => rfl
  have v : ∀ y, falls 1 y = 1-y%2 := fun _ => rfl
  unfold Node.child state
  rw [show walk (d+1) (x+2^d*b) = T (walk d (x+2^d*b)) from orbit_succ _ _ _,
    oddCount_add,falls_add,z,v,a,c,f,Nat.pow_add,Nat.pow_add]

theorem node_ok (d r x : Nat) : Node.ok d r (state d x) = allow d r x := rfl

def nodes (r : Nat) : Nat → List Node
  | 0 => if Room r 0 then [state 0 0] else []
  | d+1 =>
    let a := nodes r d
    ((a.map (Node.child d 0)) ++ (a.map (Node.child d 1))).filter (Node.ok (d+1) r)

theorem nodes_eq (d r : Nat) : nodes r d = (tree r d).map (state d) := by
  induction d with
  | zero => simp [nodes,tree]; split <;> rfl
  | succ d ih =>
    simp only [nodes,ih,tree,List.map_map]
    have a : Node.child d 0 ∘ state d = state (d+1) := by
      funext x
      simp [child_state]
    have b : Node.child d 1 ∘ state d = state (d+1) ∘ (fun x => 2^d+x) := by
      funext x
      simp [child_state,Nat.add_comm]
    rw [a,b,← List.map_map,← List.map_append,List.filter_map]
    rfl

/-- The obligatory high bit, now as a state at time $k$. -/
def Node.atCut (w : Node) := T (w.y+w.p)

theorem at_cut (d x : Nat) :
    Node.atCut (state d x) = walk (d+1) (2^d+x) := by
  have a := (walk_lift d x 1).1
  rw [Nat.mul_one,Nat.mul_one,Nat.add_comm x] at a
  rw [show walk (d+1) (2^d+x) = T (walk d (2^d+x)) from orbit_succ _ _ _,a]
  rfl

/-!
## Certifying both a height and its first time

A proposed height $H$ and time $u$ can be checked in one
pass. Demand a strict upper bound before $u$ and a weak bound
thereafter (`BandRecord.Below`). For a witness exceeding
$3^k-1$, it suffices to run this check from time $k$ onwards
on the surviving nodes. The separate witness must still reach
$H$ at time $u$. Neither an assumption about records on smaller
bands nor a conjecture about convergence enters this check.
-/

/-- A common bound, strict up to but excluding $u$. -/
def Below (H u t y : Nat) : Prop := y ≤ H ∧ (t < u → y < H)

instance (H u t y : Nat) : Decidable (Below H u t y) := by
  unfold Below
  infer_instance

/-- Check one suffix from state $y$ at time $t$, with $r$ steps remaining. -/
def suffixOK (H u : Nat) : Nat → Nat → Nat → Bool
  | 0,t,y => decide (Below H u t y)
  | r+1,t,y => decide (Below H u t y) && suffixOK H u r (t+1) (T y)

theorem suffix_bound {H u r t y : Nat} (ok : suffixOK H u r t y = true) :
    ∀ i, i ≤ r → Below H u (t+i) (walk i y) := by
  induction r generalizing t y with
  | zero =>
    intro i le
    rw [show i=0 by omega]
    exact of_decide_eq_true ok
  | succ r ih =>
    rw [suffixOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro i le
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [show t+i.succ=t+1+i by omega]
      exact ih ok.2 _ (by omega : i ≤ r)

def certificate (d r H u : Nat) : Bool :=
  decide (3^(d+1) ≤ H) &&
    (nodes r d).all (fun w => suffixOK H u r (d+1) w.atCut)

theorem covers_list {d r H u x : Nat} (ok : certificate d r H u = true)
    (mem : x ∈ starts d r) :
    suffixOK H u r (d+1) (walk (d+1) x) = true := by
  rw [certificate,Bool.and_eq_true,nodes_eq,List.all_eq_true] at ok
  rw [starts,List.mem_map] at mem
  obtain ⟨z,m,rfl⟩ := mem
  have a := ok.2 _ (List.mem_map.mpr ⟨z,m,rfl⟩)
  rwa [at_cut] at a

theorem Below.weaken {H u t y i z : Nat} (h : Below H u t y) (a : t ≤ i)
    (b : z ≤ y) : Below H u i z :=
  ⟨Nat.le_trans b h.1,fun l => Nat.lt_of_le_of_lt b (h.2 (by omega))⟩

theorem certificate_bound {d r H u i : Nat} (ok : certificate d r H u = true)
    (le : i ≤ d+1+r) : Below H u i (WordComparison.runningMax (d+1) i) := by
  have hk : 0 < d+1 := Nat.succ_pos _
  obtain ⟨t,x,top,fresh,sx,win,h⟩ := WordComparison.record_spec hk i
  rw [← h]
  by_cases late : d+1 < t
  · have mem := mem_starts.mpr ⟨sx,potential hk sx (d:=d) (by omega) late
      (Nat.le_trans top le) fresh win⟩
    have a := suffix_bound (covers_list ok mem) (t-(d+1)) (by omega)
    rw [show walk (t-(d+1)) (walk (d+1) x) = walk (d+1+(t-(d+1))) x from
      (orbit_add _ _ _ _).symm,Nat.add_sub_of_le (Nat.le_of_lt late),win] at a
    exact a.weaken top (Nat.le_refl _)
  rw [certificate,Bool.and_eq_true,decide_eq_true_eq] at ok
  have e := before_cut hk (show t ≤ d+1 by omega)
  have p := Nat.mul_le_mul_left (3^t) (Nat.pow_le_pow_left
    (by decide : 2 ≤ 3) (d+1-t))
  rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)] at p
  exact ⟨by omega,fun _ => by omega⟩

theorem certified {d r H u x : Nat} (ok : certificate d r H u = true)
    (le : u ≤ d+1+r) (sx : bits (d+1) x) (hit : walk u x = H) :
    WordComparison.runningMax (d+1) (d+1+r)=H ∧ M (d+1) u=H ∧ Fresh (d+1) u := by
  have hk : 0 < d+1 := Nat.succ_pos _
  have l := (maximum hk u).2 x sx
  have m := (WordComparison.running_spec hk _).2 _ le
  have b := (certificate_bound ok (Nat.le_refl _)).1
  refine ⟨by omega,by omega,?_⟩
  intro i lt
  have v := (certificate_bound ok (Nat.le_trans (Nat.le_of_lt lt) le)).2 lt
  have e := (WordComparison.running_spec hk i).2 i (Nat.le_refl _)
  omega

end Collatz.BandRecord
