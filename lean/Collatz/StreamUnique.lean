import Collatz.StreamSlope

/-!
# Why a different output schedule cannot save states

For two candidate states take a common $D$ at least as large as
both clocks. The least increase from $u$ to $u+2^D$ is
$2^{D-r}3^h$. Its power of two determines $r$ and its remaining
odd part determines $h$. At an input attaining the minimum every
step is even, so the carry is recovered by multiplication by $2^r$
and subtraction of $3^hu$. Thus all the states have different
remaining functions (`Stream.distinct`).

There is still a subtlety. A competitor might have written more or
fewer bits by now. We must allow for this before counting states.
-/

namespace Collatz.Stream

theorem powers_unique {a b c d : Nat} (e : 2^a*3^b=2^c*3^d) : a=c ∧ b=d := by
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => simpa [Nat.pow_right_inj (by decide : 1<3)] using e
    | succ c =>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_zero,Nat.one_mul] at e
      have := WordGrowth.odd_three_pow b
      omega
  | succ a ih =>
    cases c with
    | zero =>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_zero,Nat.one_mul] at e
      have := WordGrowth.odd_three_pow d
      omega
    | succ c =>
      simp only [Nat.pow_succ',Nat.mul_assoc] at e
      obtain ⟨rfl,rfl⟩ := ih (c:=c) (by omega)
      exact ⟨rfl,rfl⟩

variable {slow : Bool} {s t : State}

theorem distinct (e : ∀ u, 0<u → s.value slow u=t.value slow u) : s=t := by
  let D := s.r+t.r
  have a : s.r≤D := by unfold D; omega
  have b : t.r≤D := by unfold D; omega
  obtain ⟨u,p,m⟩ := slope_attained slow s a
  obtain ⟨v,q,n⟩ := slope_attained slow t b
  have x := slope_le slow t b u
  have y := slope_le slow s a v
  have u' := e (u+2^D) (Nat.add_pos_left p _)
  have v' := e (v+2^D) (Nat.add_pos_left q _)
  have u0 := e u p
  have v0 := e v q
  have eq : slope s D=slope t D := by omega
  obtain ⟨l,h⟩ := powers_unique eq
  have r : s.r=t.r := by omega
  have a1 := (slope_le slow s a u).2 m
  have b1 := x.2 (by omega)
  rw [r,h,u0] at a1
  have c : s.c=t.c := by omega
  cases s; cases t
  exact State.mk.injEq .. |>.mpr ⟨r,h,c⟩

/-!
## Cutting a binary output

A cut (`Stream.Front`) consists of a fixed string of low bits and a
function giving the remaining answer for every positive continuation.
Call it normalized if both next bits are possible (`Stream.Mixed`). This
means the fixed string is the entire common prefix in reading order.
We work with values and widths, so even a string consisting only of
zeros is unambiguous.
-/

def Front (f g : Nat → Nat) : Prop :=
  ∃ w p : Nat, p<2^w ∧ ∀ u, 0<u → f u = p+2^w*g u

def Mixed (g : Nat → Nat) : Prop :=
  ∃ u v, 0<u ∧ 0<v ∧ g u%2 ≠ g v%2

variable {f g l : Nat → Nat}

private theorem strip {w a p q : Nat} (hp : p<2^w) (_hq : q<2^a) (wa : w≤a)
    (eq : ∀ u, 0<u → p+2^w*g u = q+2^a*l u) :
    ∀ u, 0<u → g u = q/2^w + 2^(a-w)*l u := by
  intro u h
  have v := congrArg (fun j => j/2^w) (eq u h)
  have pow : 2^a=2^w*2^(a-w) := by rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ wa]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hp,Nat.zero_add,
      pow,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)] at v
  exact v

private theorem maximal {w a p q : Nat} (hp : p<2^w) (hq : q<2^a) (mix : Mixed g)
    (eq : ∀ u, 0<u → p+2^w*g u = q+2^a*l u) : a≤w := by
  by_cases wa : w<a
  · have de := strip hp hq (by omega) eq
    obtain ⟨u,v,pu,pv,diff⟩ := mix
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤a-w by omega)
    rw [de u pu,de v pv,hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc,Nat.mul_assoc] at diff
    omega
  · omega

theorem normalized (a : Front f g) (b : Front f l) (mg : Mixed g) (ml : Mixed l) :
    ∀ u, 0<u → g u = l u := by
  obtain ⟨w,p,hp,A⟩ := a
  obtain ⟨j,q,hq,B⟩ := b
  have eq := fun u h => (A u h).symm.trans (B u h)
  have hi := maximal hp hq mg eq
  have lo := maximal hq hp ml (fun u h => (eq u h).symm)
  obtain rfl := Nat.le_antisymm lo hi
  simpa only [Nat.div_eq_of_lt hq,Nat.sub_self,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
    using strip hp hq (Nat.le_refl _) eq

theorem pending (a : Front f g) (b : Front f l) (ml : Mixed l) : Front g l := by
  obtain ⟨w,p,hp,A⟩ := a
  obtain ⟨j,q,hq,B⟩ := b
  have eq := fun u h => (A u h).symm.trans (B u h)
  have le := maximal hq hp ml (fun u h => (eq u h).symm)
  refine ⟨j-w,q/2^w,?_,strip hp hq le eq⟩
  apply Nat.div_lt_of_lt_mul
  rwa [Nat.mul_comm,Nat.pow_sub_mul_pow _ le]

/-- If a competing state owes the same function after two prefixes,
then the machine in this chapter reaches the same triple. -/
theorem no_merge {f' : Nat → Nat} (ours : Front f (s.value slow))
    (ours' : Front f' (t.value slow)) (a : Front f g) (b : Front f' g) : s=t :=
  distinct (normalized (pending a ours (both_parities slow s))
    (pending b ours' (both_parities slow t)) (both_parities slow s) (both_parities slow t))

end Collatz.Stream
