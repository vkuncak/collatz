import Collatz.StreamLayer
import Collatz.ExactWindow

/-!
# Hiding the parities beyond the width

Replace a question about $t=k+r$ parities by a question
on the first $k$ (`Obdd.hideLast`). Is there a completion
of length $r$ making the test pass? At an earlier cut,
any two formerly identical rows are still identical after
this operation. Thus the layer bound applies directly to
the diagram with just $k$ variables.

For the bound $N=2^k$, the only possible start for prefix
$w$ of length $k$ is its address $x$. Its actual orbit
supplies the required $r$ more bits. No other completion
can have address below $N$. In particular for $2\le t\le447$
we get exactly the ordinary question of a start at least
two waiting for a drop (`DropScan.Waiting`).
-/

namespace Collatz.Obdd

open DropScan ResidueProduct

def hideLast (r : Nat) (F : Word → Prop) (w : Word) :=
  ∃ v, v.length=r ∧ F (w++v)

variable {a b k r N : Nat} {us : List Word} {F : Word → Prop} {u w : Word}

theorem before_hiding (s : Differs (hideLast r F) u w) : Differs F u w := by
  obtain ⟨v,h⟩ := s
  apply Classical.byContradiction
  intro c
  apply h
  apply exists_congr
  intro z
  rw [List.append_assoc,List.append_assoc]
  exact and_congr_right fun _ => Classical.byContradiction fun e => c ⟨v++z,e⟩

theorem Rows.show_all (g : Rows (hideLast r F) a us) : Rows F a us := by
  refine ⟨g.1.imp before_hiding,?_⟩
  intro u p
  obtain ⟨l,v,z,_,e⟩ := g.2 u p
  exact ⟨l,v++z,by rwa [List.append_assoc] at e⟩

variable (P : Nat → Nat → Prop)

theorem projected_square [DecidableRel P] (h : N≤2^(a+b)) (r : Nat)
    (g : Rows (hideLast r (windowTest P (a+b) N)) a us) :
    us.length*us.length≤(a+1)*(2*(together P a b).length) :=
  layer_square P h g.show_all

theorem only_start (u v : Word) (h : address (u++v)<2^u.length) :
    address (u++v)=address u :=
  ((address_iff h).mpr (CleanReturn.match_append.mp (realizes_address (u++v))).1).symm

theorem hide_exact (l : w.length=k) (r : Nat) :
    hideLast r (windowTest P (k+r) (2^k)) w ↔
    ∀ i≤k+r, 0<i → P i (oddCount i (address w)) := by
  constructor
  · rintro ⟨v,_,f,g,h⟩
    have e := only_start w v (l.symm ▸ h)
    have m := (pass_iff (realizes_address (w++v))).mp g
    rwa [e,f] at m
  intro c
  obtain ⟨v,t,m⟩ := path_word (walk w.length (address w)) r
  have y : Coordinated.matchesWord (address w) (w++v) :=
    CleanReturn.match_append.mpr ⟨realizes_address w,m.matches⟩
  have e : (w++v).length=k+r := by rw [List.length_append,l,t]
  have u := address_lt w
  have ub : address w<2^(w++v).length := by
    rw [e,← l]
    exact Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have p := (address_iff ub).mpr y
  refine ⟨v,t,e,(pass_iff y).mpr ?_,?_⟩
  · rwa [e]
  rwa [p,← l]

theorem hide_waiting (l : w.length=k) (m : 2≤k+r) (b : k+r≤447) :
    hideLast r (windowTest aboveLine (k+r) (2^k)) w ↔ Waiting (k+r) (address w) :=
  (hide_exact aboveLine l _).trans (above_exact m b)

end Collatz.Obdd
