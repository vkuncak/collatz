import Collatz.FourHalves

/-!
# Small inverse table for the three-halving reduction

After three initial halvings we may need to work backwards. Write 1 for an odd
input and 0 for an even input. To undo the word, read it from right to left.
Undo 0 by $v\mapsto2v$. Undo 1 by $v\mapsto(2v-1)/3$ only when
$v\equiv2\bmod3$ at that particular step.

For example, take $u\equiv16\bmod27$ with $32\mid3u+1$. The word $10000$ leads
from $u$ to $n=(3u+1)/32\equiv80\bmod81$. The nine possible residues of $n$
modulo 729 each yield a smaller positive section source than $8u$. If all such
smaller sources converge, then $n$ converges (`ThreeHalves.small`). This
finite table handles one branch of the next argument.
-/

namespace Collatz.ThreeHalves

private theorem backE {n m : Nat} (e : m = 2*n) (h : Reaches T m 1) :
    Reaches T n 1 := by
  have eq : T m = n := by simp [e, T]
  rw [← eq]
  exact reaches_one_after h 1

private theorem backO {n m : Nat} (e : 3*m+1 = 2*n) (h : Reaches T m 1) :
    Reaches T n 1 := by
  have eq : T m = n := by unfold T; split <;> omega
  rw [← eq]
  exact reaches_one_after h 1

private theorem cover {n : Nat} (hn : n%81 = 80)
    (prior : ∀ y, 0 < y → 3*y+8 < 256*n → InS y → Reaches T y 1) :
    Reaches T n 1 := by
  let k := n/729
  have cases9 : n = 80+729*k ∨
      n = 161+729*k ∨
      n = 242+729*k ∨
      n = 323+729*k ∨
      n = 404+729*k ∨
      n = 485+729*k ∨
      n = 566+729*k ∨
      n = 647+729*k ∨
      n = 728+729*k := by unfold k; omega
  rcases cases9 with e | e | e | e | e | e | e | e | e
  · -- OOEEEE
    rw [e] at prior ⊢
    apply backO (m := 53+486*k) (by omega)
    apply backO (m := 35+324*k) (by omega)
    apply backE (m := 70+648*k) (by omega)
    apply backE (m := 140+1296*k) (by omega)
    apply backE (m := 280+2592*k) (by omega)
    apply backE (m := 560+5184*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OOO
    rw [e] at prior ⊢
    apply backO (m := 107+486*k) (by omega)
    apply backO (m := 71+324*k) (by omega)
    apply backO (m := 47+216*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OEEEEOEEE
    rw [e] at prior ⊢
    apply backO (m := 161+486*k) (by omega)
    apply backE (m := 322+972*k) (by omega)
    apply backE (m := 644+1944*k) (by omega)
    apply backE (m := 1288+3888*k) (by omega)
    apply backE (m := 2576+7776*k) (by omega)
    apply backO (m := 1717+5184*k) (by omega)
    apply backE (m := 3434+10368*k) (by omega)
    apply backE (m := 6868+20736*k) (by omega)
    apply backE (m := 13736+41472*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OOEEEE
    rw [e] at prior ⊢
    apply backO (m := 215+486*k) (by omega)
    apply backO (m := 143+324*k) (by omega)
    apply backE (m := 286+648*k) (by omega)
    apply backE (m := 572+1296*k) (by omega)
    apply backE (m := 1144+2592*k) (by omega)
    apply backE (m := 2288+5184*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OEEEEEEOOE
    rw [e] at prior ⊢
    apply backO (m := 269+486*k) (by omega)
    apply backE (m := 538+972*k) (by omega)
    apply backE (m := 1076+1944*k) (by omega)
    apply backE (m := 2152+3888*k) (by omega)
    apply backE (m := 4304+7776*k) (by omega)
    apply backE (m := 8608+15552*k) (by omega)
    apply backE (m := 17216+31104*k) (by omega)
    apply backO (m := 11477+20736*k) (by omega)
    apply backO (m := 7651+13824*k) (by omega)
    apply backE (m := 15302+27648*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OOOEEEE
    rw [e] at prior ⊢
    apply backO (m := 323+486*k) (by omega)
    apply backO (m := 215+324*k) (by omega)
    apply backO (m := 143+216*k) (by omega)
    apply backE (m := 286+432*k) (by omega)
    apply backE (m := 572+864*k) (by omega)
    apply backE (m := 1144+1728*k) (by omega)
    apply backE (m := 2288+3456*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OOOEE
    rw [e] at prior ⊢
    apply backO (m := 377+486*k) (by omega)
    apply backO (m := 251+324*k) (by omega)
    apply backO (m := 167+216*k) (by omega)
    apply backE (m := 334+432*k) (by omega)
    apply backE (m := 668+864*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OOEEEEOE
    rw [e] at prior ⊢
    apply backO (m := 431+486*k) (by omega)
    apply backO (m := 287+324*k) (by omega)
    apply backE (m := 574+648*k) (by omega)
    apply backE (m := 1148+1296*k) (by omega)
    apply backE (m := 2296+2592*k) (by omega)
    apply backE (m := 4592+5184*k) (by omega)
    apply backO (m := 3061+3456*k) (by omega)
    apply backE (m := 6122+6912*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)
  · -- OOEEEEOEEE
    rw [e] at prior ⊢
    apply backO (m := 485+486*k) (by omega)
    apply backO (m := 323+324*k) (by omega)
    apply backE (m := 646+648*k) (by omega)
    apply backE (m := 1292+1296*k) (by omega)
    apply backE (m := 2584+2592*k) (by omega)
    apply backE (m := 5168+5184*k) (by omega)
    apply backO (m := 3445+3456*k) (by omega)
    apply backE (m := 6890+6912*k) (by omega)
    apply backE (m := 13780+13824*k) (by omega)
    apply backE (m := 27560+27648*k) (by omega)
    exact prior _ (by omega) (by omega) (by unfold InS; omega)

theorem small {u : Nat} (hu : u%27 = 16) (d : (3*u+1)%32 = 0)
    (prior : ∀ y, 0 < y → y < 8*u → InS y → Reaches T y 1) :
    Reaches T ((3*u+1)/32) 1 := by
  apply cover (by omega)
  exact fun y hy lt hs => prior y hy (by omega) hs

end Collatz.ThreeHalves
