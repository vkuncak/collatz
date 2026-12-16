import Collatz.StreamStridePeriod

/-!
# A second question relates adjacent positions

Apply the same reasoning to the question $x\mapsto S(2x)$
(`Basin.twice`). It is still unchanged by $m$ steps and is
a residual of $S$, hence regular if $S$ is. Put
$$g(x)=S(3x+1),\qquad h(x)=S(2(3x+1)).$$
Both have periods prime to six. Both are unchanged by
$x\mapsto3x+1$.

Now for odd $x$,
$$g(2x+1)=S(2(3x+2))=h(3x+2).$$
The last equality uses the odd start $3x+2$ for the second
question. The product of the two periods is odd, so this
extends from odd $x$ to every $x$. We call this equality
the bridge (`TwoBases.bridge`).
-/

namespace Collatz.Basin

def twice (S : Question) : Question := fun x => S (2*x)

variable {S : Question} {m : Nat}

theorem Stride.twice (a : Stride S m) : Stride (Basin.twice S) m := by
  refine ⟨a.positive,fun x => ?_⟩
  change S (2*walk m x) ↔ S (2*x)
  refine (a.merge (y:=walk m (2*x)) ?_).trans (a.step _)
  have b (y : Nat) : T (2*y)=y := by simp [T]
  rw [b,walk,← orbit_succ (f:=T),orbit,b]

theorem Regular.twice (r : Regular S) : Regular (Basin.twice S) := by
  obtain ⟨fs,k⟩ := criterion.mp r
  refine criterion.mpr ⟨fs,fun d x fit => ?_⟩
  have v := k (d+1) (2*x) (by rw [Nat.pow_succ'];omega)
  have e : sectionAt (Basin.twice S) 2 d x=sectionAt S 2 (d+1) (2*x) := by
    funext q
    simp only [sectionAt,Basin.twice,Nat.pow_succ',Nat.mul_add,Nat.mul_assoc]
  rwa [e]

end Collatz.Basin

namespace Collatz.TwoBases

open Basin

variable {S : Question} {m : Nat}

theorem bridge (a : Stride S m) (g : GoodPeriod (third S)) (h : GoodPeriod (third (twice S)))
    (x : Nat) : third S (2*x+1) ↔ third (twice S) (3*x+2) := by
  obtain ⟨p,_,gp,u,_⟩ := g
  obtain ⟨q,_,hp,v,_⟩ := h
  have move (i : Nat) (l : i%2≠0) : third S (2*i+1) ↔ third (twice S) (3*i+2) := by
    change S (1+3*(2*i+1)) ↔ twice S (1+3*(3*i+2))
    rw [show 1+3*(2*i+1)=2*(3*i+2) by omega,Nat.add_comm 1]
    exact a.twice.odd (x:=3*i+2) (by omega)
  by_cases z : x%2≠0
  · exact move x z
  have w : p*q%2≠0 := by rw [Nat.mul_mod,show p%2=1 by omega,show q%2=1 by omega];decide
  have e := move (x+p*q) (by omega)
  rw [show 2*(x+p*q)+1=2*x+1+2*q*p by rw [Nat.mul_right_comm 2 q p,Nat.mul_assoc];omega,
      show 3*(x+p*q)+2=3*x+2+3*p*q by rw [Nat.mul_assoc];omega,gp.many,hp.many] at e
  exact e

end Collatz.TwoBases
