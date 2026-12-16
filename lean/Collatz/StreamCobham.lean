import Collatz.StreamLocalPeriod

/-!
# Cobham's theorem for the two bases

Every sufficiently large integer has the form $Bx+w$ with
$x$ sufficiently large and $B\le w<2B$. Just decrease
the usual quotient by one and add $B$ to the remainder.
The preceding local calculation therefore proves that
$g(n+P)=g(n)$ at every sufficiently large $n$.

This is the implication of Cobham's theorem that we need
(`TwoBases.cobham`). The proof has used only the finite
kernels and elementary integer inequalities. The period
may be enormous and there is no need to compute it.
-/

namespace Collatz.TwoBases

open Basin

def Eventual (g : Question) :=
  ∃ p L, 0<p ∧ ∀ n, L≤n → (g (n+p) ↔ g n)

theorem offset {B L n : Nat} (p : 0<B) (l : (L+1)*B≤n) :
    ∃ x w, L≤x ∧ B≤w ∧ w<2*B ∧ n=B*x+w := by
  have lo := (Nat.le_div_iff_mul_le p).mpr l
  have hi := Nat.mod_lt n p
  refine ⟨n/B-1,B+n%B,by omega,by omega,by omega,?_⟩
  rw [← Nat.add_assoc,show B*(n/B-1)+B=B*(n/B) by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)],Nat.add_comm,Nat.mod_add_div]

theorem tail {g : Question} {fs : List Question} (two : Stores 2 g fs)
    (three : Stores 3 g fs) : Eventual g := by
  obtain ⟨M,L,p,r⟩ := on_tail fs
  obtain ⟨A,B,a,b,order,near⟩ := close p
  refine ⟨M*(A-B),(L+1)*B,Nat.mul_pos p (by omega),?_⟩
  intro n late
  obtain ⟨x,w,fit,u,v,rfl⟩ := offset b.pos late
  exact (common_shift two three a b order near (r x fit) u v).symm

theorem cobham {g : Question} (two : Automatic 2 g) (three : Automatic 3 g) :
    Eventual g := by
  obtain ⟨fs,a⟩ := two
  obtain ⟨gs,b⟩ := three
  exact tail (fs:=fs++gs) (fun i x l => List.mem_append_left _ (a i x l))
    (fun i x l => List.mem_append_right _ (b i x l))

theorem restricted {S : Question} (a : Invariant S) (e : Regular S) :
    Eventual (third S) := by
  obtain ⟨fs,k⟩ := criterion.mp e
  exact tail (a.both k).1 (a.both k).2

end Collatz.TwoBases
