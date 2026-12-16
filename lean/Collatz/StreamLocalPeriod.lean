import Collatz.StreamRecurrent

/-!
# Shifting one window by a common period

Choose the nearby powers $A>B$ and let $e=A-B$. Recall that
$Me\le B$. For a late position $x$ take the two positions
$i<j$ of the same color. Put $p=(j-i)e$.

Consider an offset $w$ between $B$ and $3B-p$, excluding
the upper endpoint. First use the matching blocks of size
$B$ to replace $x$ by $i$. Then change the block size to
$A$, reducing the offset to $w-ie$. This is nonnegative
since $i\le M$. Replace $i$ by $j$, then switch back to
blocks of size $B$. This time the offset has grown by $p$.
Finally return to $x$. In symbols,
$$
\begin{aligned}
 g(Bx+w)&=g(Bi+w)=g(Ai+w-ie)\\
        &=g(Aj+w-ie)=g(Bj+w+p)=g(Bx+w+p).
\end{aligned}
$$

This proves a local period that might depend on $x$.
But $p$ divides $P=Me\le B$. Starting anywhere in
$B\le w<2B$, repeat the shift until it reaches $P$.
We obtain the **same period** on every such block.
-/

namespace Collatz.TwoBases

open Basin

variable {fs : List Question} {g : Question} {x i j w A B M : Nat}

theorem shift (two : Stores 2 g fs) (three : Stores 3 g fs) (a : Power A) (b : Power B)
    (order : B<A) (near : M*(A-B)≤B) (l : i<j) (time : j≤M)
    (u : color fs x=color fs i) (v : color fs x=color fs j)
    (start : B≤w) (stop : w+(j-i)*(A-B)<3*B) :
    g (B*x+w) ↔ g (B*x+(w+(j-i)*(A-B))) := by
  have r := Nat.le_trans (Nat.mul_le_mul_right (A-B) (show i≤M by omega)) near
  have first : B*i+w=A*i+(w-i*(A-B)) := by
    rw [Nat.mul_sub,Nat.mul_comm i A,Nat.mul_comm i B] at *
    have := Nat.mul_le_mul_right i (Nat.le_of_lt order)
    omega
  have last : A*j+(w-i*(A-B))=B*j+(w+(j-i)*(A-B)) := by
    have h := Nat.mul_le_mul_right (A-B) (Nat.le_of_lt l)
    have y : j*(A-B)+B*j=A*j := by
      rw [Nat.mul_comm j,← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt order)]
    rw [Nat.sub_mul]
    omega
  have z := blocks two three a (u.symm.trans v) (z:=w-i*(A-B)) (by omega)
  exact (blocks two three b u (z:=w) (by omega)).trans
    (by rw [first,z,last];exact (blocks two three b v stop).symm)

theorem repeat_shift {p P z : Nat} (step : ∀ t, t+p≤P → (g (z+t) ↔ g (z+(t+p))))
    (div : p ∣ P) : g z ↔ g (z+P) := by
  have it (n : Nat) (fit : p*n≤P) : g z ↔ g (z+p*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ] at fit ⊢
      exact (ih (by omega)).trans (step _ fit)
  obtain ⟨n,e⟩ := div
  exact e.symm ▸ it n (Nat.le_of_eq e.symm)

theorem common_shift (two : Stores 2 g fs) (three : Stores 3 g fs)
    (a : Power A) (b : Power B) (order : B<A) (near : M*(A-B)≤B)
    (r : Representatives (color fs) M x) (u : B≤w) (v : w<2*B) :
    g (B*x+w) ↔ g (B*x+w+M*(A-B)) := by
  obtain ⟨i,j,l,time,d,f,h⟩ := r
  apply repeat_shift (p:=(j-i)*(A-B)) _ (Nat.mul_dvd_mul_right d (A-B))
  intro t fit
  simpa only [Nat.add_assoc] using shift two three a b order near l time f h
    (w:=w+t) (by omega) (by omega)

end Collatz.TwoBases
