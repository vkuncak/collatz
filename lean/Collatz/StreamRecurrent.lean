import Collatz.StreamColors

/-!
# Repeated colors and a common multiple

Discard an initial interval so that every color occurring
later has at least two occurrences. For each of those colors
choose two positions $i<j$. We do not need to know whether
the color occurs infinitely often.

There is one positive integer $M$ which is both an upper
bound on the selected positions and a multiple of all the
differences $j-i$. For a single pair we can take
$(j+1)(j-i)$. Multiplying these numbers over the finite
color set gives a common choice. The bound can be very large.
We need only its existence.
-/

namespace Collatz.TwoBases

def Representatives (f : Nat → Nat) (M x : Nat) :=
  ∃ i j, i<j ∧ j≤M ∧ j-i ∣ M ∧ f x=f i ∧ f x=f j

variable {M N x : Nat} {f : Nat → Nat}

theorem Representatives.extend (r : Representatives f M x)
    (p : 0<N) (dvd : M ∣ N) : Representatives f N x := by
  obtain ⟨i,j,h,b,d,s,t⟩ := r
  exact ⟨i,j,h,Nat.le_trans b (Nat.le_of_dvd p dvd),Nat.dvd_trans d dvd,s,t⟩

theorem single (f : Nat → Nat) (c : Nat) :
    ∃ M L, 0<M ∧ ∀ x, L≤x → f x=c → Representatives f M x := by
  by_cases many : ∃ i j, i<j ∧ f i=c ∧ f j=c
  · obtain ⟨i,j,l,u,v⟩ := many
    have big := Nat.le_mul_of_pos_left (j+1) (by omega : 0<j-i)
    exact ⟨(j-i)*(j+1),0,by omega,fun x _ h =>
      ⟨i,j,l,by omega,⟨j+1,rfl⟩,h.trans u.symm,h.trans v.symm⟩⟩
  · by_cases one : ∃ i, f i=c
    · obtain ⟨i,e⟩ := one
      exact ⟨1,i+1,by decide,fun x l h => False.elim (many ⟨i,x,l,e,h⟩)⟩
    · exact ⟨1,0,by decide,fun x _ h => False.elim (one ⟨x,h⟩)⟩

theorem common (f : Nat → Nat) (cs : List Nat) :
    ∃ M L, 0<M ∧ ∀ x, L≤x → f x∈cs → Representatives f M x := by
  induction cs with
  | nil => exact ⟨1,0,by decide,fun _ _ h => by contradiction⟩
  | cons c cs ih =>
    obtain ⟨M,a,p,m⟩ := single f c
    obtain ⟨N,b,q,n⟩ := ih
    refine ⟨M*N,a+b,Nat.mul_pos p q,?_⟩
    intro x l u
    rcases List.mem_cons.mp u with h|h
    · exact (m x (by omega) h).extend (Nat.mul_pos p q) ⟨N,rfl⟩
    · exact (n x (by omega) h).extend (Nat.mul_pos p q) ⟨M,Nat.mul_comm _ _⟩

theorem on_tail (fs : List Basin.Question) :
    ∃ M L, 0<M ∧ ∀ x, L≤x → Representatives (color fs) M x := by
  obtain ⟨M,L,p,t⟩ := common (color fs) (List.range (2^(shifts fs).length))
  exact ⟨M,L,p,fun x l => t x l (List.mem_range.mpr (color_lt fs x))⟩

end Collatz.TwoBases
