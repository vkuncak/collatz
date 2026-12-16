import Collatz.StreamNearPowers

/-!
# A color for the high digits

Take a finite list of questions containing both kernels.
Color each $x$ by the answers to all these questions at
$x,x+1,x+2$. These are finitely many bits.

If $x$ and $y$ have the same color, then for every power
$B$ of either base the answers agree on whole blocks,
$$
                g(Bx+z)=g(By+z) \quad (0\le z<3B).
$$
Write $z=iB+r$. The quotient $i$ is 0, 1 or 2. The remainder
$r$ specifies a question in one of the two kernels. We have
already compared its answers at $x+i$ and $y+i$.

The extra two blocks give room to shift an interval in the
next argument. They take the place of an enlarged digit set.
-/

namespace Collatz.TwoBases

open Basin

def shifts (fs : List Question) :=
  (List.range 3).flatMap fun i => fs.map fun f x => f (x+i)

noncomputable def answer (x : Nat) (f : Question) : Bool := by
  classical
  exact decide (f x)

noncomputable def color (fs : List Question) (x : Nat) :=
  Hardware.bits (answer x) (shifts fs)

variable {fs : List Question} {g : Question} {x y B z i : Nat}

theorem color_lt (fs : List Question) (x : Nat) : color fs x<2^(shifts fs).length :=
  Hardware.bit_bound ..

theorem alike (e : color fs x=color fs y) {f : Question} (inlist : f∈fs) (l : i<3) :
    f (x+i) ↔ f (y+i) := by
  have a : (fun n => f (n+i))∈shifts fs :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr l,List.mem_map.mpr ⟨f,inlist,rfl⟩⟩
  have b := Hardware.bit_eq e _ a
  exact (show f (x+i) ↔ answer x (fun n => f (n+i))=true by simp [answer]).trans
    (by rw [b];simp [answer])

theorem blocks (two : Stores 2 g fs) (three : Stores 3 g fs) (b : Power B)
    (e : color fs x=color fs y) (l : z<3*B) : g (B*x+z) ↔ g (B*y+z) := by
  have ib := (Nat.div_lt_iff_lt_mul b.pos).mpr l
  have fit := Nat.mod_lt z b.pos
  let f : Question := fun n => g (z%B+B*n)
  have a : f∈fs := by
    obtain ⟨i,rfl|rfl⟩ := b
    · exact two i _ fit
    · exact three i _ fit
  have t (n : Nat) : f (n+z/B)=g (B*n+z) := by
    unfold f
    rw [Nat.mul_add,Nat.add_left_comm,Nat.mod_add_div]
  have r := alike e a ib
  rwa [t,t] at r

end Collatz.TwoBases
