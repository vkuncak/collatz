import Collatz.StreamTailStep

/-!
# Reading a progression with a finite machine

If $S$ has a finite machine, so does $q\mapsto S(c+bq)$.
Here the stride $b$ can be any natural number. After $d$
low bits of value $x$, divide $c+bx$ by $2^d$. The
remainder specifies an old residual $R$, and the quotient
is a carry $a\le c+b$. Use $q\mapsto R(a+bq)$ for the
new residual (`Basin.Regular.affine`).

For $g(x)=S(3x+1)$ we therefore have a finite binary
kernel. If the block invariance holds on a tail, we have
a finite ternary kernel as well. Realize each unit column
at a block boundary and include all choices for the few
small high parts (`Basin.TailStep.ternary`).
-/

namespace Collatz.Basin

def affine (S : Question) (c b : Nat) : Question := fun q => S (c+b*q)

variable {S : Question} {m L : Nat}

theorem Regular.affine (r : Regular S) (c b : Nat) : Regular (Basin.affine S c b) := by
  obtain ⟨fs,h⟩ := criterion.mp r
  apply criterion.mpr
  refine ⟨fs.flatMap (fun f => (List.range (c+b+1)).map fun a => Basin.affine f a b),?_⟩
  intro d x fit
  let a := (c+b*x)/2^d
  let y := (c+b*x)%2^d
  have l : a<c+b+1 := by
    have e := Nat.mul_le_mul_left b (Nat.le_of_lt fit)
    have t := Nat.le_mul_of_pos_right c (Nat.two_pow_pos d)
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr
    rw [Nat.succ_mul,Nat.add_mul]
    omega
  refine List.mem_flatMap.mpr ⟨_,h d y (Nat.mod_lt _ (Nat.two_pow_pos d)),?_⟩
  refine List.mem_map.mpr ⟨a,List.mem_range.mpr l,?_⟩
  funext q
  have e : y+2^d*a=c+b*x := Nat.mod_add_div ..
  change S (y+2^d*(a+b*q))=S (c+b*(x+2^d*q))
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add,Nat.add_assoc,Nat.mul_left_comm (2^d) b]

theorem TailStep.ternary (a : TailStep S m L) (r : Regular S) : Automatic 3 (third S) := by
  obtain ⟨fs,k⟩ := criterion.mp r
  refine ⟨_,tail_stores (L:=L) (fs:=fs) ?_⟩
  intro j x u
  let i := 4*(j+1)
  have v : Column (j+1) (1+3*x) := .inr ⟨by omega,by rw [Nat.pow_succ'];omega,by omega⟩
  obtain ⟨p,l,e⟩ := all_columns v (Nat.le_mul_of_pos_right _ a.positive)
  refine ⟨_,k (i*m) p l,fun q b => ?_⟩
  have t : 2^(i*m)*L≤p+2^(i*m)*q :=
    Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.le_add_left ..)
  have h := a.repeat i _ t
  rw [(e q).1] at h
  change S (1+3*(x+3^j*q)) ↔ S (p+2^(i*m)*q)
  rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc 3,← Nat.pow_succ']
  exact h

theorem TailStep.periodic (a : TailStep S m L) (r : Regular S) :
    TwoBases.Eventual (third S) :=
  TwoBases.cobham (criterion.mp (r.affine 1 3)) (a.ternary r)

end Collatz.Basin
