import Collatz.StreamPairList

/-!
# Every listed state occurs

A prefix leaves one question about its possible continuations
(`Pairs.after`). Either it has already failed, or one of the
listed equations describes all its answers. Conversely the
realization argument shows that every equation is needed. Every
pair of natural numbers can be padded to the same length, so
testing these equations on numbers tests all possible continuations.
-/

namespace Collatz.Pairs

abbrev Test := Nat → Nat → Prop

def dead : Test := fun _ _ => False

def tests (k : Nat) := dead :: (rows k).map Row.accepts

def Covers (k : Nat) (l : List Test) :=
  ∀ d x y, x<2^d → y<2^d → after k d x y ∈ l

theorem all_tests (k : Nat) : Covers k (tests k) := by
  intro d x y lx ly
  simp only [tests,List.mem_cons,List.mem_map,rows,List.mem_append]
  by_cases lt : d<k
  · obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    subst k
    exact .inr ⟨_,.inl (early_mem.mpr ⟨by dsimp; omega,rfl,ly,x,lx,rfl,rfl⟩),
      (before d r x y).symm⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
  obtain ⟨a,z,la,_,rfl⟩ := unpack lx
  rw [Nat.add_comm k] at ly
  obtain ⟨p,b,lp,lb,rfl⟩ := unpack ly
  let h := oddCount k a
  let t := walk k a+3^h*z
  have e : ∀ u v, after k (k+j) (a+2^k*z) (p+2^j*b) u v ↔
      t%2^j=p ∧ (Row.mk 0 h (t/2^j) k b).accepts u v :=
    after_clock k j a z p b lp
  by_cases good : t%2^j=p
  · right
    have hc : t/2^j<3^h := by
      have small : walk k a<3^h := Stream.available_valid (Stream.low_state false a k 0 la)
      have zlt : z<2^j := by assumption
      have bound := Nat.mul_le_mul_left (3^h) zlt
      rw [Nat.mul_succ] at bound
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr
      unfold t
      omega
    refine ⟨⟨0,h,t/2^j-b,k,b-t/2^j⟩,.inr (late_mem.mpr
      ⟨rfl,rfl,count_bound _ _,Nat.lt_of_le_of_lt (Nat.sub_le _ _) lb,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc,by dsimp; omega⟩),?_⟩
    funext u v
    apply propext
    rw [e,and_iff_right good]
    simp only [Row.accepts,walk,orbit]
    omega
  · left
    funext u v
    apply propext
    simp only [e,good,false_and,dead]

theorem only_tests {k : Nat} {l : List Test} (cover : Covers k l) :
    tests k ⊆ l := by
  intro f hf
  simp only [tests,List.mem_cons,List.mem_map,rows,List.mem_append] at hf
  rcases hf with rfl|⟨s,hs,rfl⟩
  · have z : after k (k+1) 0 1=dead := by
      funext u v
      apply propext
      have e : walk k (2^k*(2*u))=2*u := Stream.even_run false _ _
      rw [after,Nat.zero_add,Nat.pow_succ,Nat.mul_assoc,e,Nat.mul_comm (2^k) 2, Nat.mul_assoc]
      simp only [dead,iff_false]
      omega
    rw [← z]
    exact cover _ _ _ (Nat.two_pow_pos _) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)
  · rcases hs with early|late
    · obtain ⟨r,h,c,d,y⟩ := s
      obtain ⟨_,ck,fit,x,l,e,a⟩ := early_mem.mp early
      dsimp only at ck fit l e a
      subst k h c
      rw [← before]
      exact cover _ _ _ l fit
    · obtain ⟨r,h,c,d,y⟩ := s
      obtain ⟨er,ed,le,fit,small,_⟩ := late_mem.mp late
      dsimp only at er ed le fit small
      subst r d
      obtain ⟨n,x,b,l,m,eq⟩ := all_offsets le small fit
      rw [← eq]
      exact cover _ _ _ l m

end Collatz.Pairs
