import Collatz.StreamWindows
import Collatz.StreamSize

/-!
# Listing one equation per state

For each initial state of the shortcut computer in Chapter 64, pair
it with all possible output words of the same width. After the
clock expires, list each difference only once, setting either
the carry or the stored output to zero. In the formula for a
difference indexed by $i$, its signed value is $i+1-2^k$.
-/

namespace Collatz.Pairs

def expand (k : Nat) (s : Stream.State) (y : Nat) : Row :=
  ⟨s.r,s.h,s.c,k-s.r,y⟩

def offset (k h i : Nat) : Row :=
  ⟨0,h,i+1-2^k,k,2^k-(i+1)⟩

def early (k : Nat) :=
  (Stream.initialStates false k).flatMap fun s =>
    (List.range (2^(k-s.r))).map (expand k s)

def late (k : Nat) :=
  (List.range (k+1)).flatMap fun h =>
    (List.range (3^h+2^k-1)).map (offset k h)

def rows (k : Nat) := early k ++ late k

theorem early_mem {k : Nat} {s : Row} :
    s ∈ early k ↔ 0<s.r ∧ s.d+s.r=k ∧ s.y<2^s.d ∧
      ∃ x, x<2^s.d ∧ s.h=oddCount s.d x ∧ s.c=walk s.d x := by
  simp only [early,List.mem_flatMap,Stream.initial_mem,Stream.Initial,Stream.spent,
    Bool.false_eq_true,ite_false,Nat.add_zero,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨t,⟨p,d,x,l,e,f,ck⟩,y,hy,rfl⟩
    simp only [expand]
    rw [show k-t.r=d by omega] at *
    exact ⟨p,ck,hy,x,l,e,f⟩
  · rintro ⟨p,ck,l,x,fit,e,f⟩
    refine ⟨⟨s.r,s.h,s.c⟩,⟨p,s.d,x,fit,e,f,ck⟩,s.y,?_,?_⟩ <;>
      simp only [expand,show k-s.r=s.d by omega]
    exact l

theorem late_mem {k : Nat} {s : Row} :
    s ∈ late k ↔ s.r=0 ∧ s.d=k ∧ s.h≤k ∧ s.y<2^k ∧ s.c<3^s.h ∧
      (s.c=0 ∨ s.y=0) := by
  simp only [late,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨h,l,i,hi,rfl⟩
    have := Nat.pow_pos (n:=h) (by decide : 0<3)
    have := Nat.two_pow_pos k
    simp [offset]
    omega
  · rintro ⟨er,ed,l,f,p,m⟩
    refine ⟨s.h,by omega,2^k+s.c-s.y-1,by omega,?_⟩
    cases s
    simp [offset] at *
    omega

private theorem grid {α : Type} {l : List α} (nd : l.Nodup) (n : α → Nat)
    (f : α → Nat → Row) (inj : ∀ s t a b, f s a=f t b → s=t ∧ a=b) :
    (l.flatMap fun s => (List.range (n s)).map (f s)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro s _
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun lt e => Nat.ne_of_lt lt (inj _ _ _ _ e).2
  · apply List.Pairwise.imp _ nd
    intro s t ne x xs y yt eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp xs
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp yt
    exact ne (inj _ _ _ _ eq).1

theorem rows_nodup (k : Nat) : (rows k).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply grid (Stream.unique_nodup _)
    rintro ⟨r,h,c⟩ ⟨w,i,b⟩ v y eq
    simp [expand] at eq
    simp [eq]
  · apply grid List.nodup_range
    intro s t a b eq
    simp only [offset,Row.mk.injEq] at eq
    omega
  · intro s hs t ht e
    subst t
    exact Nat.ne_of_gt (early_mem.mp hs).1 (late_mem.mp ht).1

end Collatz.Pairs
