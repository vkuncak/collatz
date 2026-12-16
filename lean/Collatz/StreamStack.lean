import Collatz.StreamPumpBound

/-!
# Constructing a two-symbol grammar

Suppose every $n$-bit positive integer contracts by step $Cn$.
Here is a slightly more generous version of our first counter.
It has two nonterminals $A,Z$ (represented by true and false).
Start with $A$. For each $0\le i\le C$ allow
$$A\to 0AZ^i,\qquad A\to 1AZ^i,\qquad A\to 1Z^i.$$
Also allow $Z\to 0$. The last time we emit 1 we discard $A$.
Each stored $Z$ then pays for exactly one zero. The stack thus
uses only a counter and the information whether $A$ is present.

If the last 1 is the $n$th digit, we can afford **any** number
of trailing zeros from 0 to $Cn$. To use $m$ zeros, charge
$\min(C,m)$ to the first digit and distribute the remainder
among the other digits.
-/

namespace Collatz.Separation

def budget (C : Nat) : Grammar Bool where
  alphabet := [true,false]
  finite a := by cases a <;> simp
  initial := true
  rule a b w := match a with
    | false => b=0 ∧ w=[]
    | true => ∃ i≤C, w=true::List.replicate i false ∨ b=1 ∧ w=List.replicate i false
  bound := C+1
  short a b w h := by
    cases a with
    | false => obtain ⟨_,rfl⟩ := h; simp
    | true =>
      obtain ⟨i,p,e⟩ := h
      rcases e with rfl|⟨_,rfl⟩ <;> simp <;> omega

namespace Budget

abbrev tokens (s : Nat) := List.replicate s false

theorem join (i s : Nat) : tokens i ++ tokens s=tokens (i+s) := by
  induction i with
  | zero => simp [tokens]
  | succ i ih =>
    unfold tokens at *
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

variable (C : Nat)

theorem spend (s d x : Nat) :
    (budget C).read (tokens s) d x [] ↔ d=s ∧ x%2^d=0 := by
  induction s generalizing d x with
  | zero => cases d <;> simp [tokens,Grammar.read,Nat.mod_one]
  | succ s ih =>
    cases d with
    | zero => simp [tokens,List.replicate_succ,Grammar.read]
    | succ d =>
      rw [show tokens (s+1)=false::tokens s from List.replicate_succ,Grammar.read]
      constructor
      · rintro ⟨w,r,f⟩
        obtain ⟨p,rfl⟩ := r
        obtain ⟨l,u⟩ := (ih _ _).mp f
        refine ⟨by omega,?_⟩
        rw [Nat.pow_succ',Nat.mod_mul,p,u]
      · rintro ⟨l,u⟩
        rw [Nat.pow_succ'] at u
        have v := Nat.mod_mod_of_dvd x (show 2 ∣ 2*2^d from Nat.dvd_mul_right _ _)
        rw [u] at v
        refine ⟨[],⟨v.symm,rfl⟩,(ih _ _).mpr ⟨by omega,?_⟩⟩
        rw [← Nat.mod_mul_right_div_self,u,Nat.zero_div]

theorem afford (r x s m : Nat) (lo : 2^r≤x) (hi : x<2^(r+1)) (enough : m≤C*(r+1)) :
    (budget C).read (true::tokens s) (r+1+m+s) x [] := by
  induction r generalizing x s m with
  | zero =>
    have : x=1 := by simp at lo hi; omega
    subst x
    rw [show 0+1+m+s=m+s+1 by omega,Grammar.read]
    refine ⟨tokens m,⟨m,by simpa using enough,Or.inr ⟨rfl,rfl⟩⟩,?_⟩
    rw [join,spend]
    exact ⟨rfl,Nat.zero_mod _⟩
  | succ r ih =>
    let i := min C m
    have le : i≤C := Nat.min_le_left _ _
    have rem : m-i≤C*(r+1) := by
      rw [Nat.mul_succ] at enough
      unfold i
      omega
    rw [show r+1+1+m+s=r+1+(m-i)+(i+s)+1 by unfold i; omega,Grammar.read]
    refine ⟨true::tokens i,⟨i,le,Or.inl rfl⟩,?_⟩
    rw [List.cons_append,join]
    apply ih _ _ _ _ _ rem
    · rw [Nat.le_div_iff_mul_le (by decide),← Nat.pow_succ]
      exact lo
    · rw [Nat.div_lt_iff_lt_mul (by decide),← Nat.pow_succ]
      exact hi

theorem limit {s d n x : Nat} (ok : (budget C).read (true::tokens s) d x [])
    (hi : x<2^n) : 0<x ∧ d≤(C+1)*n+s := by
  induction d generalizing s n x with
  | zero => simp [Grammar.read] at ok
  | succ d ih =>
    obtain ⟨w,p,f⟩ := ok
    obtain ⟨i,l,e⟩ := p
    rcases e with rfl|⟨last,rfl⟩
    · rw [List.cons_append,show List.replicate i false=tokens i from rfl,join] at f
      cases n with
      | zero =>
        simp at hi
        subst x
        have := (ih (n:=0) f (by decide)).1
        omega
      | succ n =>
        have small : x/2<2^n := by rw [Nat.div_lt_iff_lt_mul (by decide),← Nat.pow_succ]; exact hi
        obtain ⟨pos,le⟩ := ih f small
        rw [Nat.mul_succ]
        omega
    · rw [show List.replicate i false=tokens i from rfl,join,spend] at f
      have pos : 0<n := by cases n <;> simp_all <;> omega
      have := Nat.le_mul_of_pos_right (C+1) pos
      omega

theorem recognizes {d x : Nat} (fit : x<2^d) :
    (budget C).language d x ↔ d=0 ∨ 0<x ∧ d≤(C+1)*(x.log2+1) := by
  constructor
  · rintro (empty|ok)
    · exact Or.inl empty
    right
    have p := (limit C (s:=0) ok fit).1
    have z := Nat.ne_zero_of_lt p
    exact limit C (s:=0) ok ((Nat.log2_lt z).mp (Nat.lt_succ_self _))
  · rintro (empty|⟨p,h⟩)
    · exact Or.inl empty
    right
    have z := Nat.ne_zero_of_lt p
    have l := (Nat.log2_lt z).mpr fit
    rw [Nat.succ_mul] at h
    have ok := afford C x.log2 x 0 (d-(x.log2+1)) (Nat.log2_self_le z)
      ((Nat.log2_lt z).mp (Nat.lt_succ_self _)) (by omega)
    rw [show x.log2+1+(d-(x.log2+1))+0=d by omega] at ok
    exact ok

theorem covers (early : ∀ n x, 0<x → x<2^n → Coverage.Contracts (C*n) x) :
    Covers (budget C).language := by
  intro d x fit live
  apply (recognizes C fit).mpr
  rcases counter_cover early d x fit live with empty|small
  · exact Or.inl empty
  have p : 0<x := by
    cases x with
    | zero => have := small 0 (by decide); simp at this
    | succ => omega
  have z := Nat.ne_zero_of_lt p
  have := small (x.log2+1) ((Nat.log2_lt z).mp (Nat.lt_succ_self _))
  rw [Nat.succ_mul]
  omega

theorem blocks : Blocks (budget C).language := by
  intro x p
  let d := (C+1)*(x.log2+1)+1
  have big : x.log2<d := by
    have := Nat.le_mul_of_pos_left (x.log2+1) (show 0<C+1 from Nat.succ_pos _)
    unfold d
    omega
  have fit := (Nat.log2_lt (Nat.ne_zero_of_lt p)).mp big
  refine ⟨d,?_⟩
  rw [Nat.mod_eq_of_lt fit,recognizes C fit]
  unfold d
  omega

end Budget
end Collatz.Separation
