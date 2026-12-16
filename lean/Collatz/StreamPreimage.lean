import Collatz.StreamLanguages

/-!
# Adding a level without unfolding all its integers

Write $P(S)=\{x:T(x)\in S\}$. The two children of $P(S)$
are especially simple. On 0 we get the old state $S$ because
$T(2q)=q$. On 1 we get the question whether $3q+2\in S$.
To compute this child, transform the old graph with a carry
$c$ that can have only the three values 0, 1 and 2.

Let $D_c(S)=\{q:3q+c\in S\}$ (`Basin.pull`). To read bit $b$
in this state, put $z=3b+c$. Pass bit $z\bmod2$ to $S$,
keep the new carry $\lfloor z/2\rfloor$ and repeat. The
reason is the identity
$$
       3(2q+b)+c=(z\bmod2)+2(3q+\lfloor z/2\rfloor).
$$
Remember each answer for the pair of an old state and a carry.
Thus one backwards step uses at most three transformations
per old state and one new root. Many of the answers agree.

The subgraph reachable via the 0 edge is exactly the previous
machine, down to its acceptance flags. The same reasoning
applies to the exceptional first step from $B_0$ to $B_1$.
-/

namespace Collatz.Basin

def pre (S : Question) : Question := fun x => S (T x)

def pull (S : Question) (c : Nat) : Question := fun q => S (c+3*q)

def Appears (S R : Question) := ∃ d x, x<2^d ∧ sectionAt S 2 d x=R

variable {S R U : Question} {x d b c n : Nat}

theorem even (S : Question) : child (pre S) 0=S := by
  funext q
  simp [child,sectionAt,pre,T]

theorem odd (S : Question) : child (pre S) 1=pull S 2 := by
  funext q
  change S (T (1+2*q))=S (2+3*q)
  congr 1
  unfold T
  split <;> omega

theorem advance (S : Question) (c b : Nat) :
    child (pull S c) b=pull (child S ((3*b+c)%2)) ((3*b+c)/2) := by
  funext q
  change S (c+3*(b+2*q))=S ((3*b+c)%2+2*((3*b+c)/2+3*q))
  congr 1
  omega

theorem stay (carry : c≤2) (bit : b<2) : (3*b+c)/2≤2 := by omega

theorem add_high (S : Question) (d x b : Nat) :
    child (sectionAt S 2 d x) b=sectionAt S 2 (d+1) (x+2^d*b) := by
  funext q
  simp only [child,sectionAt,Nat.pow_zero,Nat.mul_one,Nat.pow_succ,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]

theorem appears_self (S : Question) : Appears S S :=
  ⟨0,0,by decide,initial S 2⟩

theorem Appears.next (e : Appears S R) (small : b<2) : Appears S (child R b) := by
  obtain ⟨d,x,fit,rfl⟩ := e
  exact ⟨d+1,x+2^d*b,Pairs.extend fit (show b<2^1 from small),(add_high S d x b).symm⟩

theorem by_bits {P : Question → Prop} (start : P S)
    (closed : ∀ R, P R → ∀ b, b<2 → P (child R b)) (a : Appears S U) : P U := by
  obtain ⟨d,x,fit,rfl⟩ := a
  induction d generalizing x with
  | zero =>
    have : x=0 := by simp at fit;omega
    simpa [this,initial] using start
  | succ d ih =>
    have b := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr
      (show x<2*2^d by rwa [← Nat.pow_succ'])
    have k := closed _ (ih _ (Nat.mod_lt x (Nat.two_pow_pos d))) _ b
    rwa [add_high,Nat.mod_add_div] at k

theorem Appears.trans (e : Appears S R) (p : Appears R U) : Appears S U :=
  by_bits e (fun _ q _ bit => q.next bit) p

theorem old (S : Question) (p : Appears S U) : Appears (pre S) U := by
  have a := (appears_self (pre S)).next (b:=0) (by decide)
  rw [even] at a
  exact a.trans p

theorem old_exact (p : Appears (Exact n) U) : Appears (Exact (n+1)) U :=
  old _ p

theorem old_within (p : Appears (Within n) U) : Appears (Within (n+1)) U := by
  have e : child (Within (n+1)) 0=Within n := by
    funext q
    simpa [child,sectionAt] using propext (double n q)
  have a := (appears_self (Within (n+1))).next (b:=0) (by decide)
  rw [e] at a
  exact a.trans p

theorem update (p : Appears (pre S) U) :
    U=pre S ∨ Appears S U ∨ ∃ R c, Appears S R ∧ c≤2 ∧ U=pull R c := by
  refine by_bits (P:=fun V => V=pre S ∨ Appears S V ∨
      ∃ R c, Appears S R ∧ c≤2 ∧ V=pull R c) (.inl rfl) ?_ p
  rintro V (rfl|a|⟨R,c,a,l,rfl⟩) b bit
  · rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact .inr (.inl (by rw [even];exact appears_self _))
    · exact .inr (.inr ⟨S,2,appears_self _,by decide,odd _⟩)
  · exact .inr (.inl (a.next bit))
  · exact .inr (.inr ⟨_,_,a.next (Nat.mod_lt _ (by decide : 0<2)),stay l bit,advance _ _ _⟩)

end Collatz.Basin
