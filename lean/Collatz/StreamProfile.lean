import Collatz.StreamMass

/-!
# How much information do the counts retain?

Think of $3^h/2^d$ as the multiplier accumulated so far.
A continuation with $m$ rises in its first $i$ steps asks if
this multiplier reaches $2^i/3^m$. Call the answers to all
these comparisons for $0\le m\le i\le r$ the **profile**
(`Survival.Profile`).

A larger initial multiplier can only allow more continuations.
If two valid initial states have equal counts at a given
horizon, this monotonicity forces equality separately for
each first step. Repeating recovers the whole profile.
Conversely equal profiles give equal counts. In particular
the single count at the last horizon determines the counts
for every shorter horizon.
-/

namespace Collatz.Survival

def Weaker (r d h e g : Nat) :=
  ∀ i, i≤r → ∀ m, m≤i → Good (d+i) (h+m) → Good (e+i) (g+m)

def Profile (r d h e g : Nat) := Weaker r d h e g ∧ Weaker r e g d h

variable {r d h e g i m : Nat}

theorem rise (p : Good d h) : Good (d+1) (h+1) := by
  unfold Good at *
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

theorem positive : 0<number r d h ↔ Good d h := by
  induction r generalizing d h with
  | zero => unfold Good; rw [number]; split <;> omega
  | succ r ih =>
    by_cases p : 2^d≤3^h
    · have := (ih (d:=d+1) (h:=h+1)).mpr (rise p)
      exact ⟨fun _ => p,fun _ => by rw [number,ite_eq_left p];omega⟩
    · simp [number,p,Good]

theorem weaker (le : 3^h*2^e≤3^g*2^d) : Weaker r d h e g := by
  intro j _ b _ p
  unfold Good at *
  rw [Nat.pow_add,Nat.pow_add] at p ⊢
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  calc
    _ = 2^e*(2^d*2^j) := Nat.mul_left_comm ..
    _ ≤ 2^e*(3^h*3^b) := Nat.mul_le_mul_left _ p
    _ = 3^h*2^e*3^b := by ac_rfl
    _ ≤ 3^g*2^d*3^b := Nat.mul_le_mul_right _ le
    _ = _ := by ac_rfl

theorem Weaker.next (w : Weaker (r+1) d h e g) {b : Nat} (digit : b≤1) :
    Weaker r (d+1) (h+b) (e+1) (g+b) := by
  intro j l a p
  have q := w (1+j) (by omega) (b+a) (by omega)
  simpa only [Nat.add_assoc] using q

theorem Weaker.le (w : Weaker r d h e g) : number r d h≤number r e g := by
  induction r generalizing d h e g with
  | zero =>
    have a : 2^d≤3^h → 2^e≤3^g := w 0 (by omega) 0 (by decide)
    rw [number,number]
    split <;> split <;> omega
  | succ r ih =>
    have a : 2^d≤3^h → 2^e≤3^g := w 0 (by omega) 0 (by decide)
    rw [number,number]
    split
    · next p =>
      rw [ite_eq_left (a p)]
      exact Nat.add_le_add (ih (w.next (b:=0) (by decide))) (ih (w.next (b:=1) (by decide)))
    · exact Nat.zero_le _

theorem Weaker.reverse (w : Weaker r d h e g) (ok : Good d h)
    (same : number r d h=number r e g) : Weaker r e g d h := by
  induction r generalizing d h e g with
  | zero =>
    intro i l m u _
    have : i=0 := by omega
    have : m=0 := by omega
    subst i
    subst m
    exact ok
  | succ r ih =>
    have p : 2^d≤3^h := ok
    have q : 2^e≤3^g := w 0 (by omega) 0 (by decide) ok
    have lo := w.next (b:=0) (by decide)
    have hi := w.next (b:=1) (by decide)
    simp only [Nat.add_zero] at lo
    have l := lo.le
    have u := hi.le
    rw [number,number,ite_eq_left p,ite_eq_left q] at same
    intro i a m b hit
    cases i with
    | zero =>
      have : m=0 := by omega
      subst m
      exact ok
    | succ i =>
      rw [show d+(i+1)=d+1+i by omega]
      rw [show e+(i+1)=e+1+i by omega] at hit
      cases m with
      | zero =>
        have first : Good (e+1) g :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ i)) hit
        have z := positive (r:=r) |>.mpr first
        have small : Good (d+1) h := positive (r:=r) |>.mp (by omega)
        exact ih lo small (by omega) i (by omega) 0 (by omega) hit
      | succ m =>
        rw [show h+(m+1)=h+1+m by omega]
        rw [show g+(m+1)=g+1+m by omega] at hit
        exact ih hi (rise ok) (by omega) i (by omega) m (by omega) hit

theorem profile_iff (ok : Good d h) (valid : Good e g) :
    number r d h=number r e g ↔ Profile r d h e g := by
  constructor
  · intro same
    rcases Nat.le_total (3^h*2^e) (3^g*2^d) with l|l
    · exact ⟨weaker l,(weaker l).reverse ok same⟩
    exact ⟨(weaker l).reverse valid same.symm,weaker l⟩
  · rintro ⟨u,v⟩
    exact Nat.le_antisymm u.le v.le

theorem earlier (ok : Good d h) (valid : Good e g)
    (same : number r d h=number r e g) (l : i≤r) : number i d h=number i e g := by
  obtain ⟨a,b⟩ := (profile_iff ok valid).mp same
  exact (profile_iff ok valid).mpr ⟨fun j p => a j (by omega),fun j p => b j (by omega)⟩

end Collatz.Survival
