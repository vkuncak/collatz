import Collatz.StreamSmallTables
import Collatz.Ternary

/-!
# Selecting a high part at a prescribed deadline

Now let the high bits range freely *before* letting the
deadline grow. Read $d$ bits first and write $t$ for the
remaining time. At the cut we have an arithmetic column
$c+3^h q$ with $0\le h\le d$. We want a high part $q$
giving $2^s a$ in this column, where

* $a$ is 1 or 5, so it is at 1 at every even time from 4,
* $s+r=t$, with $r$ even and $r\ge d+4$,
* $s\ge4r$, so the [isolation theorem](Chapter79.html)
  will apply.

Take $R=d+4+2\cdot3^d$ and assume $t\ge5R$. Choose $a$
so that $2^t a$ agrees with $c$ modulo 3. The two choices
of $a$ give the two possible unit residues. Find an $s$ in
the interval starting at $t-R$ of length $2\cdot3^d$
by [rotating powers](Chapter11.html) modulo $3^{d+1}$.
Agreement modulo 3 guarantees that $t-s$ is even.
For $h=0$ we can prescribe the unit 1 in place of $c$
because the actual modulus is 1.
-/

namespace Collatz.Basin

def reserve (d : Nat) := d+4+2*3^d

variable {d t c h r a s : Nat}

theorem pick_unit (u : c%3≠0) (t : Nat) :
    ∃ a, (a=1 ∨ a=5) ∧ (2^t*a)%3=c%3 := by
  have z := Cuts.binary_unit t
  by_cases e : 2^t%3=c%3
  · exact ⟨1,.inl rfl,by simpa using e⟩
  refine ⟨5,.inr rfl,?_⟩
  rcases (show 2^t%3=1 ∨ 2^t%3=2 by omega) with b|b <;> omega

theorem match_parity (u : a%3≠0) (e : (2^s*a)%3=(2^(s+r)*a)%3) : r%2=0 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
   match r with
   | 0 => rfl
   | 1 =>
    have n := Ternary.unit s a u
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    omega
   | r+2 =>
    rw [← Nat.add_assoc,Nat.pow_add,Nat.mul_comm _ (2^2),Nat.mul_assoc] at e
    have b := ih r (by omega) (by omega)
    omega

theorem timed (v : a=1 ∨ a=5) (p : 4≤r) (e : r%2=0) : Exact r a := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
   match r with
   | 0 | 1 => omega
   | r+2 =>
    by_cases k : 4≤r
    · exact (alternates (ih r (by omega) k (by omega))).1
    have l : r=2 := by omega
    rcases v with rfl|rfl <;> subst r <;> decide

theorem rotate_at (u : c%3≠0) (l : 5*reserve d≤t) :
    ∃ s r a, s+r=t ∧ d+4≤r ∧ 4*r≤s ∧ (a=1 ∨ a=5) ∧ Exact r a ∧
      (2^s*a)%3^(d+1)=c%3^(d+1) := by
  obtain ⟨a,v,e⟩ := pick_unit u t
  have unit : a%3≠0 := by omega
  let b := t-reserve d
  obtain ⟨j,m,p⟩ := Ternary.log_exists d c (2^b*a) u (Ternary.unit _ _ unit)
  rw [← Nat.mul_assoc,← Nat.pow_add] at p
  let s := j+b
  let r := t-s
  have fit : s+r=t ∧ d+4≤r ∧ 4*r≤s := by
    unfold r s b
    unfold reserve at *
    omega
  have q := congrArg (fun x => x%3) p
  have div : 3 ∣ 3^(d+1) := Nat.dvd_trans (by decide : 3 ∣ 3^1)
    (Nat.pow_dvd_pow _ (by omega))
  simp only [Nat.mod_mod_of_dvd _ div] at q
  have even : r%2=0 := match_parity (s:=s) unit (by rw [fit.1,e];exact q)
  exact ⟨s,r,a,fit.1,fit.2.1,fit.2.2,v,timed v (by omega) even,p⟩

end Collatz.Basin
