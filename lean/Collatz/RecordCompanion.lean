import Collatz.DelayedRecords

/-!
# A necessary condition for a late record

Take $k\ge2$ and $t>k$. An initial climb from a $k$-bit
start cannot last for $t$ steps. Suppose the column is
a strict record (`BandRecord.Fresh`) and $x$ wins.

**Theorem.** The first fall of $x$ is followed by a
rise. In particular $2x+1$ reaches the same record
in $t+1$ steps with the same number of rises.

Here is why the shortest-path argument works again.
If two falls followed the first run, the neighboring
start $(x-1)/2$ would arrive a step sooner. It may be
too small for the band. But $x-1$ belongs to the band
and spends its first step halving to that neighbor. It
would also win. An even winner is impossible because
the first step of every winner leaves the band upwards.

In terms of the binary expansion, write $x+1=2^r w$
with $w$ odd. The condition is $3^r w\equiv3\bmod4$.
For the largest start $2^k-1$ we have $r=k$ and $w=1$.
**In even bit lengths the largest start can never win
a strict record after time $k$.**
-/

namespace Collatz.InverseTime

open BandRecord WordGrowth

theorem no_even_winner {x k t : Nat} (hk : 0<k) (f : Fresh k t) (p : 0<t)
    (sz : bits k x) (a : walk t x=M k t) : x%2=1 := by
  have q := outside hk f sz a 1 (by decide) p
  change 2^k≤T x at q
  have := sz.2
  unfold T at q
  split at q <;> omega

theorem no_lower_record {x k t : Nat} (b : 2≤k) (f : Fresh k t) (p : 0<t)
    (sz : bits k x) (a : walk t x=M k t) :
    walk (t-1) ((x-1)/2) ≠ walk t x := by
  intro e
  have o := no_even_winner (by omega) f p sz a
  have even : 2 ∣ 2^(k-1) := Nat.pow_dvd_pow 2 (show 1≤k-1 by omega)
  have c : bits k (x-1) := by unfold bits at *;omega
  have g : walk t (x-1)=M k t := by
    rw [← a,← e,show walk t (x-1)=walk (t-1) (T (x-1)) from
       by rw [show t=t-1+1 by omega,Nat.add_sub_cancel];rfl]
    rw [T,ite_eq_left (by omega)]
  have := no_even_winner (by omega) f p c g
  omega

theorem final_rise {x k t : Nat} (hk : 0<k) (f : Fresh k (t+1))
    (sz : bits k x) (a : walk (t+1) x=M k (t+1)) : walk t x%2=1 := by
  have e := Nat.lt_of_le_of_lt ((maximum hk t).2 _ sz) (f t (by omega))
  rw [← a,show walk (t+1) x=T (walk t x) from orbit_succ T t x,T] at e
  split at e <;> omega

theorem record_fits {x k t r w : Nat} (b : 2≤k) (f : Fresh k t) (l : k<t)
    (sz : bits k x) (a : walk t x=M k t)
    (e : x+1=2^r*w) (o : w%2=1) : r+2≤t := by
  have wpos : 0<w := by omega
  have q : r≤k := by
    have m := Nat.le_mul_of_pos_right (2^r) wpos
    have := sz.2
    apply Nat.le_of_not_gt
    intro z
    have := Nat.pow_lt_pow_right (by decide : 1<2) z
    omega
  by_cases v : t=r+1
  · subst t
    have p := final_rise (by omega) f sz a
    have h := odd_run_shift e
    have i : 3^r*w%2=1 := by rw [Nat.mul_mod,odd_three_pow,o]
    omega
  omega

theorem first_fall_rule {x k t r w : Nat} (b : 2≤k) (f : Fresh k t) (l : k<t)
    (sz : bits k x) (a : walk t x=M k t) (e : x+1=2^r*w) (o : w%2=1) :
    (3^r*w)%4=3 ∧ walk r x%2=0 ∧ walk (r+1) x%2=1 := by
  have h := record_fits b f l sz a e o
  have p := no_even_winner (by omega) f (by omega) sz a
  have z : 0<r := by
    cases r with
    | zero => simp at e;omega
    | succ r => omega
  have c : (3^r*w)%4=3 := by
    rcases adjacent_merger e o z with q|q
    · apply False.elim
      have n := no_lower_record b f (by omega) sz a
      have d := lower_count e o z ((adjacent_lower_iff e o z).mp q)
      have g := (keep_suffix q.symm d (t-(r+2))).1
      rw [show r+1+(t-(r+2))=t-1 by omega,show r+2+(t-(r+2))=t by omega] at g
      exact n g
    exact (adjacent_upper_iff e o).mp q
  have u := odd_run_shift e
  have v := (after_first e o).2
  exact ⟨c,by omega,by omega⟩

theorem record_companion {x k t : Nat} (b : 2≤k) (f : Fresh k t) (l : k<t)
    (sz : bits k x) (a : walk t x=M k t) :
    Arrives (oddCount t x) (M k t) (t+1) (2*x+1) := by
  obtain ⟨r,w,e,o⟩ := split_twos_odd (show 0<x+1 by omega)
  have h := record_fits b f l sz a e o
  have c := (first_fall_rule b f l sz a e o).1
  have v := keep_suffix ((adjacent_upper_iff e o).mpr c).symm (upper_count e o c) (t-(r+2))
  rw [show r+3+(t-(r+2))=t+1 by omega,show r+2+(t-(r+2))=t by omega,a] at v
  exact ⟨by omega,v⟩

theorem even_band {k t : Nat} (b : 2≤k) (f : Fresh k t) (l : k<t) (v : k%2=0) :
    walk t (2^k-1) < M k t := by
  have p := Nat.two_pow_pos k
  have s : bits k (2^k-1) := by
    have := Nat.pow_lt_pow_right (by decide : 1<2) (show k-1<k by omega)
    unfold bits
    omega
  have q := (maximum (k:=k) (by omega) t).2 _ s
  apply Nat.lt_of_le_of_ne q
  intro a
  have e : 2^k-1+1=2^k*1 := by omega
  have g := (first_fall_rule b f l s a e (by decide)).1
  rw [Nat.mul_one,show k=2*(k/2) by omega,Nat.pow_mul,Nat.pow_mod,
    show (3^2)%4=1 by decide,Nat.one_pow] at g
  contradiction

/-!
## Pick the starting residue as well

For a late record the original $x$ begins with two rises,
and we know the companion $2x+1$ exists. The old six-bit
constructions now work **together**. Append one of

* 010101 (21),
* 100011 (35),
* 110001 (49).

These suffixes have all three residues modulo three.
Since the old digits are identical, the new starts also
have all three residues. Each reaches the record at the
same extra cost of six. Appending 01 to all three keeps
the conclusion for any larger even delay.
-/

theorem record_double {x k t : Nat} (b : 2≤k) (f : Fresh k t) (l : k<t)
    (sz : bits k x) (a : walk t x=M k t) : x%4=3 ∧ 2≤oddCount t x := by
  have z : 1<x := Nat.lt_of_le_of_lt (Nat.le_refl 1)
    (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2)
      (show 0<k-1 by omega)) sz.1)
  have q (i : Nat) (p : 0<i) (g : i≤2) : x≤walk i x :=
    Nat.le_trans (Nat.le_of_lt sz.2) (outside (by omega) f sz a i p (by omega))
  have r := stays_two z (q 1 (by decide) (by decide)) (q 2 (by decide) (by decide))
  refine ⟨r,?_⟩
  rw [show t=2+(t-2) by omega,oddCount_add,(two_rises r).2]
  omega

theorem six_suffixes {x k t : Nat} (b : 2≤k) (f : Fresh k t) (l : k<t)
    (sz : bits k x) (a : walk t x=M k t) :
    Arrives (oddCount t x) (M k t) (t+6) (64*x+21) ∧
    Arrives (oddCount t x) (M k t) (t+6) (64*x+35) ∧
    Arrives (oddCount t x) (M k t) (t+6) (64*x+49) := by
  obtain ⟨r,u⟩ := record_double b f l sz a
  have p : Arrives (oddCount t x) (M k t) t x := ⟨by omega,a,rfl⟩
  have z : 0<oddCount t x := by omega
  have q := record_companion b f l sz a
  rw [show 64*x+21=4*(4*(4*x+1)+1)+1 by omega, show 64*x+49=32*(2*x+1)+17 by omega]
  exact ⟨((p.two z).two z).two z,p.six (by omega) r,q.five (by omega) (by omega)⟩

theorem all_trits {x k t : Nat} (b : 2≤k) (f : Fresh k t) (l : k<t)
    (sz : bits k x) (a : walk t x=M k t) (n j : Nat) :
    ∃ v, ExtendsBits x (6+2*n) v ∧ v%3=j%3 ∧
      Arrives (oddCount t x) (M k t) (t+(6+2*n)) v := by
  induction n generalizing j with
  | zero =>
    obtain ⟨p,q,r⟩ := six_suffixes b f l sz a
    rcases (show (64*x+21)%3=j%3 ∨ (64*x+35)%3=j%3 ∨ (64*x+49)%3=j%3 by
      rw [Nat.add_mod,Nat.add_mod (64*x) 35,Nat.add_mod (64*x) 49]
      have u : (64*x)%3=0 ∨ (64*x)%3=1 ∨ (64*x)%3=2 := by omega
      rcases u with u|u|u <;> rw [u] <;> omega)
      with u|u|u
    · exact ⟨_,by unfold ExtendsBits Fibers.inBlock;omega,u,p⟩
    · exact ⟨_,by unfold ExtendsBits Fibers.inBlock;omega,u,q⟩
    · exact ⟨_,by unfold ExtendsBits Fibers.inBlock;omega,u,r⟩
  | succ n ih =>
    obtain ⟨v,e,g,q⟩ := ih (j+2)
    have := (record_double b f l sz a).2
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc t]
    exact ⟨_,e.two,by omega,q.two (by omega)⟩

end Collatz.InverseTime
