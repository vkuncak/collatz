import Collatz.BinaryDelays
import Collatz.BandRecord

/-!
# Replay a record with more bits and more time

A shortest path to a fixed target is one inverse problem.
A [new record in a band](results.html#r-band-record)
is a different condition. A record at time $t$ means that
$M(k,t)$ strictly exceeds every earlier column maximum for
$k$-bit starts (`BandRecord.Fresh`). Can we see its winning
trajectory again among longer binary strings?

Yes. Suppose $t\ge4$ and $x$ wins. Each $d\ge6$ allows us
to append $d$ bits in two ways giving odd starts with
different residues modulo three. By time $4+d$ both have
reached $T^4(x)$ with the same number of rises as $x$
used in the first four steps. In particular both reach
the old record at time $t+d$. Larger values may occur in
the new band.

The proof uses a local condition. At times one, two
and four the original start has not gone down. For
$x>1$, this leaves only two types of beginning.
Either there are three rises or the first four steps
are rise, rise, fall, rise. Both cases allow our
six-bit and seven-bit constructions.
-/

namespace Collatz.InverseTime

open WordGrowth BandRecord

theorem stays_two {x : Nat} (p : 1<x) (a : x≤walk 1 x) (b : x≤walk 2 x) :
    x%4=3 := by
  change x≤T x at a
  change x≤T (T x) at b
  unfold T at *
  split at a <;> split at b <;> split at b <;> omega

theorem stays_four {x : Nat} (p : 1<x) (a : x≤walk 1 x) (b : x≤walk 2 x)
    (c : x≤walk 4 x) : x%8=7 ∨ x%16=11 := by
  have z := stays_two p a b
  by_cases e : x%8=7
  · exact Or.inl e
  have q : walk 4 x = T (T ((9*x+5)/4)) := by
    rw [show walk 4 x=T (T (walk 2 x)) from
      show walk 4 x=walk 2 (walk 2 x) from orbit_add T 2 2 x,(two_rises z).1]
  rw [q] at c
  unfold T at c
  split at c <;> split at c <;> omega

theorem three_in_four {x : Nat} (p : x%8=7 ∨ x%16=11) : 3≤oddCount 4 x := by
  have z := (two_rises (show x%4=3 by omega))
  rw [show 4=2+2 from rfl,oddCount_add,z.1,z.2,oddCount,oddCount,oddCount]
  unfold T
  split <;> omega

theorem delayed_four {x d : Nat} (p : x%8=7 ∨ x%16=11) (l : 6≤d) :
    TwoExtensions (oddCount 4 x) (walk 4 x) 4 x d := by
  have a : Arrives (oddCount 4 x) (walk 4 x) 4 x := ⟨by omega,rfl,rfl⟩
  have k := three_in_four p
  rcases p with b|b
  · exact triple_bits a k (by omega) l
  have e : x+1=2^2*(x/4+1) := by omega
  have w : (x/4+1)%2=1 := by omega
  have o : 3^2*(x/4+1)%4=3 := by omega
  exact companion_bits a (by omega)
    ⟨by omega,((adjacent_upper_iff e w).mpr o).symm,upper_count e w o⟩ l

theorem ExtendsBits.bits {x d u k : Nat} (p : ExtendsBits x d u)
    (hk : 0<k) (b : WordGrowth.bits k x) : WordGrowth.bits (k+d) u := by
  constructor
  · rw [show k+d-1=d+(k-1) by omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ b.1) p.1
  · rw [Nat.add_comm,Nat.pow_add]
    exact Nat.lt_of_lt_of_le p.2 (Nat.mul_le_mul_left _ b.2)

theorem Arrives.replay {x d v : Nat}
    (a : Arrives (oddCount 4 x) (walk 4 x) (4+d) v) (t : Nat) (l : 4≤t) :
    Arrives (oddCount t x) (walk t x) (t+d) v := by
  have b := keep_suffix a.2.1 a.2.2 (t-4)
  rw [show 4+d+(t-4)=t+d by omega,show 4+(t-4)=t by omega] at b
  exact ⟨a.1,b⟩

theorem record_start {x k t : Nat} (hk : 0<k) (f : Fresh k t) (sz : bits k x)
    (a : walk t x=M k t) (l : 4≤t) : x%8=7 ∨ x%16=11 := by
  have q (i : Nat) (p : 0<i) (g : i≤4) : x<walk i x :=
    Nat.lt_of_lt_of_le sz.2 (outside hk f sz a i p (by omega))
  have z : 1<x := by
    have u := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sz.1
    by_cases e : x=1
    · subst x
      exact False.elim (Nat.lt_irrefl 1 (show 1<1 from q 2 (by decide) (by decide)))
    omega
  exact stays_four z (Nat.le_of_lt (q 1 (by decide) (by decide)))
    (Nat.le_of_lt (q 2 (by decide) (by decide))) (Nat.le_of_lt (q 4 (by decide) (by decide)))

theorem record_extensions {x k t d : Nat} (hk : 0<k) (f : Fresh k t) (sz : bits k x)
    (a : walk t x=M k t) (l : 4≤t) (b : 6≤d) :
    TwoExtensions (oddCount t x) (M k t) t x d := by
  obtain ⟨u,v,q,r,p,g,w⟩ := delayed_four (record_start hk f sz a l) b
  rw [← a]
  exact ⟨u,v,q,r,p,g.replay t l,w.replay t l⟩

theorem unit_replay {x k t d : Nat} (hk : 0<k) (f : Fresh k t) (sz : bits k x)
    (a : walk t x=M k t) (l : 4≤t) (b : 6≤d) :
    ∃ v, bits (k+d) v ∧ ExtendsBits x d v ∧ v%2=1 ∧ v%3≠0 ∧
      (∀ s, 4≤s → walk (s+d) v=walk s x ∧ oddCount (s+d) v=oddCount s x) ∧
      walk (t+d) v=M k t := by
  obtain ⟨v,g,p,q⟩ := (delayed_four (record_start hk f sz a l) b).unit
  exact ⟨v,g.bits hk sz,g,q.1,p,fun s e => (q.replay s e).2,(q.replay t l).2.1.trans a⟩

/-!
## A record after the initial climb

Take five-bit starts. The maximum at step five is 242.
At time 14 we have a new record $M(5,14)=350$ from 31.
For six extra bits take the suffixes 010101 and 100011,
giving 2005 and 2019. At time 10 both are at 161,
the fourth iterate of 31. At time 20 they are at 350.
The first is prime to three and the second is divisible
by three.
-/

theorem record_example : Fresh 5 14 ∧ M 5 14=350 ∧ walk 14 31=350 ∧
    walk 4 31=161 ∧ walk 10 2005=161 ∧ walk 10 2019=161 ∧
    walk 20 2005=350 ∧ walk 20 2019=350 := by
  constructor
  · have tab : ∀ i : Fin 14, M 5 i.val < M 5 14 := by decide +kernel
    exact fun i p => tab ⟨i,p⟩
  · decide +kernel

end Collatz.InverseTime
