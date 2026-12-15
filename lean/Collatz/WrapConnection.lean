import Collatz.WrapMaximum
import Collatz.TwelveMask
import Collatz.QuietTest

/-!
# Returning to exact trajectories

Look again at the nine-bit cycle from 47. Its fourteen
steps include ten odd inputs. On exact integers the
same parities would multiply the initial contribution
by $3^{10}/2^{14}>3$. Can we keep the parities without
letting the integer wrap?

Yes, for as many laps as we specify. The starting value
changes. For one lap take $6291503$. The exact endpoint
is $22674991$ (`Quiet.exact9`). Both are 47 modulo 512.
Throughout this exact run, bit 8, worth 256, stays zero.
That is why the low nine bits trace the machine cycle.

**Theorem.** Consider exact runs with bit $k$ zero
throughout, including both ends. Their gains $T^t(x)/x$
over positive starts are unbounded (`Quiet.Unbounded`)
if and only if $R_k$ has a lap of some length
$1\le p\le2^k$ whose odd count $h$ satisfies $3^h>2^p$
(`Wrap.expansion_iff`).

For the forward implication, stop at the first very high
value. The low digits must already have repeated, and
the last lap must expand. Conversely every finite number
of laps can be copied into the low digits of a suitable
positive integer. [Chapter 63](Chapter63.html) gives the
proof for any prescribed finite set of zero bits.

Thus **bit 8** can stay clear during arbitrarily large
gains (`Wrap.from47`). For **bit 31** the gains are
bounded. Otherwise a 32-bit lap would expand and
overflow, contradicting termination (`Wrap.blocked`,
`Wrap.terminates32`). This reasoning leaves open what
happens for **bit 63**.

## Where the two maps meet again

* [Chapter 44](Chapter44.html) bounds the *whole*
  exact trajectory from starts through $2^{32}$.
  This gives all-time agreement at 64 bits (`Wrap.same64`).
* [Chapters 52](Chapter52.html) and [53](Chapter53.html)
  count how often one digit must appear and explain
  which exact starts reproduce a specified machine trace.
* [Chapter 58](Chapter58.html) distinguishes a cycle
  caused by overflow from a small cycle that already
  exists for exact $T$. Either one would matter to a
  termination proof.
* [Chapters 61](Chapter61.html) and [62](Chapter62.html)
  explain how to vary the width and what a missing bit on
  a lap tells us about a smaller machine.

**Open question.** Does every unsigned 64-bit input
reach 0 or 1? The bounds and the finite period search
in this chapter leave this unresolved.
-/

namespace Collatz.Wrap

theorem expansion_iff (k : Nat) :
    Quiet.Unbounded k ↔
      ∃ r<2^k, ∃ p>0, p≤2^k ∧ orbit (reduced k) p r=r ∧ 2^p<3^odds (k+1) p r := by
  constructor
  · intro g
    obtain ⟨x,s,t,z,a⟩ := g (3^(2^k))
    obtain ⟨u,l,h,f⟩ := Twelve.extract s z a
    obtain ⟨r,b,w⟩ := f k (Nat.le_refl _) z
    have p := (Twelve.grows h b w).1
    refine ⟨r,?_,u.length,p,l,b,by rw [odds,w];exact h⟩
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    rw [← b,e,orbit_succ]
    exact lower
  rintro ⟨r,_,p,l,_,b,g⟩ K
  have h : orbit (Overflow.machine k) p r = r := b
  obtain ⟨y,s,t,d,e⟩ := Twelve.duplicate l h g (K+1) (by omega)
  have m := (Width.compare (Nat.le_refl _) l h).mp ⟨r,by rwa [letters],by rw [letters]⟩
  exact ⟨y,s,t,(e k (Nat.le_refl _)).mpr m,
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) s) d⟩

theorem from47 : Quiet.Unbounded 8 := by
  refine (expansion_iff _).mpr ⟨47,by decide,14,?_⟩
  decide +kernel

theorem blocked {k : Nat} (done : AllExit k) : ¬Quiet.Unbounded k := by
  intro g
  obtain ⟨r,_,p,l,_,lap,h⟩ := (expansion_iff k).mp g
  have a : 0<Overflow.count k p r := by
    apply Nat.pos_of_ne_zero
    intro z
    exact Nat.lt_asymm (Overflow.no_loss l lap z).1 h
  exact (show Quiet.Wraps k from ⟨r,p,l,lap,a⟩).bad ((all_exit k).mp done)

end Collatz.Wrap
