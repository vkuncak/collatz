import Collatz.StreamSieve

/-!
# How many nodes and which obligations?

At layer $d$ use a slot for each possible pair $(h,r)$.
There are at most $(d+1)3^j$ slots (`Obdd.layer_bound`).
Paths reaching the same slot after passing the tests give
the same answer for every subsequent parity word. A test
that has failed anywhere leads directly to the false
terminal. Thus the total number of internal nodes is at
most $3^j k(k+1)/2$, before merging equal subgraphs.

For the proof by induction take $k\le447$. It suffices
to show convergence of the accepted starts from $2^{16}$
up to the desired limit below $2^k$. A least counterexample
must pass these tests by the [inverse certificate](Chapter56.html).
The kernel has already checked the smaller interval.
We may also stop the diagram earlier and require an
additional test on the start itself.
-/

namespace Collatz.Obdd

open Competitor DropScan

def slot (j : Nat) (s : Memory) := 3^j*s.rises+s.residue

variable {j d x y k n p : Nat} {s : Memory}

theorem room (j d x : Nat) : (snapshot j d x).residue<3^j := by
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<3)))
    (Nat.pow_le_pow_right (by decide) (Nat.min_le_left j _))

theorem layer_bound (j d x : Nat) : slot j (snapshot j d x)<3^j*(d+1) := by
  have h := Nat.mul_le_mul_left (3^j) (Pairs.count_bound d x)
  have p := room j d x
  rw [slot,Nat.mul_succ]
  change 3^j*oddCount d x+_<_
  omega

theorem slot_eq (h : slot j (snapshot j d x)=slot j (snapshot j d y)) :
    snapshot j d x=snapshot j d y := by
  have r (v : Nat) : slot j (snapshot j d v)%3^j=(snapshot j d v).residue := by
    rw [slot,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (room ..)]
  have e := (r x).symm.trans ((congrArg (·%3^j) h).trans (r y))
  rw [slot,slot,e] at h
  have a := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) (Nat.add_right_cancel h)
  change Memory.mk (snapshot j d x).rises (snapshot j d x).residue =
    Memory.mk (snapshot j d y).rises (snapshot j d y).residue
  rw [a,e]

theorem common_test (h : slot j (snapshot j d x)=slot j (snapshot j d y)) :
    read j d (snapshot j d x)=read j d (snapshot j d y) := by rw [slot_eq h]

theorem screened_interval (l : k≤447) (lim : p≤75235)
    (test : ∀ x, 2^16≤x → x≤n → reward p x=0 → Screen j k x → Reaches T x 1) :
    ∀ x, 0<x → x≤n → Reaches T x 1 := by
  apply interval (p:=p) (j:=j) (a:=k) (b:=0) lim l
  exact fun x u v h => test x u v h.1 h.2.1

theorem check_words (l : k≤447) (size : n<2^k)
    (test : ∀ w : List Bool, w.length=k → 2^16≤address w → address w≤n →
      accepts j w=true → Reaches T (address w) 1) :
    ∀ x, 0<x → x≤n → Reaches T x 1 := by
  apply screened_interval (p:=0) (j:=j) l (by decide)
  intro x u v _ live
  obtain ⟨w,b,rfl⟩ := word_of_size (Nat.lt_of_le_of_lt v size)
  exact test w b u v ((at_address w j).mpr (by rwa [b]))

end Collatz.Obdd
