import Collatz.DigitShadow

/-!
# Building the class in one pass

A direct implementation of `Digit.encode` goes back to
the start to compute each new reading. We can instead keep
four integers (`Digit.State`). At time $t$ store the chosen
representative $x$, the current exact value $y=T^t(x)$,
the factor $a=3^h$ and the next place $p=2^{b+t}$.

To prescribe digit $u$, choose $d=0$ if $y$ already shows
that digit and $d=1$ if it must change. The corrected
value is $z=y+2^b a d$. Update the four numbers at once
(`Digit.push`).
$$
       (x,y,a,p)\mapsto (x+pd,T(z),a\,3^{z\bmod 2},2p).
$$
Lean proves the invariant (`Digit.stream_ok`). This is a
constant number of **growing integers**. After $t$ steps
they occupy $O(b+t)$ bits altogether. The user can supply
digits as a stream. No list of earlier trajectories is
required. Choosing the initial digit of $r$ followed by
zeros gives the machine class (`Digit.stream_seed`).
-/

namespace Collatz.Digit

structure State where
  input : Nat
  current : Nat
  gain : Nat
  place : Nat

def push (b u : Nat) (s : State) : State :=
  let d := (u + bit b s.current)%2
  let z := s.current + 2^b*(s.gain*d)
  ⟨s.input+s.place*d,T z,s.gain*3^(z%2),2*s.place⟩

def run (b r : Nat) (u : Nat → Nat) : Nat → State
  | 0 => ⟨r%2^b,r%2^b,1,2^b⟩
  | t+1 => push b (u t) (run b r u t)

theorem stream_ok (b r : Nat) (u : Nat → Nat) (t : Nat) :
    let s := run b r u t
    s.input = encode b r u t ∧ s.current = walk t s.input ∧
      s.gain = 3^oddCount t s.input ∧ s.place = 2^(b+t) := by
  induction t with
  | zero => simp [run,encode,walk,orbit,oddCount]
  | succ t ih =>
    let s := run b r u t
    let d := (u t + bit b s.current)%2
    have eq : s.input + s.place*d = encode b r u (t+1) := by
      change _ = encode b r u t + 2^(b+t)*((u t+bit b (walk t (encode b r u t)))%2)
      unfold d s
      rw [ih.2.1,ih.1,ih.2.2.2]
    have e : s.input + s.place*d = s.input + 2^t*(2^b*d) := by
      have a : s.place=2^(b+t) := ih.2.2.2
      rw [a,Nat.add_comm b t,Nat.pow_add,Nat.mul_assoc]
    have c : s.current + 2^b*(s.gain*d) = walk t (s.input+s.place*d) := by
      rw [e,(walk_lift ..).1,Nat.mul_left_comm (2^b)]
      have a : s.gain=3^oddCount t s.input := ih.2.2.1
      have v : s.current=walk t s.input := ih.2.1
      rw [a,v]
    change (push b (u t) s).input = _ ∧ _
    refine ⟨eq,?_,?_,?_⟩
    · change T (s.current+2^b*(s.gain*d)) = walk (t+1) (s.input+s.place*d)
      rw [walk,orbit_succ,c]
    · change s.gain*3^((s.current+2^b*(s.gain*d))%2) = 3^oddCount (t+1) (s.input+s.place*d)
      rw [c,oddCount_add,Nat.pow_add]
      simp only [oddCount,Nat.add_zero]
      rw [e,(walk_lift ..).2]
      have a : s.gain=3^oddCount t s.input := ih.2.2.1
      rw [a]
    · change 2*s.place = 2^(b+(t+1))
      have a : s.place=2^(b+t) := ih.2.2.2
      rw [a,← Nat.add_assoc,Nat.pow_succ']

theorem stream_seed {b r : Nat} (size : r < 2^(b+1)) (t : Nat) :
    let x := (run b r (trail b r) (t+1)).input
    x < 2^((b+1)+t) ∧ shadow (b+1) t r x := by
  dsimp only
  rw [(stream_ok ..).1]
  exact ⟨seed_lt ..,(class_iff size ..).mp (Nat.mod_eq_of_lt (seed_lt ..))⟩

end Collatz.Digit
