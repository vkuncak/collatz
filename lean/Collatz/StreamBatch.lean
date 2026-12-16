import Collatz.StreamFusion

/-!
# Splitting a word instead of repeating a wide step

Give a circuit the whole input at once. Start with $k$ low bits
of value $x$. We want a pair $(q,c)$ such that
$$
               T^k(x+2^k u)=qu+c
$$
for **every** high part $u$. The pair is
$(3^h,T^k(x))$ with $h$ rises.

Write $k=a+b$ and split $x=v+2^a y$. Ask the first circuit
for $(q,c)$ on $v$. Its result on the whole input has low
part $qy+c$. Split that number into $w+2^b t$ and ask the
second circuit for $(p,e)$ on $w$. The combined answer is
$$
                  (pq,pt+e).
$$
This costs three multiplications and two additions besides the
two smaller calls. Each call has just as many input bits as steps.

For example split $13$ into two pairs of bits. The low pair
is 1, yielding $(3,1)$. The intermediate number $3\cdot3+1=10$
has low pair 2 and high part 2. On 2 the second pair is
$(3,2)$. The result is $(9,8)$, so $T^4(16u+13)=9u+8$.
-/

namespace Collatz.Fusion

structure Result where
  q : Nat
  c : Nat
deriving DecidableEq, Repr

def direct (k x : Nat) : Result := ⟨3^oddCount k x,walk k x⟩

def Result.eval (v : Result) (u : Nat) := v.q*u+v.c

def merge (a b : Nat) (left right : Nat → Result) (x : Nat) : Result :=
  let u := left (x%2^a)
  let middle := u.eval (x/2^a)
  let v := right (middle%2^b)
  ⟨v.q*u.q,v.eval (middle/2^b)⟩

theorem lift (k x u : Nat) : (direct k x).eval u=walk k (x+2^k*u) := by
  rw [(walk_lift k x u).1,Nat.add_comm]
  rfl

theorem middle (a x : Nat) : (direct a (x%2^a)).eval (x/2^a)=walk a x := by
  rw [lift,Nat.mod_add_div]

theorem product (a b x : Nat) :
    merge a b (direct a) (direct b) x=direct (a+b) x := by
  have r (k y : Nat) : oddCount k (y%2^k)=oddCount k y := by
    have h := (walk_lift k (y%2^k) (y/2^k)).2
    rw [Nat.mod_add_div] at h
    exact h.symm
  simp only [merge,middle]
  simp only [direct,oddCount_add,r,Nat.pow_add,walk,orbit_add]
  rw [Nat.mul_comm]

/-- The leaf treats a single bit. A join sends low bits through
the left part first, then transforms the input to the right part. -/
inductive Plan where
  | bit
  | join (left right : Plan)
deriving Repr

def steps : Plan → Nat
  | .bit => 1
  | .join g h => steps g+steps h

def batch : Plan → Nat → Result
  | .bit, x => if x%2=0 then ⟨1,0⟩ else ⟨3,2⟩
  | .join g h, x => merge (steps g) (steps h) (batch g) (batch h) x

theorem correct (g : Plan) (x : Nat) (ok : x<2^steps g) : batch g x=direct (steps g) x := by
  induction g generalizing x with
  | bit =>
    change x<2 at ok
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> decide
  | join g h l r =>
    rw [steps,← product,batch]
    simp only [merge,l _ (Nat.mod_lt _ (Nat.two_pow_pos _)),r _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

def compute (g : Plan) (x : Nat) :=
  (batch g (x%2^steps g)).eval (x/2^steps g)

theorem all_inputs (g : Plan) (x : Nat) : compute g x=walk (steps g) x := by
  rw [compute,correct g _ (Nat.mod_lt _ (Nat.two_pow_pos _)),middle]

theorem doubled (g : Plan) (x : Nat) :
    compute (.join g g) x=walk (2*steps g) x := by
  rw [all_inputs,steps,Nat.two_mul]

end Collatz.Fusion
