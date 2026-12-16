import Collatz.StreamRank

/-!
# A computable partner for each start

The exchange acts on words of rises and falls. We can turn it
into a function on ordinary low bits. Compute the parity word,
split it at the given time, perform the exchange and take the
[binary address](Chapter50.html) of the new word.
The address (`DropScan.address`) is the unique number below
$2^k$ realizing those $k$ parities.

This procedure (`OrderWalk.partner`) needs only the low
bits $x$. Use it unchanged for **every** starting block
$N2^k+x$ with positive $N$. The rank, the partner and the
time of its matching point are independent of $N$.

For example, at $k=5$ start at $54=32+22$ and mark time 2.
The path is $54,27,41,62,31,47$. Three heights exceed 41.
We have $L=01$ and $R=101$, with positive parts $1$ and
$11$. Both negative parts are $0$. Exchange gives $L'=101$
and $R'=01$. The new chronological word $10110$ has address
25. Starting at $57=32+25$ gives $57,86,43,65,98,49$.
At time 3 there are two heights above 65. Both starts give
three rises.
-/

namespace Collatz.OrderWalk

open ResidueProduct DropScan

def digits : Nat → Nat → Word
  | 0, _ => []
  | k+1, x => decide (x%2=1) :: digits k (T x)

def swapped (L R : Word) := path (exchange L R) (exchange R L)

def partner (k i x : Nat) :=
  let w := digits k x
  address (swapped (w.take i) (w.drop i).reverse)

variable {x k i N : Nat} {w : Word}

theorem digits_of (matchw : Coordinated.matchesWord x w) : digits w.length x=w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [Coordinated.matchesWord] at matchw
    rw [List.length_cons,digits,ih matchw.2,matchw.1]
    cases b <;> rfl

theorem digits_address (w : Word) : digits w.length (address w)=w :=
  digits_of (realizes_address w)

theorem marked (l : i≤k) (small : x<2^k) :
    ∃ L R, (path L R).length=k ∧ L.length=i ∧ address (path L R)=x := by
  obtain ⟨w,len,e⟩ := word_of_size small
  refine ⟨w.take i,(w.drop i).reverse,?_⟩
  rw [path,List.reverse_reverse,List.take_append_drop,List.length_take_of_le (by omega)]
  exact ⟨len,rfl,e⟩

theorem partner_eq (L R : Word) :
    partner (path L R).length L.length (address (path L R))=address (swapped L R) := by
  simp only [partner,digits_address]
  rw [path,List.take_left,List.drop_left,List.reverse_reverse]

theorem rises (N : Nat) (w : Word) :
    oddCount w.length (address w+2^w.length*N)=ones w := by
  simpa only [start,List.take_length] using follows N w w.length (Nat.le_refl _)

theorem rank_eq (sep : PowerGap.Separation) (pos : 0<N) (L R : Word) :
    rank (path L R).length (address (path L R)+2^(path L R).length*N) L.length=
      (exchange L R).length := by
  rw [new_time]
  exact actual sep (large pos _) (follows N (path L R))

theorem paired (sep : PowerGap.Separation) (pos : 0<N) (l : i≤k) (small : x<2^k) :
    let X := x+2^k*N
    let j := rank k X i
    let y := partner k i x
    j≤k ∧ y<2^k ∧ rank k (y+2^k*N) j=i ∧
      oddCount k (y+2^k*N)=oddCount k X ∧ partner k j y=x := by
  obtain ⟨L,R,rfl,rfl,rfl⟩ := marked l small
  dsimp only
  rw [rank_eq sep pos,partner_eq,swapped]
  have len := size_exchange L R
  refine ⟨by rw [new_time]; exact place_le ..,?_,?_,?_,?_⟩
  · rw [← len]
    exact address_lt _
  · rw [← len,rank_eq sep pos,involution]
  · rw [rises,← len,rises,ones_exchange]
  · rw [← len,partner_eq,swapped,involution,involution]

theorem example_pair :
    partner 5 2 22=25 ∧ rank 5 54 2=3 ∧ partner 5 3 25=22 ∧ rank 5 57 3=2 :=
  by decide +kernel

end Collatz.OrderWalk
