import Collatz.ThreeDates

/-!
# One test and the exact length of the run

`Multiplier.TwoRun` asks whether there is a record
attained with two falls, followed by $L$ further
records, all of them missed including the first.
The finite test (`Multiplier.secondTest`) uses
$N-1$, at most $k+2$ rival rows, and a divisibility
test on the proposed height. The theorem
`Multiplier.second_test` proves necessity and
sufficiency. There is no inverse search in the test.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y z L : Nat}

variable {k u : Nat}

def TwoRun (N t L : Nat) :=
  (∃ x<N, falls t x=2 ∧ TableRecord N t (walk t x)) ∧ MissedRun N t L

def secondTest (N k t L : Nat) :=
  let y := walk t (N-1)
  8≤N ∧ k+4≤t ∧ falls t (N-1)=2 ∧ 3^k≤y ∧ clearThree N k (t-(k+4)) y ∧
  2^L ∣ y+1

instance (N k t L : Nat) : Decidable (secondTest N k t L) := by
  unfold secondTest
  infer_instance

theorem second_test (l : 2^k≤N) (h : N<2^(k+1)) :
    TwoRun N t L ↔ secondTest N k t L := by
  have := Nat.two_pow_pos k
  have e : N-1+1=N := by omega
  have b : N-1<N := by omega
  constructor
  · rintro ⟨⟨x,c,f,p⟩,g⟩
    obtain ⟨z,m,a⟩ := g 0 (Nat.zero_le _)
    have r : z=walk t x := Nat.le_antisymm (p.2.1 _ m.1) (m.2.1 _ p.1)
    subst z
    have w : ¬Predicted N t (walk t x) := a
    have d := few_size c p (by omega) w
    have z := (short_record c p (by omega)).mp w
    have eq : x=N-1 := by omega
    subst x
    have u := (two_wait l h e f p).1
    have r' : t=k+2+(t-(k+4))+2 := by omega
    obtain ⟨j,s⟩ := (two_record l h d e r' f).mp p
    exact ⟨d,u,f,j,s,(few_run b p (by omega) w).mp g⟩
  rintro ⟨d,u,f,j,s,m⟩
  have r : t=k+2+(t-(k+4))+2 := by omega
  have p := (two_record l h d e r f).mpr ⟨j,s⟩
  have w := (short_record b p (by omega)).mpr ⟨e,by omega⟩
  exact ⟨⟨_,b,f,p⟩,(few_run b p (by omega) w).mpr m⟩

theorem four_misses :
    (List.range 8).map (WordGrowth.candidate 7 1)=[510,169,283,359,239,159,447,127] ∧
    walk 11 111=1079 ∧ walk 12 111=1619 ∧ walk 13 111=2429 ∧ walk 14 111=3644 ∧
      TwoRun 112 11 3 ∧ ¬TwoRun 112 11 4 := by
  rw [second_test (N:=112) (k:=6) (by decide) (by decide),
    second_test (N:=112) (k:=6) (by decide) (by decide)]
  decide +kernel

/-!
## Exercise 45.1

**Statement.** For $N=112$, why does the run beginning at step
eleven contain exactly four records? What does the
proof need beyond iterating 111?

<details class="proof" markdown="1">
<summary>Solution</summary>

All eight possible rivals are outside the starting
table. The smallest is 127. The successive heights
are $1079,1619,2429,3644$.
Since $1080=2^3\cdot135$, the first three steps
after 1079 are rises. The missing part is to show
that 1079 beats earlier heights and the other rows
and that no other row can take over at the next
step. The three-date test and the same-row argument
do both (`Multiplier.four_misses`). A later isolated
miss is a separate question.

</details>
-/

end Collatz.Multiplier
