import Collatz.Peak64

/-!
# Where does the inverse estimate go wrong?

Consider the row beginning at $x=D-1$. If a second
path reached its value at date $i$ by that date, it
could continue to $H$ by step 73. Uniqueness at the
end thus implies uniqueness at every earlier step
(`FallResidue.first64`), among starts below $N$.

There is a separate comparison against **all** possible
sources in the inverse test. The visit at step 73
has only two falls, so the [multiplier theorem](Chapter43.html)
gives the best possible multiplier. If a prefix lost
this comparison, a rival could take the same remaining
steps and still win at 73.

Consequently, to evaluate the inverse estimate
(`Multiplier.profileStart`) at any of the 74 dates
including zero, we can use the multiplier from this
one row. Lean checks the divisions. Through 21 the
estimate is $x$. From 22 through 73 it is $x+1$
(`FallResidue.predict64`). The height $H$ is missed
at the smallest winning cutoff and predicted at
every larger one.
-/

namespace Collatz.FallResidue

open FirstRows WordGrowth Multiplier

theorem same_prefix {N x t : Nat}
    (h : ∀ v<N, ∀ j≤t, walk j v=walk t x → v=x ∧ j=t) {i : Nat} (l : i≤t) :
    ∀ v<N, ∀ j≤i, walk j v=walk i x → v=x ∧ j=i := by
  intro v e j r a
  have w : walk (j+(t-i)) v=walk t x := by
    unfold walk at a ⊢
    rw [orbit_add,a,← orbit_add,Nat.add_sub_of_le l]
  obtain ⟨q,g⟩ := h v e _ (by omega) w
  exact ⟨q,by omega⟩

theorem first64 {i : Nat} (l : i≤73) :
    (∀ v<high64, ∀ j≤i, walk j v=walk i (low64-1) → v=low64-1 ∧ j=i) ∧
    passes (low64-1) i := by
  have h := top64.2.2
  rw [← hit64.1] at h
  have a : UnseenBefore high64 73 (walk 73 (low64-1)) := by
    rw [hit64.1]
    exact top64.1.early
  have c := short_pass a (by rw [hit64.2.1];decide)
  exact ⟨same_prefix h l,c.prefix l⟩

theorem rounding64 :
    ∀ i<74, 2^i*walk i (low64-1)/3^oddCount i (low64-1)=
      if i<22 then low64-1 else low64 := by decide +kernel

theorem predict64 {i : Nat} (l : i≤73) :
    profileStart i (walk i (low64-1))=if i<22 then low64-1 else low64 := by
  rw [profileStart,(first64 l).2]
  exact rounding64 _ (by omega)

theorem cutoff64 (N : Nat) : Predicted N 73 value64 ↔ low64<N := by
  rw [predicted_start,← hit64.1,predict64 (Nat.le_refl _),ite_eq_right (by decide)]

/-!
## Exercise 47.2

**Statement.** Why does the estimate $D$ predict $H$
in the original table with $2^{64}$ rows even though
the true start is $D-1$?

<details class="proof" markdown="1">
<summary>Solution</summary>

The test only compares the estimate with the number
of rows. At $D$ rows the strict comparison $D<D$
fails. At $2^{64}$ rows it succeeds. Finding the
exact source is a stronger question.

</details>
-/

end Collatz.FallResidue
