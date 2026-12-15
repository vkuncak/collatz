import Collatz.LastExit
import Collatz.FewRecords

/-!
# Chapter overview

Start rows at $0,\ldots,N-1$. Each column applies the
shortcut once (`T`). A **record** is a largest entry
that exceeds everything in all earlier columns
(`Multiplier.TableRecord`). How can we certify one
without filling the table? The useful case here is a
record $y$ that the inverse estimate misses
(`Multiplier.Predicted`). That estimate requires a visit
whose multiplier $p$ gives $y/p<N$. Each odd input
contributes $3/2$ to the product $p$ and each even
one, called a fall, contributes $1/2$.

[Chapter 43](Chapter43.html) pinned the source down
to the last row if there were at most two falls.
Here we will test a two-fall record by looking at just
**three dates** of its most dangerous competitors.
We will also read off how long the misses continue.
For instance, start at 111 in a table with 112 rows.
At step eleven we get 1079. It suffices to check eight
possible locations of a rival's one fall, even though
we have 111 other rows.
-/

/-!
# A rise from the top

Suppose $y$ is odd and is a record. The largest possible
next value from any $z\le y$ is $(3y+1)/2$, and only
$y$ gives it. This proves `Multiplier.TableRecord.rise`.
If the larger record were predicted, delete the last
rise from the witnessing path. Writing $p$ for the
earlier multiplier, we would have
$$
                y/p < (3y+1)/(3p)<N.
$$
So an odd missed record forces another miss. This
argument has no restriction on the number of falls.
To continue $L$ steps, require $2^L\mid y+1$. Indeed
$T(y)+1=3(y+1)/2$ on an odd input.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y z L : Nat}

theorem TableRecord.before (r : TableRecord N t y) (l : i≤t)
    (m : z ∈ seen T N i) : z≤y := by
  obtain ⟨v,j,p,h,q⟩ := all_seen.mp m
  exact r.2.1 z (all_seen.mpr ⟨v,j,p,Nat.le_trans h l,q⟩)

theorem TableRecord.rise (r : TableRecord N t y) (h : y<T y) :
    TableRecord N (t+1) (T y) := by
  obtain ⟨x,i,u,l,e⟩ := all_seen.mp r.1
  refine ⟨all_seen.mpr ⟨x,i+1,u,by omega,by rw [orbit_succ,e]⟩,?_,
    fun j a v b => Nat.lt_of_le_of_lt (r.before (by omega) b) h⟩
  intro z g
  obtain ⟨v,j,p,q,w⟩ := all_seen.mp g
  cases j with
  | zero =>
    exact Nat.le_trans (r.2.1 z (all_seen.mpr ⟨v,0,p,Nat.zero_le _,w⟩)) (Nat.le_of_lt h)
  | succ j =>
    have d := r.2.1 _ (all_seen.mpr ⟨v,j,p,by omega,rfl⟩)
    rw [orbit_succ] at w
    generalize orbit T j v = a at d w
    unfold T at w h ⊢
    split at h <;> split at w <;> split <;> omega

theorem TableRecord.later_miss (r : TableRecord N t y)
    (u : ¬Predicted N t y) (h : y<T y) : ¬Predicted N (t+1) (T y) := by
  intro q
  obtain ⟨v,j,p,l,w,c⟩ := prediction_iff.mp q
  cases j with
  | zero =>
    exact Nat.not_lt_of_ge (r.2.1 _ (all_seen.mpr ⟨v,0,p,Nat.zero_le _,w⟩)) h
  | succ j =>
    have d : walk j v≤y := r.2.1 _ (all_seen.mpr ⟨v,j,p,by omega,rfl⟩)
    have e : T (walk j v)=T y := (orbit_succ T j v).symm.trans w
    have g : walk j v=y ∧ y%2=1 ∧ 2*T y=3*y+1 := by
      unfold T at e h ⊢
      split at h <;> split at e <;> split <;> omega
    apply u
    refine prediction_iff.mpr ⟨v,j,p,by omega,g.1,?_⟩
    rw [InverseTime.last_count,g.1,g.2.1,Nat.pow_succ,Nat.mul_assoc (2^j),g.2.2,
      Nat.pow_succ,← Nat.mul_assoc N,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^j)] at c
    apply Nat.lt_of_mul_lt_mul_left (a:=3)
    rw [Nat.mul_comm 3 (N*_)]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) c

theorem odd_extension (r : TableRecord N t y) (u : ¬Predicted N t y)
    (d : 2^L ∣ y+1) :
    TableRecord N (t+L) (walk L y) ∧ ¬Predicted N (t+L) (walk L y) := by
  induction L with
  | zero => exact ⟨r,u⟩
  | succ L ih =>
    obtain ⟨q,v⟩ := ih (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) d)
    have e := (PeakTail.climb d).1 L (Nat.le_refl _)
    rw [show walk (L+1) y=T (walk L y) from orbit_succ ..] at e ⊢
    exact ⟨q.rise e,q.later_miss v e⟩

theorem odd_run (r : TableRecord N t y) (u : ¬Predicted N t y)
    (d : 2^L ∣ y+1) : MissedRun N t L := by
  intro j l
  exact ⟨_,odd_extension r u (Nat.dvd_trans (Nat.pow_dvd_pow 2 l) d)⟩

end Collatz.Multiplier
