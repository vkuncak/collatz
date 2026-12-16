import Collatz.PairAddress
import Collatz.StreamSoloSize

/-!
# Chapter overview

Use the first $k$ parities as input coordinates. The diagram
in [Chapter 85](Chapter85.html) takes only 501 nodes at
$k=64$ for the test of survival through step $k$. What
happens if we continue until some $t>k$? Choosing the next
$t-k$ parities freely would test a much larger input range.

Here is an alternative. First allow all $t$ parities. The
corresponding integer (`DropScan.address`) must be below
$2^k$. Keep this restriction **inside the diagram**. There
is exactly one possible completion of each $k$-bit input.
For any test on the running counts (`DropScan.passes`),
we get an upper bound on diagram size controlled by the
**square root** of the number of passing words before
the address restriction. This can be much smaller than
the number of integers represented.
-/

/-!
# A moving interval on a circle

Suppose possible suffixes have keys $s$ on a circle of
$m$ positions. For prefix key $p$, accept a suffix when
$(p+s)\bmod m<n$, with $0\le n\le m$. As $p$ advances,
the decision for a fixed suffix can change in only two
places. Mark both (`Obdd.events`), keeping multiplicities.
Even when a test is constant we allow the two marks.

Our code for a prefix counts how many marks have been
passed, resetting to zero after all marks. Equal counts
mean we passed exactly the same marks. The reset is safe
because passing all marks changes each answer twice.
-/

namespace Collatz.Obdd

open DropScan

variable {m n s p q : Nat} {xs : List Nat}

def exitAt (m n s : Nat) := if s≤n then n-s else m-s+n

def events (m n : Nat) (xs : List Nat) :=
  xs.flatMap fun s => [m-s,exitAt m n s]

def seen (xs : List Nat) (p : Nat) := (xs.filter fun z => decide (z≤p)).length

def sector (m n : Nat) (xs : List Nat) (p : Nat) :=
  let es := events m n xs
  let c := seen es p
  if c=es.length then 0 else c

theorem event_count (m n : Nat) (xs : List Nat) :
    (events m n xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [events] at ih ⊢;omega

theorem sector_lt (h : 0<xs.length) (m n p : Nat) :
    sector m n xs p<2*xs.length := by
  have r : seen (events m n xs) p ≤ (events m n xs).length := List.length_filter_le ..
  rw [← event_count m n]
  simp only [sector]
  split <;> have := event_count m n xs <;> omega

theorem seen_zero (h : seen xs p=0) (u : s∈xs) : p<s := by
  apply Nat.lt_of_not_ge
  intro b
  have v : s∈xs.filter (fun z => decide (z≤p)) := List.mem_filter.mpr ⟨u,decide_eq_true b⟩
  rw [List.eq_nil_of_length_eq_zero h] at v
  contradiction

theorem seen_all (h : seen xs p=xs.length) (u : s∈xs) : s≤p := by
  exact of_decide_eq_true ((List.length_filter_eq_length_iff.mp h) s u)

theorem seen_le (h : p≤q) (xs : List Nat) : seen xs p≤seen xs q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons z ys ih =>
    simp only [seen,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem seen_agree (h : seen xs p=seen xs q) (u : s∈xs) : s≤p ↔ s≤q := by
  induction xs with
  | nil => contradiction
  | cons z ys ih =>
    have a := seen_le (xs:=ys) (p:=p) (q:=q)
    have b := seen_le (xs:=ys) (p:=q) (q:=p)
    have e : seen (z::ys) p=(if z≤p then 1 else 0) + seen ys p := by
      simp [seen,List.filter_cons];split <;> simp <;> omega
    have f : seen (z::ys) q=(if z≤q then 1 else 0) + seen ys q := by
      simp [seen,List.filter_cons];split <;> simp <;> omega
    rcases List.mem_cons.mp u with rfl|v
    · split at e <;> split at f <;> omega
    apply ih _ v
    split at e <;> split at f <;> omega

end Collatz.Obdd
