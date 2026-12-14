import CollatzAnalysis.LapList

/-!
# Counting small cuts without sorting the gaps

Suppose a cut below $T$ lets us bound a climb $d$ visits
later by $A+Dk^d$. Here $k=317/200$. On a cycle with $c>0$
such cuts, start at one of them. Each small cut pays at most
$A+D$ for its own climb. Number the **other** cuts from 1
to $J-c$. Cut number $i$ is at most $i$ visits from the most
recent small one. Thus the geometric part of the cost is
bounded by a single geometric sum, however the cuts are interleaved.

The proof carries two counters. The actual distance $d$ resets
to one on leaving a small cut. The running index $j$ always
satisfies $1\le j$ and $d\le j$. It increases only at a cut
which is not small. The difference of two powers telescopes
each time the index advances.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger Windows

noncomputable def rate : ℝ := 317/200

theorem rate_one : 1≤rate := by norm_num [rate]

theorem rate_pos : 0<rate := zero_lt_one.trans_le rate_one

def below (T : ℕ) (rows : List Entry) := rows.countP (fun e => decide (e.value<T))

theorem below_cons (T : ℕ) (e : Entry) (r : List Entry) :
    below T (e::r) = below T r + if e.value<T then 1 else 0 := by
  simp [below,List.countP_cons]

theorem below_le (T : ℕ) (r : List Entry) : below T r ≤ r.length := by
  unfold below
  exact List.countP_le_length

theorem below_pos {T : ℕ} {r : List Entry} :
    0<below T r ↔ ∃ e ∈ r, e.value<T := by
  induction r with
  | nil => simp [below]
  | cons e r ih =>
    rw [below_cons]
    by_cases h : e.value<T <;> simp [h,ih]

/-- The only property of the small cuts needed to sum the estimates. -/
def Controls (m : ℕ) (A D : ℝ) : Prop :=
  ∀ (e : Entry) (j : ℕ), e.valid → Reach m j e.value → (e.loops:ℝ)≤A+D*rate^j

theorem step_price (j : ℕ) (D : ℝ) :
    D*rate^j + D/(117/200)*rate^j = D/(117/200)*rate^(j+1) := by
  rw [pow_succ]
  unfold rate
  ring

theorem trace_total {x z T : ℕ} {r : List Entry} {A D : ℝ}
    (trace : Trace x r z) (pos : 0≤D)
    (ok : ∀ e ∈ r, e.valid)
    (fresh : ∀ e ∈ r, e.value<T → Controls e.value A D)
    {m j d : ℕ} (old : Controls m A D) (path : Reach m d x) (dj : d≤j) (pj : 1≤j) :
    ((r.map Entry.loops).sum:ℝ) + D/(117/200)*rate^j ≤
      r.length*(A+D) + D/(117/200)*rate^(j+(r.length-below T r)) := by
  induction trace generalizing m j d with
  | nil => simp [below]
  | @cons x y z e r p q tail ih =>
    have good := ok e List.mem_cons_self
    have more : ∀ b ∈ r, b.valid := fun b h => ok b (List.mem_cons_of_mem _ h)
    have next : ∀ b ∈ r, b.value<T → Controls b.value A D :=
      fun b h => fresh b (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_add,
      Nat.cast_one,below_cons]
    by_cases h : e.value<T
    · have reset := fresh e List.mem_cons_self h
      have bound := reset e 0 good (Reach.zero _)
      rw [pow_zero,mul_one] at bound
      have target := ih more next reset q pj pj
      rw [ite_eq_left h,Nat.add_sub_add_right]
      linarith only [bound,target]
    · have a := path.add p
      rw [Nat.add_zero] at a
      have bound := (old e d good a).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_one dj) pos) _)
      have target := ih more next old (a.add q) (Nat.succ_le_succ dj) (by omega)
      rw [Nat.succ_eq_add_one] at target
      have size := below_le T r
      rw [ite_eq_right h,Nat.add_zero (below T r),show j+(r.length+1-below T r)=j+1+(r.length-below T r) by omega]
      linarith only [bound,target,step_price j D,pos]

/-- A positive count lets us rotate to start with a small cut.
The order of all the remaining entries is preserved. -/
theorem Account.total {P O J T M : ℕ} {r : List Entry} {A D : ℝ}
    (a : Account P O J r M) (pos : 0≤D)
    (fresh : ∀ e ∈ r, e.value<T → Controls e.value A D)
    (hit : 0<below T r) :
    (83/317:ℝ)*P < 2*J + J*(A+D) + D/(117/200)*rate^(1+(J-below T r)) := by
  obtain ⟨e,mem,lt⟩ := below_pos.mp hit
  obtain ⟨x,path⟩ := a.trace
  obtain ⟨y,l,t,perm⟩ := path.rotate mem
  cases t with
  | cons p q tail =>
    have small := fresh e mem lt
    have ok (b) (h : b ∈ l) : b ∈ r := perm.mem_iff.mp (List.mem_cons_of_mem _ h)
    have h := trace_total (j:=1) tail pos
      (fun b h => (a.good b (ok b h)).2.1)
      (fun b h => fresh b (ok b h)) small q le_rfl le_rfl
    have first := small e 0 (a.good e mem).2.1 (Reach.zero _)
    rw [pow_zero,mul_one] at first
    have len := perm.length_eq.trans a.size
    have eq : below T (e::l) = below T r := perm.countP_eq _
    have same := (perm.map Entry.loops).sum_eq
    have est := a.period
    rw [← same,List.map_cons,List.sum_cons,Nat.cast_add,← len,List.length_cons,
      Nat.cast_add,Nat.cast_one] at est
    rw [← eq,below_cons,ite_eq_left lt,← len,List.length_cons,Nat.add_sub_add_right,
      Nat.cast_add,Nat.cast_one]
    have save : 0 ≤ D/(117/200)*rate^1 := by have := rate_pos; positivity
    linarith only [est,h,first,save]

end CollatzAnalysis.Lap
