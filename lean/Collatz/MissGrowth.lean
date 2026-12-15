import Collatz.MissSchedule
import Collatz.ThreeLater

/-!
# A count that includes old misses

Let $U(n,t)$ count the heights discovered by date
$n$ but missed by deadline $t$ (`Multiplier.missingUpTo`).
We want $U(t,t)$. Let $W(n,t)$ count the entries
from discovery date $n$ alone (the length of
`Multiplier.waitingRows`).

After a fixed discovery date $s$ the schedule repeats
with a shift of one step. For all sufficiently late
deadlines the old part $U(s,t)$ is constant. And
$W(s+1,t+1)$ is then precisely the number $q$ of
escaping components present in the table with **no**
active row. Indeed we have waited for every prediction
that will ever be made on that layer.

Now compare $U(n+1,t+1)$ with $U(n,t)$ for $n\ge s$.
The old part cancels. Match each layer $i>s$ with
layer $i+1$ at the later deadline. Their numbers of
misses are equal by the shift. The only unmatched
layer is $s+1$ at the later deadline. This proves
$$
                     U(n+1,t+1)=U(n,t)+q .
$$
The proof below starts with this reasoning at $s$
and adds one matched layer at a time.
-/

namespace Collatz.Multiplier

open FirstRows

variable {N s n t L q a x : Nat}

def InvisibleRows (N : Nat) (xs : List Nat) :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ Permanent T N x ∧ ¬Visible N x

def MissRate (N q : Nat) := ∃ i, ∀ t, i≤t → missedCount N (t+1)=missedCount N t+q

theorem InStep.diagonal (g : InStep N s)
    (f : FinalOn N L (seen T N s)) (h : FinalOn N L (layer T N (s+1)))
    (b : s≤n) (l : L≤t) :
    missingUpTo N (n+1) (t+1)=missingUpTo N n t+(waitingRows N (s+1) L).length := by
  induction b with
  | refl =>
    have old : missingUpTo N s (t+1)=missingUpTo N s t :=
      congrArg List.length ((f.later l).same (Nat.le_succ _))
    have now : waitingHeights N (s+1) (t+1)=waitingHeights N (s+1) L :=
      h.same (by omega)
    rw [waiting_map,waiting_map] at now
    have u := congrArg List.length now
    rw [List.length_map,List.length_map] at u
    rw [add_column,old,u]
  | @step n b ih =>
    rw [Nat.succ_eq_add_one n,add_column,ih,add_column N n t,g.shift (Nat.le.step b)]
    exact Nat.add_right_comm ..

theorem miss_rate_exists (N : Nat) :
    ∃ xs, InvisibleRows N xs ∧ MissRate N xs.length := by
  obtain ⟨s,g⟩ := in_step N
  obtain ⟨i,f⟩ := final_on N (seen T N s)
  obtain ⟨j,h⟩ := final_on N (layer T N (s+1))
  let L := i+j
  have w := f.later (show i≤L by unfold L;omega)
  have u := h.later (show j≤L by unfold L;omega)
  refine ⟨waitingRows N (s+1) L,⟨?_,fun _ => g.waiting (by omega) u⟩,
    s+L,fun t b => g.diagonal w u (by omega) (by omega)⟩
  exact List.Pairwise.filter _ (unique_rows ..)

theorem MissRate.unique {r : Nat} (u : MissRate N q) (v : MissRate N r) : q=r := by
  obtain ⟨i,f⟩ := u
  obtain ⟨j,g⟩ := v
  have := f (i+j) (by omega)
  have := g (i+j) (by omega)
  omega

theorem miss_rate_iff : MissRate N q ↔ ∃ xs, InvisibleRows N xs ∧ xs.length=q := by
  obtain ⟨xs,g,p⟩ := miss_rate_exists N
  constructor
  · exact fun h => ⟨xs,g,p.unique h⟩
  rintro ⟨ys,h,rfl⟩
  have e : xs.length=ys.length := Nat.le_antisymm
    (g.1.length_le_of_subset (fun {x} m => (h.2 x).mpr ((g.2 x).mp m)))
    (h.1.length_le_of_subset (fun {x} m => (g.2 x).mpr ((h.2 x).mp m)))
  exact e ▸ p

theorem MissRate.le (u : MissRate N q) (v : Rate T N a) : q≤a := by
  obtain ⟨xs,h,rfl⟩ := miss_rate_iff.mp u
  obtain ⟨ys,_,rfl,w⟩ := v.permanent
  exact h.1.length_le_of_subset (fun {x} m => (w x).mpr ((h.2 x).mp m).1)

theorem miss_rate_zero (N : Nat) :
    MissRate N 0 ↔ ∀ x, Permanent T N x → Visible N x := by
  rw [miss_rate_iff]
  constructor
  · rintro ⟨xs,h,u⟩ x p
    apply Classical.byContradiction
    intro w
    have := (h.2 x).mpr ⟨p,w⟩
    rw [List.length_eq_zero_iff.mp u] at this
    contradiction
  intro f
  refine ⟨[],⟨List.nodup_nil,fun x => ?_⟩,rfl⟩
  exact iff_of_false (by simp) (fun w => w.2 (f x w.1))

theorem MissRate.affine (u : MissRate N q) :
    ∃ s, ∀ n, missedCount N (s+n)=missedCount N s+n*q := by
  obtain ⟨s,f⟩ := u
  refine ⟨s,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,f _ (by omega),ih,Nat.succ_mul,Nat.add_assoc]

/-!
# Two exact rates

Set $t=n$. From some date on the number of distinct
missed heights (`Multiplier.missedCount`) increases by
**exactly** $q$ per step. This includes the case $q=0$.
A fixed finite delay contributes a fixed number of
outstanding misses, like the three dates for 4616.
It contributes nothing to the rate.

The total number of distinct heights seen increases
eventually by one per escaping component in the table
(`FirstRows.Rate`). Subtracting the two counts, the
number of distinct predictions (`Multiplier.detectedCount`)
increases eventually by one per visible escaping
component. None of these statements supplies the date
when the rates become exact.
-/

def detected (N n : Nat) := (seen T N n).filter (fun y => decide (Predicted N n y))

def detectedCount (N n : Nat) := (detected N n).length

theorem mem_detected : y ∈ detected N n ↔ Predicted N n y := by
  simp only [detected,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun u => ⟨predicted_sound u,u⟩⟩

theorem detected_nodup (N n : Nat) : (detected N n).Nodup :=
  List.Pairwise.filter _ (unique_seen ..)

theorem parts_sum (N n : Nat) : detectedCount N n+missedCount N n=volume T N n := by
  unfold detectedCount detected missedCount missingUpTo unseenByTest volume
  generalize seen T N n=ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : Predicted N n y <;> simp [h] at ih ⊢ <;> omega

theorem detected_rate (u : MissRate N q) (v : Rate T N a) :
    ∃ s, ∀ t, s≤t → detectedCount N (t+1)=detectedCount N t+(a-q) := by
  have := u.le v
  obtain ⟨i,f⟩ := u
  obtain ⟨j,g⟩ := v
  refine ⟨i+j,fun t l => ?_⟩
  have e := parts_sum N (t+1)
  rw [increment,g _ (by omega),f _ (by omega)] at e
  have := parts_sum N t
  omega

theorem two_rates (N : Nat) :
    ∃ a q s, Rate T N a ∧ MissRate N q ∧ q≤a ∧ ∀ n,
      missedCount N (s+n)=missedCount N s+n*q ∧
      detectedCount N (s+n)=detectedCount N s+n*(a-q) := by
  obtain ⟨a,g⟩ := rate_exists T N
  obtain ⟨xs,_,h⟩ := miss_rate_exists N
  obtain ⟨i,d⟩ := detected_rate h g
  have l := h.le g
  obtain ⟨j,m⟩ := h
  refine ⟨a,xs.length,i+j,g,⟨j,m⟩,l,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,m _ (by omega),d _ (by omega),ih.1,ih.2,Nat.succ_mul,Nat.succ_mul,
      Nat.add_assoc,Nat.add_assoc (detectedCount N (i+j))]
    exact ⟨rfl,rfl⟩

/-!
## Exercise 38.2

**Statement.** Suppose a table eventually has four
new heights per date. One component predicts on time,
one predicts six dates late and two never predict any
of their sufficiently late discoveries. How many
additional misses will be outstanding one hundred
dates later, once the rates have settled?

<details class="proof" markdown="1">
<summary>Solution</summary>

There are two invisible components, so the net
increase is 200. The component with delay six
keeps six recent predictions pending in a moving
window. It adds one new miss and repairs one old
miss each step.

</details>

**Open question** Could a fixed table ever have
positive miss rate? This would require an escaping
trajectory. Next we ask what one such trajectory
would imply for a suitably chosen cutoff.
-/

end Collatz.Multiplier
