import Collatz.InverseProfile

/-!
# Count whole periods

First fix a time $t$. Our aim is to count all the states
reached from below $N$ by this time, or just those below
a second cutoff $B$. There is one particularly simple case.
Take $N=q6^t$ and $B=b3^t$. By `FirstRows.profile_exact` the
destinations with remainder $r$ modulo $3^t$ are
$$
 r+3^t j,\qquad 0\le j<\min(qP_t(r),b).
$$
Every column starts at zero. We add their lengths, taking
care that the union counts each integer only once. In the
unrestricted case, every extra block of $6^t$ starts adds
exactly $\sum_r P_t(r)$ different values.

For other cutoffs, we can round down and up to whole blocks.
This is useful even when a block looks enormous. We will
first fix $t$ and let $N$ grow, then control what happens
when both vary.
-/

namespace Collatz.FirstRows

private def columns (m : Nat) (H : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k+1 => columns m H k ++ (List.range (H k)).map (fun j => k + m*j)

private theorem column_mem {m k y : Nat} {H : Nat → Nat} (le : k ≤ m) :
    y ∈ columns m H k ↔ y%m < k ∧ y/m < H (y%m) := by
  induction k with
  | zero => simp [columns]
  | succ k ih =>
    have lt : k<m := le
    have pos : 0<m := by omega
    rw [columns,List.mem_append,ih (by omega),List.mem_map]
    constructor
    · rintro (⟨h,l⟩|⟨i,p,rfl⟩)
      · exact ⟨by omega,l⟩
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
        Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add]
      exact ⟨Nat.lt_succ_self _,List.mem_range.mp p⟩
    rintro ⟨h,l⟩
    by_cases e : y%m=k
    · subst k
      exact Or.inr ⟨_,List.mem_range.mpr l,Nat.mod_add_div y m⟩
    exact Or.inl ⟨by omega,l⟩

private theorem column_unique {m k : Nat} (H : Nat → Nat) (le : k ≤ m) :
    (columns m H k).Nodup := by
  induction k with
  | zero => simp [columns]
  | succ k ih =>
    have lt : k<m := le
    rw [columns,List.nodup_append]
    refine ⟨ih (by omega),?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne e => ne (Nat.eq_of_mul_eq_mul_left
        (by omega : 0<m) (Nat.add_left_cancel e))) List.nodup_range
    intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    have klt := ((column_mem (by omega : k≤m)).mp ha).1
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt] at klt
    omega

private theorem column_count (m : Nat) (H : Nat → Nat) (k : Nat) :
    (columns m H k).length = ((List.range k).map H).sum := by
  induction k with
  | zero => simp [columns]
  | succ k ih =>
    rw [columns,List.length_append,ih,List.range_succ,List.map_append,List.sum_append]
    simp

theorem residue_count {m : Nat} (pos : 0<m) (H : Nat → Nat) {L : List Nat}
    (nd : L.Nodup) (h : ∀ y, y ∈ L ↔ y < H (y%m)*m) :
    L.length = ((List.range m).map H).sum := by
  have both (y : Nat) : y ∈ L ↔ y ∈ columns m H m := by
    rw [h,column_mem (Nat.le_refl _),Nat.div_lt_iff_lt_mul pos]
    exact (and_iff_right (Nat.mod_lt y pos)).symm
  rw [← column_count m]
  exact Nat.le_antisymm (nd.length_le_of_subset (fun y => (both y).mp))
    ((column_unique H (Nat.le_refl _)).length_le_of_subset (fun y => (both y).mpr))

/-!
## The finite identities

`FirstRows.mass` adds the integer profile over one period.
For $t=0,1,2$ these sums are $1,7,45$. Dividing by
$6^t$ gives the number of distinct states per start at the
aligned cutoffs. `FirstRows.below` counts just the states
less than a given height.
-/

def mass (t : Nat) := ((List.range (3^t)).map (profile t)).sum

def below (N t B : Nat) := ((seen T N t).filter (fun y => decide (y<B))).length

theorem volume_mono {f : Nat → Nat} {M N t u : Nat} (h : M≤N) (g : t≤u) :
    volume f M t ≤ volume f N u := by
  apply (unique_seen f M t).length_le_of_subset
  intro y p
  obtain ⟨x,i,a,b,e⟩ := all_seen.mp p
  exact all_seen.mpr ⟨x,i,Nat.lt_of_lt_of_le a h,Nat.le_trans b g,e⟩

theorem below_mono {M N t u A B : Nat} (h : M≤N) (g : t≤u) (le : A≤B) :
    below M t A ≤ below N u B := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique_seen T M t))
  intro y p
  simp only [List.mem_filter,all_seen,decide_eq_true_eq] at p ⊢
  obtain ⟨⟨x,i,a,b,e⟩,s⟩ := p
  exact ⟨⟨x,i,Nat.lt_of_lt_of_le a h,Nat.le_trans b g,e⟩,Nat.lt_of_lt_of_le s le⟩

theorem aligned (t q y : Nat) :
    y ∈ seen T (q*6^t) t ↔ y < q*profile t (y%3^t)*3^t := by
  rw [show q*6^t = q*3^t*2^t by
    rw [show (6:Nat)=3*2 from rfl,Nat.mul_pow]; ac_rfl,profile_exact,profile_mod,
    show q*3^t*profile t y=q*profile t y*3^t by ac_rfl]

theorem aligned_below (t q b : Nat) :
    below (q*6^t) t (b*3^t) =
      ((List.range (3^t)).map fun r => min (q*profile t r) b).sum := by
  apply residue_count (Nat.pow_pos (by decide : 0<3)) _
    (List.Pairwise.filter _ (unique_seen T _ _))
  intro y
  rw [List.mem_filter,decide_eq_true_eq,aligned,← Nat.mul_min_mul_right]
  omega

theorem sum_scale (p : Nat → Nat) (q : Nat) (L : List Nat) :
    (L.map (fun x => q*p x)).sum = q*(L.map p).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

theorem aligned_volume (t q : Nat) :
    volume T (q*6^t) t = q*mass t := by
  rw [mass,← sum_scale]
  exact residue_count (Nat.pow_pos (by decide : 0<3)) _
    (unique_seen T _ _) (aligned t q)

example : mass 0=1 ∧ mass 1=7 ∧ mass 2=45 := by decide

end Collatz.FirstRows
