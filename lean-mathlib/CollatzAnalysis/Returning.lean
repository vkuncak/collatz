import CollatzAnalysis.Residues
import CollatzAnalysis.Excursions
import Collatz.CleanWords

/-!
# Families ending at a prescribed landing depth

Keep the first and last falls separate. The last fall is followed
by a single rise, so we stop at a section visit. The interval
test for the initial residue consumes six more bits than before.
We give up four slots and two free choices of a fall. This costs
only a constant factor.
-/

namespace CollatzAnalysis

open Finset Collatz Collatz.WordGrowth Collatz.Spacing Collatz.CleanReturn
open Collatz.SharedPrefix Collatz.Coordinated

/-- Append a fall and a rise to every spaced word, preparing the last visit to the section. -/
def closeWords (q u e : ℕ) := (spaced q u e).image (fun w => w ++ [false,true])

theorem close_card (q u e : ℕ) : (closeWords q u e).card=u.choose e := by
  have inj : Function.Injective (fun w : List Bool => w ++ [false,true]) :=
    fun _ _ h => List.append_cancel_right h
  rw [closeWords,card_image_of_injective _ inj,spaced_card]

theorem close_suffixes (q u e : ℕ) :
    Suffixes (u+q*e+2) (e+1) (closeWords q u e) := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  obtain ⟨_,len,cnt⟩ := spaced_spec hw
  rw [List.length_append,rises_append,len]
  change _ + 2 = _ ∧ rises w+1+(e+1) = _
  omega

theorem remove_hit {r u : ℕ} (p : 1≤r) (v : 1≤u) (cap : u≤16*r) :
    u.choose r ≤ 16*(u-1).choose (r-1) := by
  have h := Nat.add_one_mul_choose_eq (u-1) (r-1)
  rw [Nat.sub_add_cancel v,Nat.sub_add_cancel p] at h
  apply le_of_mul_le_mul_right _ p
  rw [← h]
  exact (Nat.mul_le_mul_right _ cap).trans (by apply le_of_eq; ring)

theorem remove_free {r u : ℕ} (p : 2*r≤u) (v : 1≤u) :
    u.choose r ≤ 2*(u-1).choose r := by
  have h := Nat.choose_mul_succ_eq (u-1) r
  rw [Nat.sub_add_cancel v] at h
  apply le_of_mul_le_mul_right _ (show 0<u-r by omega)
  rw [← h]
  exact (Nat.mul_le_mul_left _ (show u≤2*(u-r) by omega)).trans (by apply le_of_eq; ring)

theorem count_closed {n u q : ℕ} (lo : 960≤n) (room : 13*n-4≤u) :
    2^(5*n+n/16) ≤ 2^10*(closeWords q u (n-2)).card := by
  have a := choices (a:=12) (b:=1) (by decide) (by decide) rate13 lo
  rw [one_mul] at a
  have b := remove_hit (r:=n) (u:=13*n) (by omega) (by omega) (by omega)
  have c := remove_hit (r:=n-1) (u:=13*n-1) (by omega) (by omega) (by omega)
  have d := remove_free (r:=n-2) (u:=13*n-2) (by omega) (by omega)
  have e := remove_free (r:=n-2) (u:=13*n-3) (by omega) (by omega)
  have f := Nat.choose_le_choose (n-2) room
  change 2^(5*n+n/16) ≤ (13*n).choose n at a
  rw [Nat.sub_sub,Nat.sub_sub] at c
  rw [Nat.sub_sub] at d e
  norm_num only [Nat.reduceAdd] at c d e
  rw [close_card]
  omega

theorem reduce_blocks {q : ℕ} {w : List Bool} (min : 2 ≤ q) (b : Blocks q w) :
    Blocks 2 w := by
  induction b with
  | nil => exact .nil
  | up _ ih => exact .up ih
  | @down w _ ih =>
    have eq : List.replicate q true = List.replicate 2 true ++ List.replicate (q-2) true := by
      rw [List.replicate_append_replicate,Nat.add_sub_of_le min]
    rw [eq,List.append_assoc]
    exact .down (add_rises ih _)

/-- A $k$-bit start makes $n$ greedy first returns in $t$ steps with the stated
records, spacing and three-source comparison. -/
def Returning (q k t n x : ℕ) : Prop :=
  bits k x ∧ bits (k-5) (x/27) ∧ falls t x=n ∧ Chain x t n ∧
    Paid q (t-2) x ∧ Records (t-2) x ∧ Padded.FirstThree x t

theorem class_returns {m L P n q u : ℕ} (nlo : 2 ≤ n) (min : 2 ≤ q)
    (room : q+1 ≤ P) (first : 3*n+1 ≤ m) (second : 2*n≤P+1) (len : u+q*(n-2)+2=L)
    (ok : InClass L P (n-2+1) m 27 20 (closeWords q u (n-2))) :
    ∃ X : Finset ℕ, (closeWords q u (n-2)).card ≤ 2*2^P*X.card ∧
      ∀ x ∈ X, Returning q (m+L+8) (m+(L+P)) n x := by
  obtain ⟨X,card,all⟩ := ok
  refine ⟨X,card,?_⟩
  intro x hx
  obtain ⟨inn,res,init,num,v,hv,hit⟩ := all x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  obtain ⟨b,wl,_⟩ := spaced_spec hw
  have last : (w ++ [false,true]).length=L := by simp [wl,len]
  have a := chain_of_suffix (show InS x from res) (by omega) init (by omega) (reduce_blocks min b)
    last hit num
  rw [show n-2+1+1=n by omega] at num a
  have t : matchesWord (walk m x) (lead P ++ w) := by
    rw [← List.append_assoc,match_append] at hit
    exact hit.1
  have paid := join (no_cost q init) (Spacing.paid (add_lead b room) t)
  rw [List.length_append,wl,(leading (show 0<P by omega)).1,
    show m+(P+(u+q*(n-2)))=m+(L+P)-2 by omega] at paid
  have re := records (show 0<x by omega) min paid
  refine ⟨inner_section inn,by rw [show m+L+8-5=m+L+3 by omega]; exact inner_index (by decide) inn,
    num,a,paid,re,?_⟩
  have big : 2^5 ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 5 ≤ m+L+8-1 by omega)).trans
      (inner_section inn).1
  exact Padded.lead_three init (by omega) (by omega) first second (by omega) hit num

/-- At least the specified number of distinct starts realize these $n$ returns at the same time. -/
def ManyReturns (q s g n k : ℕ) : Prop :=
  ∃ X : Finset ℕ, 2^(saving g n-19) ≤ X.card ∧
    ∀ x ∈ X, Returning q k (k+s*n) n x

private theorem multiplicity {N X s d : ℕ} (cap : 2^(s+d) ≤ 2^10*N)
    (many : N ≤ 2*2^(s+8)*X) (big : 19≤d) : 2^(d-19) ≤ X := by
  have h := cap.trans (Nat.mul_le_mul_left _ many)
  rw [show 2^10*(2*2^(s+8)*X)=2^(s+19)*X by rw [pow_add,pow_add]; ring,
      show s+d=s+19+(d-19) by omega,pow_add] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem failure_count {N Y s d r : ℕ} (cap : 2^(s+d) ≤ 2^10*N)
    (few : N*Y ≤ 27*8*2^(s+8)*2^r) :
    2^d*Y ≤ 2^26*2^r := by
  have h := Nat.mul_le_mul_right Y cap
  rw [pow_add,mul_assoc,mul_assoc (2^10)] at h
  have t := h.trans (Nat.mul_le_mul_left _ few)
  have a : 2^10*(27*8*2^(s+8)*2^r) = 2^s*((27*2^21)*2^r) := by rw [pow_add]; ring
  rw [a] at t
  exact (le_of_mul_le_mul_left t (by positivity)).trans (Nat.mul_le_mul_right _ (by decide))

/-- At bit length $k$ the selected level is large enough and has sufficiently many
returning starts. -/
def ReturnScale (q c s g k : ℕ) : Prop :=
  let n := level c k
  960≤n ∧ ManyReturns q s g n k

theorem return_periods {q c s g : ℕ}
    (min : 2≤q) (max : q≤960) (pos : 2≤s) (sum : s+g=5) (period : 13+q+s=c) :
    OnPeriods c g (ReturnScale q c s g) 26 := by
  intro n lo C low high
  let u := 13*n+2*q-8
  let L := u+q*(n-2)+2
  let P := s*n+8
  have span : L+P=c*n+2 := by
    have eq : c*n=13*n+q*n+s*n := by rw [← period]; ring
    have eq' : q*(n-2) + q*2=q*n := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
    unfold L P u
    omega
  have pl : 1 ≤ L := by unfold L; omega
  have sl : 2*n≤s*n := by simpa using Nat.mul_le_mul_right n pos
  have room : q+1≤P := by unfold P; omega
  have fit : 8*27 ≤ 2^P :=
    (show 8*27 ≤ 2^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by unfold P; omega))
  have hc : c*n<C := Nat.lt_two_pow_self.trans_le low
  have fitN : n ≤ c*n := by simpa using Nat.mul_le_mul_right n (by omega : 1≤c)
  have enough := (absorb_linear (lo.trans fitN)).trans
    ((Nat.pow_le_pow_right (by decide : 0<2) (show c*n/48≤c*n by omega)).trans low)
  have left : L+8<C := by unfold P at span; omega
  let W := closeWords q u (n-2)
  have cap : 2^(s*n+saving g n) ≤ 2^10*W.card := by
    rw [saving,← add_assoc,← add_mul,sum]
    exact count_closed lo (by unfold u; omega)
  obtain ⟨bad,bound,good⟩ := all_classes pl (show 2≤P by omega) fit
    (by decide) (close_suffixes q u (n-2)) (C-L-8)
  rw [show L+P-2=c*n by omega] at bound good
  refine le_trans (Nat.mul_le_mul_left _ ?_) (failure_count cap bound)
  apply card_le_card_of_injOn (fun k => k-L-8)
  · intro k hk
    obtain ⟨l,r,fail⟩ := fail_iff.mp hk
    by_contra notBad
    have hits := good (k-L-8) (by omega) (by omega) notBad 20 (by decide)
    obtain ⟨X,many,all⟩ := class_returns (by omega : 2≤n) min room
      (show 3*n+1≤k-L-8 by omega) (by unfold P; omega) rfl hits
    have nz : k ≠ 0 := by omega
    have level_k := (band_iff (n:=n) (c:=c) (by omega) nz).mpr
      ⟨low.trans l,r.trans_le high⟩
    apply fail
    rw [ReturnScale,level_k]
    refine ⟨lo,X,multiplicity cap many (by unfold saving; omega),?_⟩
    rw [show k-L-8+L+8=k by omega,show k-L-8+(L+P)=k+s*n by unfold P; omega] at all
    exact all
  · intro k hk j hj eq
    have a := (fail_iff.mp hk).1
    have b := (fail_iff.mp hj).1
    dsimp only at eq
    omega

theorem return_records : OnPeriods 20 0 (ReturnScale 2 20 5 0) 26 :=
  return_periods (by decide) (by decide) (by decide) rfl rfl

theorem return_many : OnPeriods 20 2 (ReturnScale 4 20 3 2) 26 :=
  return_periods (by decide) (by decide) (by decide) rfl rfl

end CollatzAnalysis
