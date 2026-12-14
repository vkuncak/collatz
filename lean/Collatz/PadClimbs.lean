import Collatz.WidePeaks

/-!
# How many high starts look like this?

Look at the $(t+1)$-bit starts after $t$ steps, so that each
parity word of length $t$ occurs exactly once. Fix a budget
$1\le d<t$. By the [budget test](results.html#r-cut) the
high starts, those with $T^t(x)\ge3^{t-d}$, are exactly the
ones with at most $d$ falls. We want **different heights**
whose entire neighborhood of starts remains in the band.

Reserve $A$ rises at the beginning and $B$ just after the
first fall. Fill the remaining $t-A-B$ places with any word
having exactly $d$ falls. For example, if $A=3$ and $B=2$,
$$
  10100\ \longmapsto\ 1111\,0\,11\,100 .
$$
One recovers the short word by removing the reserved letters.
All these long words start with the two climbs we need.

## Inserting rises without changing the fall count

The function `Neighbors.insertAfter` puts $B$ rises after the
first fall. If there is no fall it puts them at the end. This
last convention keeps the function total. We only use the
two-climb conclusion on words with a fall.
-/

namespace Collatz.Neighbors

open WordGrowth ResidueProduct

def insertAfter (B : Nat) : Word → Word
  | [] => List.replicate B true
  | true::v => true::insertAfter B v
  | false::v => false::(List.replicate B true ++ v)

def pad (A B : Nat) (v : Word) := List.replicate A true ++ insertAfter B v

theorem pad_example :
    pad 3 2 [true,false,true,false,false] =
      [true,true,true,true,false,true,true,true,false,false] := by decide +kernel

theorem after_stats (B : Nat) (v : Word) :
    (insertAfter B v).length = v.length+B ∧
    ones (insertAfter B v) = ones v+B := by
  induction v with
  | nil => simp [insertAfter,ones]
  | cons s v ih =>
    cases s
    · simp [insertAfter,ones] <;> omega
    · rw [insertAfter,List.length_cons,ones_rise,ones_rise,List.length_cons]
      omega

theorem pad_stats (A B : Nat) (v : Word) :
    (pad A B v).length = v.length+A+B ∧
    ones (pad A B v) = ones v+A+B := by
  have h := after_stats B v
  rw [pad,List.length_append,List.length_replicate,ones_append,
    show ones (List.replicate A true) = A by simp [ones]]
  omega

theorem after_inj {B : Nat} {v w : Word} (p : insertAfter B v = insertAfter B w) :
    v=w := by
  have e := (after_stats B v).1
  rw [p,(after_stats B w).1] at e
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons s v ih =>
    cases w with
    | nil => simp at e
    | cons t w =>
      simp only [List.length_cons] at e
      cases s <;> cases t <;> simp [insertAfter] at p ⊢
      · exact p
      · exact ih p (by omega)

theorem pad_inj {A B : Nat} {v w : Word} (p : pad A B v = pad A B w) :
    v=w := by
  unfold pad at p
  exact after_inj (List.append_cancel_left p)

theorem after_shape (B : Nat) {v : Word} (h : ones v<v.length) :
    ∃ r w, insertAfter B v =
      List.replicate r true ++ (false::(List.replicate B true ++ w)) := by
  induction v with
  | nil => simp at h
  | cons c v ih =>
    cases c with
    | false => exact ⟨0,v,rfl⟩
    | true =>
      rw [ones_rise,List.length_cons] at h
      obtain ⟨r,w,p⟩ := ih (by omega)
      exact ⟨r+1,w,by rw [insertAfter,p,List.replicate_succ]; rfl⟩

theorem pad_shape (A B : Nat) {v : Word} (h : ones v<v.length) :
    ∃ a w, A≤a ∧ pad A B v =
      List.replicate a true ++ (false::(List.replicate B true ++ w)) := by
  obtain ⟨r,w,p⟩ := after_shape B h
  exact ⟨A+r,w,by omega,by rw [pad,p,← List.append_assoc,List.replicate_append_replicate]⟩

/-!
## From words to actual starts

Choose the upper lift $2^t+X(w)$ of the least start
$X(w)$ (`ResidueProduct.firstSource`). Read the number
of falls in each prefix using the affine equation
(`ResidueProduct.Line`) on the prefix. The long runs
created on paper now hold for the actual step function.
-/

def upperStart (w : Word) := firstSource w+2^w.length

theorem upper_start_size (w : Word) : bits (w.length+1) (upperStart w) := by
  have := source_lt w
  rw [bits,upperStart,Nat.add_sub_cancel,Nat.pow_succ]
  constructor <;> omega

theorem upper_path (w : Word) : Line w (upperStart w) (residue w+3^ones w) := by
  simpa only [Nat.mul_one,upperStart] using (source_path w).periods 1

theorem upper_start_inj {v w : Word} (l : v.length=w.length)
    (h : upperStart v=upperStart w) : v=w := by
  rw [upperStart,upperStart,l] at h
  exact source_inj l (Nat.add_right_cancel h)

theorem upper_falls (w : Word) :
    falls w.length (upperStart w) = w.length-ones w := by
  rw [falls,path_count (upper_path w)]

theorem prefix_falls {v w : Word} {x y : Nat} (h : Line (v++w) x y) :
    falls v.length x = v.length-ones v := by
  obtain ⟨_,p,_⟩ := h.split
  rw [falls,path_count p]

theorem prefix_runs {a B : Nat} {w : Word} {x y : Nat}
    (p : Line (List.replicate a true ++ (false::(List.replicate B true ++ w))) x y) :
    twoRuns a B x := by
  apply twoRuns_iff.mpr
  have q := prefix_falls p
  have u : Line ((List.replicate a true ++ [false]) ++
      (List.replicate B true ++ w)) x y := by simpa only [List.append_assoc,List.cons_append,
        List.nil_append] using p
  have r := prefix_falls u
  rw [← List.append_assoc] at u
  have s := prefix_falls u
  simp [ones] at q r s
  rw [show a+(B+1)=a+1+B by omega] at s
  exact ⟨q,r,by omega⟩

theorem padded_runs {v : Word} (h : ones v<v.length) (A B : Nat) :
    ∃ a, A≤a ∧ a+1+B ≤ (pad A B v).length ∧
      twoRuns a B (upperStart (pad A B v)) := by
  obtain ⟨a,w,large,p⟩ := pad_shape A B h
  have line := upper_path (pad A B v)
  rw [p] at line ⊢
  refine ⟨a,large,?_,prefix_runs line⟩
  simp only [List.length_append,List.length_replicate,List.length_cons]
  omega

/-!
## A height with exactly one witness

Choose $F=d+g$ in the [two-climb theorem](results.html#r-two-runs)
and reserve $A=S(F,m)$, $B=S(F,2F)$ rises. The center beats
$3^g$ times every neighbor within $2^m$. For $m\ge d$ we
also get uniqueness **throughout the band**. An equal height
there would imply an equal fall count by the budget test, and
such a witness is unique by [the envelope](results.html#r-peak-unique).
-/

def reserve (d m g : Nat) := span (d+g) m + span (d+g) (2*(d+g))

def stretch (d m g : Nat) (v : Word) :=
  pad (span (d+g) m) (span (d+g) (2*(d+g))) v

def prominent (t d m g x : Nat) : Prop :=
  insideBand (t+1) m x ∧ 3^(t-d) ≤ walk t x ∧
  standsOut t (2^m) (3^g) (x-2^m) = true ∧
  ∀ y, bits (t+1) y → walk t y=walk t x → y=x

theorem prominent_of_runs {t x m d g a : Nat}
    (p : twoRuns a (span (d+g) (2*(d+g))) x)
    (first : span (d+g) m ≤ a)
    (time : a+1+span (d+g) (2*(d+g)) ≤ t)
    (sz : bits (t+1) x) (few : falls t x ≤ d) (room : d≤m) :
    prominent t d m g x := by
  have am := Nat.lt_of_lt_of_le (span_pos _ _) first
  have bt := span_pos (d+g) (2*(d+g))
  have fit := p.margins sz (by omega) am
  have lft : 2^m ≤ x := Nat.le_trans (Nat.le_add_left ..) fit.1
  have u := sz.1
  rw [Nat.add_sub_cancel] at u
  have big := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show d+g+1≤t by omega)) u
  have dt : d<t := by omega
  refine ⟨fit,(upper_band_iff sz dt).mp few,window_passes p first
    (Nat.le_refl _) time few big lft,?_⟩
  intro y yb hit
  have eq := upper_band_same sz yb dt few hit
  have delta : span d m ≤ a := by
    apply Nat.le_trans _ first
    unfold span
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide) (by omega)) _)
  have hh : span d (2*d) ≤ span (d+g) (2*(d+g)) := by
    unfold span
    exact Nat.mul_le_mul (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide) (by omega)) _) (by omega)
  exact one_count_one_height p delta hh time few room eq hit

theorem stretch_length (v : Word) (d m g : Nat) :
    (stretch d m g v).length=v.length+reserve d m g := by
  rw [stretch,reserve,← Nat.add_assoc]
  exact (pad_stats ..).1

theorem short_word_peak {t d m g : Nat} (room : d≤m) (pos : 0<d)
    {v : Word} (len : v.length+reserve d m g=t) (count : ones v+d=v.length) :
    prominent t d m g (upperStart (stretch d m g v)) := by
  let w := stretch d m g v
  have hv : ones v<v.length := by omega
  obtain ⟨a,aa,tt,rr⟩ := padded_runs hv (span (d+g) m) (span (d+g) (2*(d+g)))
  have stats := pad_stats (span (d+g) m) (span (d+g) (2*(d+g))) v
  have l : w.length=t := (stretch_length v d m g).trans len
  rw [← l]
  apply prominent_of_runs rr aa tt (upper_start_size w) _ room
  rw [upper_falls]
  omega

theorem peak_height_inj {t d m g : Nat} (room : d≤m) (pos : 0<d)
    {v w : Word} (len : v.length+reserve d m g=t)
    (count : ones v+d=v.length) (same : v.length=w.length)
    (hit : walk t (upperStart (stretch d m g w)) =
      walk t (upperStart (stretch d m g v))) : w=v := by
  have h := short_word_peak room pos len count
  have l : (stretch d m g w).length=t := by rw [stretch_length,← same,len]
  have sz := upper_start_size (stretch d m g w)
  rw [l] at sz
  have e := h.2.2.2 _ sz hit
  have le : (stretch d m g w).length=(stretch d m g v).length := by
    rw [l,stretch_length,len]
  exact pad_inj (upper_start_inj le e)

theorem in_upper_band {t x : Nat} (p : bits (t+1) x) :
    ∃ w : Word, w.length=t ∧ upperStart w=x := by
  obtain ⟨w,l,h⟩ := path_word x t
  obtain ⟨lo,hi⟩ := p
  rw [Nat.add_sub_cancel] at lo
  rw [Nat.pow_succ] at hi
  refine ⟨w,l,?_⟩
  rw [upperStart,h.source,l,Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt (by omega)]
  omega

/-!
## The resulting count

**Theorem.** Let $1\le d<t$, $m\ge d$, and write $P=A+B$.
The number of high starts is the sum of the binomial coefficients
$\binom tj$ for $0\le j\le d$. At least
$$
 \binom{t-P}{d}
$$
of them are [prominent](results.html#r-many-wide), where a
negative upper index means a zero lower bound. Each gives a
height with a unique witness in the entire band. The construction
above proves this by injecting the shorter words directly into
the set of such heights.

The [fractional bound](results.html#r-wide-share) shows why
this matters. For fixed $d$, almost every high start has these
properties even for windows growing with time, provided the
reserved length divided by $t$ tends to zero.
-/

end Collatz.Neighbors
