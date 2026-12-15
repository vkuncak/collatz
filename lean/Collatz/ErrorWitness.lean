import Collatz.ClockError
import Collatz.MissIntervals
import Collatz.WinnerWord

/-!
# Reading the error off a winning word

Suppose a word $w$ with $n$ letters, $h$ of them
rises, takes $x$ to $y$. The exact path equation is
$$
      2^n y=3^h x+C(w)
$$
(`ResidueProduct.Line`). Recall that the **tag** of
$w$ (`Multiplier.tag`) is $\lfloor C(w)/3^h\rfloor$.
It depends on the order of the letters.

If this visit attains the best multiplier
(`Multiplier.passes`), substituting $P_n(y)=3^h$
gives $D_n(y)=x+\operatorname{tag}(w)$. The estimate
therefore overshoots by at least this tag.

If the word also wins ties (`Multiplier.Live`),
[the one-copy test](Chapter25.html) gives an exact
answer on every representative $x\ge2^n$. The actual
minimum is $x$. Thus for any cutoff $N$, a false
negative occurs precisely when
$$
      x<N\le x+\operatorname{tag}(w).
$$
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {w : Word} {x y n N : Nat}

theorem estimate_tag (r : Line w x y) (p : passes x w.length) :
    profileStart w.length y=x+tag w := by
  have l : walk w.length x=y := r.orbit_eq
  rw [passes,l,path_count r] at p
  rw [profileStart,p,show 2^w.length*y=_ from r,tag,Nat.add_comm (3^_*_),
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_comm]

theorem tag_lower (r : Line w x y) (p : passes x w.length) :
    tag w≤excess w.length y := by
  have := input_le (Nat.le_refl w.length) (show walk w.length x=y from r.orbit_eq)
  rw [excess,estimate_tag r p]
  omega

theorem large_input (h : 2^n≤x) (p : ¬Loss x n) : leastInput n (walk n x)=x := by
  obtain ⟨s,l,a⟩ := (least_spec n (walk n x)).1
  exact Nat.le_antisymm (input_le (Nat.le_refl _) rfl) ((winner_large h p).least.2 _ _ l a)

theorem live_error (r : Line w x y) (a : Live w) (b : 2^w.length≤x) :
    leastInput w.length y=x ∧ profileStart w.length y=x+tag w ∧
    excess w.length y=tag w := by
  have p := (live_iff r).mp a
  have l := large_input b p
  rw [show walk w.length x=y from r.orbit_eq] at l
  have e := estimate_tag r (passes_of_survives p)
  exact ⟨l,e,by rw [excess,e,l];omega⟩

theorem live_miss (r : Line w x y) (a : Live w) (b : 2^w.length≤x) :
    Miss w.length y N ↔ x<N ∧ N≤x+tag w := by
  obtain ⟨l,e,_⟩ := live_error r a b
  rw [miss_iff,l,e]

/-!
# A whole progression of examples

The first binary representative of $w$ is $r<2^n$
(`ResidueProduct.firstSource`), and it ends at $z$
(`ResidueProduct.residue`). Adding $j2^n$ to the
start preserves the word and adds $j3^h$ to the
endpoint. Thus a **single** winning word works for
arbitrarily large heights. The size of the error
stays fixed on this progression.
-/

theorem live_progression (a : Live w) {j : Nat} (p : 0<j) :
    let x := firstSource w+2^w.length*j
    let y := residue w+3^ones w*j
    walk w.length x=y ∧ leastInput w.length y=x ∧
    profileStart w.length y=x+tag w ∧ excess w.length y=tag w := by
  have r := (source_path w).periods j
  have := Nat.le_mul_of_pos_right (2^w.length) p
  exact ⟨r.orbit_eq,live_error r a (by omega)⟩

theorem late_error (a : Live w) (B : Nat) :
    ∃ y, B<y ∧ excess w.length y=tag w ∧
    AtProfile w.length y (leastInput w.length y) w.length := by
  obtain ⟨q,l,_,g⟩ := live_progression a (Nat.succ_pos B)
  refine ⟨_,?_,g,?_⟩
  · have := Nat.le_mul_of_pos_left B.succ (Nat.pow_pos (a:=3) (by decide) (n:=ones w))
    omega
  rw [l,← q]
  exact winner_profile ((live_iff ((source_path w).periods (B+1))).mp a)

theorem tag_quarter (a : Live w) : 4*tag w≤w.length := by
  obtain ⟨y,_,h,_⟩ := late_error a 0
  rw [← h]
  exact excess_quarter ..

/-!
# Eight rows at step 51

Try to keep the multiplier at least one while staying
as close as possible to one. At each step take a fall
if allowed and otherwise rise. With $i$ steps and $h$
rises already taken this means rising if $3^h<2^{i+1}$.
This is `Multiplier.lowWord`.

At length 51 the resulting word has 33 rises. Its
first representative is $352581544991739$ and its
tag is eight. Use the [profile check](Chapter24.html)
to exclude a larger multiplier. To test for a smaller
start it suffices to inspect four rows. Indeed the
estimate is eight above the exhibited start and can
be at most $\lfloor51/4\rfloor=12$ above the minimum.
-/

def lowWord : Nat → Word
  | 0 => []
  | n+1 =>
    let w := lowWord n
    w++[decide (3^ones w<2^(n+1))]

/-- Starting point chosen by the rule in the text. -/
def start51 := 352581544991739
def end51 := 870424693770230

theorem visit51 : walk 51 start51=end51 ∧ oddCount 51 start51=33 := by
  decide +kernel

theorem cap51 : profileLe 51 end51 (3^33)=true := by
  decide +kernel

theorem word51 : (lowWord 51).length=51 ∧ ones (lowWord 51)=33 ∧
    Line (lowWord 51) start51 end51 ∧ tag (lowWord 51)=8 := by
  unfold Line
  decide +kernel

theorem prediction51 : passes start51 51 ∧ profileStart 51 end51=start51+8 := by
  have q := profile_ge start51 51
  rw [visit51.1,visit51.2] at q
  have h := Nat.le_antisymm ((profileLe_iff ..).mp cap51) q
  rw [passes,visit51.1,visit51.2,profileStart,h]
  decide +kernel

theorem four51 : ∀ j : Fin 4, ∀ i : Fin 52, walk i.val (start51-4+j.val)≠end51 := by
  decide +kernel

theorem least_within {d r : Nat} (l : walk n x=y)
    (c : profileStart n y=x+d) (h : n/4≤d+r) (u : r≤x)
    (q : ∀ j : Fin r, ∀ i : Fin (n+1), walk i.val (x-r+j.val)≠y) :
    leastInput n y=x := by
  have b : leastInput n y≤x := input_le (Nat.le_refl _) l
  have a := excess_quarter n y
  rw [excess,c] at a
  apply Classical.byContradiction
  intro z
  obtain ⟨s,g,e⟩ := (least_spec n y).1
  let j : Fin r := ⟨leastInput n y-(x-r),by omega⟩
  have k : x-r+j.val=leastInput n y := by
    change x-r+(leastInput n y-(x-r))=_
    omega
  exact q j ⟨s,by omega⟩ ((congrArg (walk s) k).trans e)

theorem least51 : leastInput 51 end51=start51 :=
  least_within (r:=4) visit51.1 prediction51.2 (by decide) (by decide) four51

theorem certified_live (r : Line w x y) (m : w.length=n)
    (h : leastInput n y=x) (a : passes x n) : Live w := by
  rw [live_iff r,m]
  apply least_wins_of_profile
  · rw [show walk n x=y by rw [← m];exact r.orbit_eq]
    have e := least_spec n y
    rwa [h] at e
  exact ⟨Nat.le_refl _,rfl,by rw [a]⟩

theorem live51 : Live (lowWord 51) :=
  certified_live word51.2.2.1 word51.1 least51 prediction51.1

theorem all_copies {d h j : Nat} (r : Line w x y) (l : Live w)
    (b : leastInput n y=x) (m : w.length=n) (k : ones w=h) (e : tag w=d) :
    let u := x+2^n*j
    let z := y+3^h*j
    leastInput n z=u ∧ excess n z=d ∧ (Miss n z N ↔ u<N ∧ N≤u+d) := by
  subst n h d
  have q : leastInput w.length (y+3^ones w*j)=x+2^w.length*j := by
    rcases j with _|j
    · simpa using b
    have := Nat.le_mul_of_pos_right (2^w.length) (show 0<j+1 by omega)
    exact (live_error (r.periods _) l (by omega)).1
  have p := estimate_tag (r.periods j) (passes_of_survives ((live_iff (r.periods j)).mp l))
  dsimp only
  rw [miss_iff,excess,q,p]
  omega

theorem eight_rows (j : Nat) :
    let x := start51+2^51*j
    let y := end51+3^33*j
    leastInput 51 y=x ∧ excess 51 y=8 ∧ (Miss 51 y N ↔ x<N ∧ N≤x+8) :=
  all_copies word51.2.2.1 live51 least51 word51.1 word51.2.1 word51.2.2.2

end Collatz.Multiplier
