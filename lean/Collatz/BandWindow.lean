import Collatz.BandKey

/-!
# Pruning impossible combinations

Most of the $3^{25}$ words cannot remain high.
For example a pair produces a value below $L/2$.
The next odd step cannot overflow. To reject
many more impossible choices, track an interval
of possible current values (`Band.Window`).

We use units $U=2^{23}$, with the whole interval
represented by $L/U=2^{40}$ grid positions.
If $Ua\le x<Ub$, then
$$
             3Ua\le 3x+1<3Ub .
$$
So for a clear step divide the endpoints by two,
round outwards and intersect with the allowed
interval (`Band.Window.rise`). Use the other two
equations similarly. Rounding can leave extra
possibilities. We only discard a word when the
enclosing interval is empty.
-/

namespace Collatz.Band

def Window (a b x : Nat) : Prop := 8388608*a ≤ x ∧ x < 8388608*b

variable {a b x y : Nat}

theorem Window.live (h : Window a b x) : ¬ b≤a := by unfold Window at h;omega

theorem whole (h : High x) : Window (Q/4) Q x := by
  unfold High H L at h
  unfold Window Q
  omega

theorem Window.rise (h : Window a b x) (d : High y) (e : 2*y=3*x+1) :
    Window (3*a/2) (min Q ((3*b+1)/2)) y := by
  unfold High H L at d
  unfold Window at h ⊢
  unfold Q
  omega

theorem Window.pair (h : Window a b x) (d : High y) (e : 4*y=3*x+1) (s : y<L/2) :
    Window (max (Q/4) (3*a/4)) (min (Q/2) ((3*b+3)/4)) y := by
  unfold High H L at d
  unfold L at s
  unfold Window at h ⊢
  unfold Q
  omega

theorem Window.wrap (h : Window a b x) (d : High y) (e : 2*y+2*L=3*x+1) :
    Window (max (Q/4) (3*a/2-Q)) ((3*b+1)/2-Q) y := by
  unfold High H L at d
  unfold L at e
  unfold Window at h ⊢
  unfold Q
  omega

end Collatz.Band
