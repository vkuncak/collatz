import Collatz.TopGrid

/-!
# The last mark disappears

There are 65,504 allowed rows. After 11 steps 83
marks remain, after 12 there are 38 and after 13
there are none. Thus there is no path through
14 allowed rows.

The compiled check (`Gap.checkedTop`) certifies
emptiness at step 13 and the five small cases. It
uses `native_decide`, with its additional axiom for
the computed answer. The intermediate counts are
diagnostics in the
[reproduction script](https://github.com/vkuncak/collatz/blob/main/research_directions/inverse-error-2026-12-15/check_top.py).
The proof that the computation suffices for every
starting size is separate (`Gap.stop_top`).
-/

namespace Collatz.Gap

theorem checkedTop : verifiedTop=true := by native_decide

end Collatz.Gap
