# Independent review of the sufficient-set premise and global merger bridge

Date: 8 December 2026. Reviewer: arithmetic direction, separate from
the global author. The reviewed canonical files and their exact hashes
are recorded in global_review.json.

**Disposition: accepted with the stated hypotheses.** The source audit,
global proof, report fragment, exact driver and receipt have been read.
The new universal smaller-S merger coverage remains unproved. The
review distinguishes that missing assertion from both the published
hitting theorem and its finite-graph reconstruction.

## 1. Independent primary-source inspection

I directly opened the actual local images of printed pages 16, 22
and 23 of arXiv:1204.3904v2. The PDF has SHA-256
84f8274c630c73d0886b5352dfcd261a6f9d027a9d474ab0e422234e17a78d8a;
the three image hashes are recorded in the review receipt. The title
page was additionally read by text extraction, confirming the v2
header dated 20 April 2012. Its November 2024 compiled date is not
mistaken for a new revision.

Page 16 distinguishes the forward, cycle and backward notions and
defines strong sufficiency using all three. Pages 22--23 give the
claimed forward and cycle conclusion for 20 modulo 27. They do not
give backward sufficiency for this set or assert that every positive
orbit meets it. In particular the trivial cycle is excluded from
the relevant hitting requirement.

The displayed theorem, definitions, proof continuation and graph are
legible in the inspected images. No page range beyond those three
has been visually reviewed here, and placeholder image responses
are not counted as inspection.

The paper's parenthetical consecutive-odd-edge examples do not list
all four paths in the residual graph. Direct reconstruction gives
1-2-17, 7-11-17, 19-2-17 and 25-11-17; all four have the required
two even edges afterward. The global note correctly checks all
retained edges instead of relying on that abbreviated list.

## 2. The finite-potential reconstruction

After the selected residue is removed, the incoming chain 10,5,16
can only be transient. Residue 13 immediately forces 20. An orbit
entering residue 26 and avoiding 20 would have to continue its odd
self-loop forever; a positive integer has only finitely many
consecutive odd shortcut inputs. It is not necessary, or correct
in general, to assert that 26 can occur only once before its exit.
The global note uses the valid finite-run argument.

The eventual twelve-vertex tail and all nineteen colored edges are
correct. The potential inequality telescopes to 2o-h<=2. Every odd
input outside the trivial cycle is at least three, so its multiplicative
ratio is at most 5/3; every even input has ratio 1/2. This supplies
the stated contraction to zero along the residual tail, contradicting
positive integrality. It is a complete finite certificate combined
with an ordinary uniform argument for the already known hitting
conclusion. It is not a smaller-source coverage theorem.

The independent driver derives edges from positive representatives
modulo 54, then recovers the potential by exact relaxation rather
than importing the author's table. It also enumerates all ten simple
cycles, checks their odd-edge proportions, and checks the finite-path
rounding boundary. Long actual odd runs in residue 26 provide a
control of the subtle pruning step.

The only requested wording correction is resolved in the final
fragment: the contraction explicitly starts on an eventual residual
tail, with x its initial state. The full proof already had this scope.

## 3. Conditional induction on S

The explicit base 20 reaches one. For every larger S member, an
actual merger with a strictly smaller S member makes strong
induction valid, irrespective of the merger checkpoint's size or
the two unequal step counts. The proof does not require a forward
descent from the larger source itself.

If a positive nonterminating orbit repeats a state, its eventual
cycle is nontrivial. If it never repeats, it eventually leaves every
finite set and therefore diverges. The two exact published hitting
properties put an S member on either kind of orbit. Thus termination
of every S member would prove Collatz.

The hypothesis requiring such a smaller merger for every nonbase
index is clearly stated and not supplied by the primary theorem,
finite searches or an individual infinite progression. A restricted
least nonterminating S member is not assumed odd. The automatic
predecessor outside S and the separate finite-map countermodel
correctly explain why membership cannot be dropped from induction.

## 4. The exact affine membership guard

For D>0, the congruence Ax+B=20D modulo 27D says precisely that
(Ax+B)/D is an integer in the residue class 20 modulo 27. The strict
size inequalities then force a positive S member smaller than x.
After x=27k+20 is substituted, divisibility of
20A+B-20D by 27 is necessary, and the exact target index is
(Ak+c)/D. Its interval is 0<=ell<k. No common-factor cancellation
is required, and an unreduced denominator does not invalidate the test.

Chronological validity remains a separate requirement. The independent
negative control x=290, y=47 satisfies the raw congruence and size
guard for (A,D,B)=(8,48,-64), but the proposed words 0000 and 001
are not actual at those sources. Their actual endpoints at the
claimed lengths are 164 and 161, not a shared checkpoint. This
tests the significance of the explicit chronological guards; it
does not claim that these two ordinary trajectories never merge.

## 5. The two-arm family and the earlier source translation

For x=128+1296t and y=20+216t, all affine parity guards hold for
every integer t>=0. The two words end at 8+81t. Both sources belong
to S and their size difference has positive constant and slope.
Combining the fixed template's binary and ternary guards gives
exactly k=4 modulo 48. The independent coefficientwise check proves
the same uniform parameter guards; it does not infer them from
sampled values of t.

The source 128 reaches the trivial cycle without another S member
on its path, yet merges with 20 at 8. Thus literal forward return
to S would be a stronger and unnecessarily restrictive search
requirement than the stated merger condition.

The old Mersenne sources have residues zero or one modulo three,
so they are not a pre-existing cover of S. For the separately
prescribed residual family, the initial five certified valuations
give C_5=871639 without restarting the cofactor. The displayed
state 2y_5 is indeed 20 modulo 27 and occurs at time 15 from 2z,
or time 14 from z. Its uniform actualness uses the cited inherited
prefix theorem. It does not cover all of S or prove a smaller-S
merger for those states.

## 6. Verification record and limits

The independent exact controls are recorded in global_review_controls.json.
The global author's 88-assertion receipt and all eight input bindings
were inspected; the author's controls are not added to the independent
total and its driver was not rerun by this review. The review driver
also verifies the available local primary PDF and image hashes, while
clearly distinguishing that byte check from the direct visual
inspection recorded above.

The receipt binds final canonical files and the inherited inputs,
this review and its separate driver and controls. No authored proof,
frozen component, report or Git state was edited by this review.
No universal smaller-S coverage, Collatz proof, external peer review,
whole-paper audit, historical-suite replay or Lean replay is claimed.
