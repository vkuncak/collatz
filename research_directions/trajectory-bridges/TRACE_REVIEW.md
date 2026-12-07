# Independent review of the trajectory bridges

Review scope: the draft notes in the cross-coordinate and global directories,
their exact drivers, and the integrated section
collatz-trajectory-bridges/research_report/sections/trajectory_bridges.tex.
The repository proofs checked as dependencies were approx:crossing,
carryprune:budget, carryprune:barrier, and the reduction and three-place
product in chronological_approximants.tex.

This is a review of finite identities and explicitly conditional statements.
It does not establish a uniform residual-family exclusion or a proof of
Collatz.

## 1. Exact trace and integrated first-error lemma

All values in the integrated trace table match the independently regenerated
receipt:

| Index | Actual total | Formal total | Barrier | Reduced formal denominator |
|---:|---:|---:|---:|---:|
| 16 | 51 | 51 | 116 | 1 |
| 17 | 53 | 52 | 118 | 1 |
| 18 | 54 | 53 | 120 | 2 |
| 19 | 55 | 120 | 121 | \(2^{68}\) |
| 215 | 430 | 432 | 432 | \(2^{380}\) |
| 216 | 435 | 433 | 433 | \(2^{381}\) |
| 346 | 683 | 639 | 639 | \(2^{587}\) |

The time conventions are correct. The actual and formal binary evolutions
agree through residual time 52. At that time the formal seventeenth
checkpoint is still an integer, but it is even. The proposed next odd branch
is the first wrong branch, and its output at residual time 53 is a
half-integer. Thus the first mismatch of *valuations* is at index 17, the
first wrong binary *branch input* is time 52, and the first nonintegral binary
output is time 53. These are different events.

The report lemma with
\[
E_i=3^iz+B_i-2^{S_i}
\]
is sound. Its recurrence is
\[
E_{i+1}=3E_i+(4-2^{a_{i+1}})2^{S_i}.
\]
For \(a_{i+1}\ge1\), the second summand either vanishes or has valuation at
least \(S_i+1\). If \(m=v_2(E_i)\le S_i\), it cannot change the first
nonzero bit. Once \(S_k>m\), the endpoint valuation is \(m-S_k<0\), and
every dyadically integral completion has exactly \(m\) bits of precision.
The restriction \(S_k>m\) is necessary: at checkpoint 17 the raw sum has
precision 53 while the odd-center completions already have precision 52.

For the full J71 word the normalized source precision is exactly 52 bits,
the ordinary residual parameter precision exactly 53 bits, and the required
full precisions are 640 and 641 bits respectively. The independent
bit-by-bit parameter inverse reproduces the archived representative.

The actual descent data also agree:

- First shortcut descent: original time 604, residual time 434.
- First descended odd checkpoint: index 216, original time 605, residual
  time 435.
- \(0.457141<y_{216}/N<0.457142\).
- \(2.187506<\mathscr D_N(216)<2.187507\).
- The actual source reaches 1 at original shortcut time 1306.

The exact middle-decoding claim is valid. The middle has length 321 and
total 569. Its required numerator forces first valuation 2, then the actual
letters through global index 216, where total 435 exceeds barrier 433.
This is a finite rejection, not a uniform bound on future decode depth.

The full-prefix interval comparison is tied to that middle equation by
\[
2^{620}Z-3^{337}z=3^{321}B_{16}+2^{51}D.
\]
The trace driver now independently reconstructs the minimum and maximum
prefix words, verifies their archived numerators, and checks the required
numerator against those extrema.

### Editorial corrections communicated to the integrator

The opening sentence “Neither is a counterexample” is too strong if it is
read as claiming termination of every member of the parametric shadowing
family. “Neither construction supplies a counterexample” correctly
distinguishes the finite prefix from an unproved statement about its whole
future. The specific \(r=4\) source does reach 1.

“For this word \(m=52\). After its next step” should be rendered more
explicitly as “From checkpoint 18 onward” before stating uniform frozen
precision.

The draft trace note's multiplication typo was corrected to
\(v_2(Q_j+c t_j+z)=52\). The exhaustive control count is now described as
4,032 source/word pairs: 126 distinct binary words at 32 integer starts.

## 2. Cross-coordinate identities

The identities linking chronological sums, multiplier occupation, target
score, and completion increments follow directly from the affine recurrence.
In particular,
\[
\mathscr D_N(n)-1=\Gamma_n^{-1}(1-x_n/N)
\]
has the correct sign. It applies algebraically to a formal path; using it
as information about the actual source still requires admissibility.

The complementary-center statements for \(1\) and \(-N\) are correct because
\[
(y+1)-(y-N)=2^L.
\]
The odd parts are coprime, at least one shift has ternary valuation zero,
and unequal dyadic valuations have minimum exactly \(L\). The statement
properly excludes \(y=N\), where one shift vanishes.

### General guarded height band

The stronger proposition
\[
2^{D_n}N<x_n<2^{D_n+1}N
\]
is valid for every guarded prefix in the stated linear budget, including
formal prefixes.

For the lower bound, the leading coefficient is
\[
\Gamma_n=2^{D_n+\theta_n},\qquad 0<\theta_n<1,
\]
and the original-source affine offset is nonnegative. For the upper bound,
append \(D_n+1\) formal even letters. The initial canonical prefix and all
guarded blocks have coefficients above one. The appended coefficients remain
above one through the first \(D_n\) letters, and the last letter brings the
coefficient below one. This is therefore a first coefficient crossing as
an affine word.

Its odd count is still \(K=A+n\le4L\), and its total binary length is
\[
T_0+S_n+D_n+1=\lceil K\log_2 3\rceil.
\]
The proof of approx:crossing bounds the affine numerator by
\(K3^{K-1}\) using only the locations of odd letters and the earlier
coefficient guards. It does not use actual parity. The proof of
carryprune:budget supplies \(N>\tau(K)\) throughout the stated range.
The appended formal endpoint is consequently below \(N\). That endpoint
is \(x_n/2^{D_n+1}\), giving the upper bound. Appending formal even letters
is thus a valid proof device and is not an assertion about the actual next
parities.

The equality \(D_n=\lfloor\log_2(x_n/N)\rfloor\) follows from these strict
inequalities. It should not be extended outside the guarded linear-budget
hypotheses without an additional argument.

### Target-center three-place obstruction

For a hypothetical nonrepeating positive orbit and an actual critical
endpoint \(N<y_n<2N\), the expression
\[
2^{-e}3^{-v}(T_n+N)
>
\frac{N+1}{y_n-N}
\ge
\frac{N+1}{N-1}
>1
\]
is correct when \(e=v_2(y_n-N)\), \(v=v_3(y_n-N)<n\), and \(T_n>1\).
The condition \(v<n\) is essential for identifying it with the full natural
three-place product after reducing the rational approximant. The draft
correctly includes the additional-factor warning for \(v\ge n\).

The conclusion obstructs this specific target completion and these forms,
not all rational approximation. It neither assumes an algebraic real limit
nor assigns a future real tail to a finite example.

## 3. Global center and period arguments

The block defect identities
\[
K_c(W)=dC_W+u(2^s-3^\ell),\qquad
2^s(dy+u)=3^\ell(dx+u)+K_c(W)
\]
and the corresponding completion increment have correct signs and
normalizations.

The common-center primitive-word proof is sound. Zero-defect inverse maps
are homotheties about the same point and commute. Their two concatenations
have equal affine maps, binary lengths, and odd counts, hence the same
finite parity cylinder and the same binary word. The valuation encoding is
injective, so the valuation words commute. The elementary common-root lemma
then gives the unique primitive valuation word. No assertion about eventual
periodicity of arbitrary rational dyadic seeds is used.

For a center realized by a nonempty valuation word, its reduced numerator
and denominator are odd. A zero-defect block subtracts its total valuation
from \(v_2(dy+u)\); the terminal odd state has an even shifted numerator.
Thus the total of consecutive zero-defect blocks is at most the initial
valuation minus one, provided the shifted state is nonzero.

The family \(x_0(k)=2^{3k+1}-5\) is correct. It starts with exactly \(k\)
copies of \((1,2)\), and its next valuation is 3. The shifted state
identities at centers 5 and 7, constant chronological completions, and
smooth boundary cofactors all agree with direct iteration. The finite
source height grows with \(k\), so arbitrarily long finite shadows do not
contradict any fixed-source repetition budget.

The fixed-center defects \(-4,+6\) cancel with their proper chronological
weights. Phase-dependent smoothness therefore does not refute the
fixed-center prime-escape theorem. The note correctly avoids a termination
claim for the entire family.

The signed defect series is absolutely convergent under the stated
nonrepeating-orbit hypotheses, since its one-step total variation is bounded
by a constant times \(\sum_i t_i=3\alpha\). The inverse-anchor and
least-counterexample merger identities are also correct; they retain the
important distinction between a fixed-prefix completion and an arbitrary
inverse merger word.

## 4. Reproduced controls

The trace driver currently records status “passed” with 23,344 exact checks.
Besides the J71 and actual-source traces, it checks all 4,032 source/word
pairs for the denominator lemma and reconstructs the endpoint, parameter
cylinder, extrema, and missing-middle constraints independently.

The cross-coordinate driver was run independently. It reproduced actual
first odd descents at 216 and 661 for \(r=4,5\), the actual critical
checkpoint 660 for \(r=5\), and frozen formal precision 52 for J71.
The subsequent general height-band proof was reviewed as above.

The global driver was also rerun independently and reproduced:

- 1,364 valuation words and 28 common-center comparisons;
- 9,600 block-defect identities;
- 1,152 fixed-anchor identities;
- three mixed-center telescoping identities;
- the shadowing family for \(1\le k\le40\), with 860 boundary checks.

No substantive mathematical defect was found in the reviewed arguments.
The two scope/wording corrections above were sent to the parent and the
agent editing the integrated section.
