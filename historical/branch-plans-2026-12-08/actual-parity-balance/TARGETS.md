# Proof targets and acceptance gates

Notation and source references are defined in [README.md](README.md).

## 1. Three useful endpoints

The primary target is (B). A stronger, sufficient endpoint estimate is

\[
\boxed{(E_r^+(4L_r))^2\le8rL_r\qquad(r\ge6).}
\tag{E}
\]

Since \(L_r\ge128r\) for \(r\ge6\), (E) implies
\(E_r(4L_r)\le L_r/4\). The smaller indices already have exact descents.
Only this endpoint estimate is needed; proving
\((E_r^+(q))^2\le2rq\) at every \(q\le4L_r\) is stronger. [S4]

A separate route can target a coefficient crossing directly. At an actual
tail length \(q\), the exact condition is

\[
\boxed{2^{L_r+6+q}>3^{L_r+2+A_r(q)}.}
\tag{C}
\]

A proof of a first crossing must specify its total odd count \(s\) and
invoke the appropriate size threshold. The existing sufficient threshold
is \(N_r>2^{14}s^{15}/3\). This size inequality holds for every
\(1\le s\le4L_r\) when \(r\ge4\); the sharper exact finite thresholds cover
\(r=2,3\), and \(r=1\) has an explicit descent. A coefficient inequality by itself is
not an offset-free descent theorem. [S2]

## 2. What fixed precision does and does not provide

Write \(r=2u+\epsilon\). At any **fixed** length \(q\), each binary word
is the actual tail prefix on exactly one class \(u\bmod2^q\) on each
branch \(\epsilon\). Thus exactly \(\binom qa\) parameter classes have
\(a\) odd bits. Even the all-one word occurs for infinitely many ordinary
indices. These statements are exact, not independence assumptions. [S1]

The required choice is instead the coupled pair
\((r,q)=(r,8\cdot3^r+4)\). For example, index thirteen requires
\(q=12{,}754{,}588\); the all-index certificate ends at \(8192\).
Choosing a new residue representative that realizes a favorable word also
changes \(r\), hence the required length and initial growth. Counting rare
bad classes therefore does not exclude the particular class occupied by
the small ordinary integer \((r-\epsilon)/2\). The shared density
background explains this change of quantifiers.

**Acceptance gate:** a new bound must couple precision to the ordinary
size of the same index. Another fixed window or a binomial frequency
estimate is finite evidence, not the missing diagonal theorem.

## 3. Signed corrections relative to the expanding comparison word

Let \(W\) be the Thue–Morse coding \(0\mapsto110\), \(1\mapsto1110\),
and let \(A_W(Q)\) count its ones. Define \(D_{10}(Q)\) as the number of
positions with \(W=1,w_r=0\), and \(D_{01}(Q)\) with \(W=0,w_r=1\).
Exactly,

\[
A_r(Q)=A_W(Q)-D_{10}(Q)+D_{01}(Q).
\]

Consequently the sufficient signed requirement is the **exact** inequality

\[
\boxed{D_{10}(4L_r)-D_{01}(4L_r)
\ge A_W(4L_r)-\left\lfloor17L_r/8\right\rfloor.}
\tag{S}
\]

The right side is at least \((41L_r-8)/56\), using
\(A_W(Q)\ge(5Q-1)/7\). That lower estimate describes how much correction
is necessary; satisfying the lower estimate alone is not sufficient for
(S). The exact \(A_W(4L_r)\) remains on the required right side.

The proved mismatch bound counts \(D_{10}+D_{01}\) and guarantees only
one disagreement at \(Q=4L_r\). It controls neither the sign nor the
linear magnitude needed here. [S5]

## 4. Next arithmetic lemma to attempt

Make source dependence explicit in the finite parity guard. For a word
\(w\) of length \(q\), odd count \(a\), and ordered affine offset
\(\beta_w\), define

\[
F_w(x)=\frac{3^ax+\beta_w}{2^q},\qquad
J_{r,w}=3^{L_r+2+a}+c_r3^a+64\beta_w.
\]

The offset is computed from \(\beta_\varnothing=0\),
\(\beta_{w0}=\beta_w\), and
\(\beta_{w1}=3\beta_w+2^{|w|}\).

The word is actual at \(H_r\) precisely when
\(v_2(J_{r,w})\ge q+6\). All intermediate parity guards are included
in this equivalence. The first source-sensitive lemma to try is:

> For \(r\ge13\), \(q=4L_r\), and every word with
> \(a>\lfloor17L_r/8\rfloor\), prove
> \(v_2(J_{r,w})<q+6\).

This is an arithmetic formulation of the missing balance statement,
not an established estimate. It fixes the exact expression that a new
argument must control, including the ordered offset. A useful first
partial result would prove it on a specified infinite index subfamily
or eliminate a rigorously defined class of bad words.

The initial proof attempt should seek extra structure in
\(c_r3^a+64\beta_w\) forced jointly by the bad count and the residual
source, or a rational approximant extracted from **every** remaining bad
actual prefix. Any height estimate must charge defect positions and handle
exact equality. The existing late-prefix logarithmic-form estimate pays
height proportional to the preceding length and does not yield the needed
cumulative count; a new application must identify a precise gain beyond
that bound. [S6]

**Completion gate:** a uniform proof must reach (B), (E), or a certified
first crossing such as (C), with all finite exceptions covered. Partial
lemmas must state their remaining words and indices explicitly. No new
trajectory scan or proof claim is supplied by this brief.
