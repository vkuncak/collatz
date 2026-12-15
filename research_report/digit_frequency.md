# A digit constraint for the exact shortcut

[Chapter 52](../lean/book/Chapter52.html) ·
[Guide](../guide/digit_frequency.md) ·
[Dependencies](../lean/digit_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#28-visits-to-one-binary-digit)

Which information about exact trajectories survives when
the hardware overflows? The [machine map](machine_words.md)
has a finite graph. We can use that graph as an **auxiliary**
calculation without discarding any high bits of the trajectory
under study.

## How to count interruptions

Number the bits from zero. Write $L=2^b$ with $b>0$,
$B_b(x)=\lfloor x/L\rfloor\bmod2$, and
$$
 h_f(t,x)=\sum_{i<t}(f^i(x)\bmod2),\qquad
 H_{b,f}(t,x)=\sum_{i<t} B_b(f^i(x)).
$$
Both count inputs, omitting the endpoint.
When $B_b(x)=0$ and $r=x\bmod L$, the difference
$T(x)-T(r)$ is a multiple of $L$. For $B_b(x)=1$ the
difference is $L/2$ modulo $L$. Current parity agrees
in either case.

Assume a uniform estimate $mh\le\ell t+D$ on the
lower-half machine $W_{b+1}$ at **all** lengths.
For any map $f$ with $f(x)\equiv T(x)\pmod L$, follow that
machine from $r$ through the first set bit, **including**
the parity of this last input. Resume from the true next
low part. Thus
$$
 mh_f(t,x)\le \ell t + D(H_{b,f}(t,x)+1).
$$
On a closed path the final $+1$ can be omitted. Apply
the inequality to $D+1$ laps. An excess of even one unit
per lap would exceed the final allowance $D$.
See [DigitLedger](../lean/Collatz/DigitLedger.lean) and
[DigitCharge](../lean/Collatz/DigitCharge.lean). This argument
uses no numerical scan.

## A sharp finite score bound

For $b=31$, $(m,\ell,D)=(5,3,104)$ works. Starting from
any $0\le r<2^{31}$, score $+2$ on an odd input and $-3$
on an even input. Check until the first nonpositive
score after time zero. If every check succeeds with maximum
at most 104, an arbitrary continuation obeys the bound by
restarting with score zero. This also covers incomplete final
pieces. The witness $r=1\,346\,327\,551$ has 112 odd inputs
in 152 steps and attains 104. The intercept is optimal
at the chosen slope.

Even starts and starts congruent to 1 modulo 4 are handled
symbolically. The other $2^{29}$ starts take at most 720
test steps each. The check uses a constant number of words
and no stored trajectories. The [checker](../lean/DigitScan.lean)
runs in compiled Lean. [DigitTests](../lean/Collatz/DigitTests.lean)
and [DigitCap](../lean/Collatz/DigitCap.lean) prove its
soundness. The witness uses kernel reduction. The Boolean
equality `Digit.checked` in [DigitNative](../lean/Collatz/DigitNative.lean)
uses `native_decide`. It is independent of both earlier
compiled checks `DropScan.checked32` and `Wrap.checked32`.

## Height and visits

Let $f(x)\le T(x)$ with the low-bit agreement above.
Suppose its $t$ inputs are all at least $2^{15}$.
Let $y=f^t(x)>0$. Since $98305^{253}\le 32768^{253}2^{401}$,
$$
 2^{253t}y^{253} \le 2^{401h}x^{253}.
$$
Indeed an odd step has $2f(x)\le3x+1\le(98305/32768)x$.
An even step simply has $2f(x)\le x$. If $x\le 2^k y$ then
$253t\le401h+253k$. Eliminate $h$ using the transfer
inequality with the score above. With $H=H_{31,f}(t,x)$,
$$
 \boxed{62t\le41704(H+1)+1265k.}
$$
This bound holds on finite segments, without a convergence or
cycle assumption. [DigitGain](../lean/Collatz/DigitGain.lean)
and [DigitDensity](../lean/Collatz/DigitDensity.lean) give the
integer proof.

## Frequency on an exact counterexample

If $x>0$ never reaches 1 under $T$, every iterate exceeds
$2^{20}$ by the kernel theorem `Prefix.reaches20`. Thus
any $k$ with $x<2^{k+20}$ works for the **entire** future in
the previous bound (`Digit.infinite31`). Dividing by $t$
shows that the limiting inferior of $H/t$ is at least
$31/20852$. This last limit interpretation is in prose.
On a nontrivial cycle we can put $k=0$ and omit the
extra allowance. For any return time $t$ we have
$$
 \boxed{31t \le 20852\,H_{31,T}(t,x).}
$$
This is `Digit.cycle31`. It requires more than one set
digit per 673 steps **on average**. There is no uniform
gap conclusion from that inequality for an unbounded
trajectory.

## A bounded exact search

Stop at a value at most $2^{20}$ or at bit 31 set.
For $x<2^{k+20}$ the first such time is at most
$$
   \left\lfloor(41704+1265k)/62\right\rfloor+1.
$$
Otherwise the segment including the endpoint stays
above $2^{20}$ with $H=0$, contradicting the bound on
height and visits. For every $x<2^{64}$ take $k=44$,
giving 1571. Alternatively test **only** the first 673
inputs. If all fail, the endpoint is strictly smaller
than a positive start. Indeed a nondecreasing endpoint
would allow $k=0$. Both searches keep the full numerator.

[DigitGate](../lean/Collatz/DigitGate.lean) computes the first
qualifying time. Together with the kernel proof of the small
interval we obtain `Digit.enough31`. Convergence at every
positive integer with bit 31 set suffices for the conjecture.
This target has natural density one half, far above that of
[earlier targets](../lean/book/Chapter05.html). What the
argument adds is a quantitative visit bound for an individual
bit and a comparison with height.

## A 64-bit consequence

The same calculation applies to $f=W_{64}$ because reduction
modulo $2^{63}$ preserves the next low 31 bits, and $W_{64}$
never exceeds $T$ on the same input. On a trajectory avoiding
both exits, every state after step one is below $2^{63}$ and
above $2^{32}$. The latter uses `Wrap.lower_limit` and the
separate compiled check for **exact** trajectories through
$2^{32}$. Thus $k=31$ works on **every** later segment.
With $H=0$, the inequality gives $62t\le80919$, hence
$t\le1305$. Every 1306 such inputs include a set bit 31.
Any lap has $31t\le20852H$ as well.
[WrapDigit](../lean/Collatz/WrapDigit.lean) proves these
restrictions. Neither excludes all long cycles.

## Prior methods

[Monks, Monks, Monks and Monks, Proposition 6.5](https://arxiv.org/abs/1204.3904)
use odd fractions on simple cycles of a residue graph to
force visits. Forbidding bit $b$ to be set leaves a deterministic
successor, the lower-half machine. [Nashida, Lemma 2.4 and Theorem 4.1](https://doi.org/10.5281/zenodo.23081448)
describes when such paths lift to 2-adic inputs and how to
prove termination with isolated expanding components.
The [companion preprint, Theorem 8.2](https://doi.org/10.5281/zenodo.23081492)
uses this method for weaker forms of the modulo-eight
questions of Yolcu, Aaronson and Heule. These references
supply context. Our proof of the frequency estimate is
independent. We did not locate the specific bit-31 bound
in the sources checked.

A contracting cycle condition can force eventual visits
without quantifying them. Here the bound on every finite
piece is what pays for occasional interruptions. A machine
cycle with $5h>3t$ rules out this score test at its own
width by repetition. Even then the machine cycle might
have no positive periodic lift. These two obstructions
need to be kept separate.

## The reverse implication

[Counting two columns](machine_criterion.md) gives an
equivalent formulation of unsigned termination at width
$b+1$. Ask whether the odd-count excess $5h-3t$ stays
bounded on exact walks with bit $b$ clear. The optimal
bound at bit 31 is 104. At bit 63 even finiteness is open.
