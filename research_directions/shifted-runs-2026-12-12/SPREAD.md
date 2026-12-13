# A stress test with growth distributed among short runs

This is a finite-horizon obstruction suggested by the
[concentration theorem](SWITCHES.md) and the
[finite descent criterion](WINDOW.md). We give actual positive
inputs at $20\bmod27$, uniform bounds on both shifted coordinates,
distinct factors even at logarithmic length, and growth in each
of the two compressed maps. This delineates the case left over by
the estimates.

## The family

For $k\ge1$ let $w=8+11k$, $M=2^k w$ and $R_q=1^q0$.
Form $2^k$ blocks in order. Block $i$, for $0\le i<2^k$, is
$R_7$ followed by the $k$ binary digits of $i$ including leading
zeros, encoding 0 as $R_4 R_5$ and 1 as $R_5 R_4$. Each block
has length $w$. The resulting word $V$ of length $M$ satisfies

* every length-$2w$ factor is distinct, so $O(\log M)$ bits
  identify every start where this many bits remain,
* there are exactly $(2k+1)2^k$ zeros, each following four,
  five or seven ones.

Indeed $R_7$ occurs exactly at block boundaries. Every length-$2w$
factor contains a whole block. Its first complete marker gives the
offset, and the block gives its unique number.

Prescribe $V R_4 R_4$ as shortcut input parities and impose
$x\equiv101\bmod243$. This fixes one class modulo
$243\cdot2^{M+10}$. Parity coding uses the whole affine numerator
$3^h x+C$ modulo $2^{M+10}$, with $h$ the prescribed odd count.
The numerator is integral after division exactly on one binary class.
Every earlier parity is then forced because a wrong bit leaves a
factor of two in the denominator forever. Combine by CRT and choose
$2^{M+10}\le x<244\cdot2^{M+10}$. In particular $x\in S$,
$\log_2 x=M+O(1)$, and every positive prefix in the window is
strictly above $x$, since one $R_q$ has multiplier $(3/2)^q/2>1$.

## Where the section is visited

Write $v$ for a shortcut value. Initially $v=x$ has
$v_3(x+1)=1$ and $v_3(x+7)=3$. Each odd step raises $v_3(v+1)$
by one. At the even exit $y$ of any run, $v_3(y+1)\ge4$.
The next value $y/2$ has shifted ternary valuation zero. One
odd step later the value $z$ satisfies
$$
 z+7=3(y+1+9)/4,\qquad (z-20)/27=(y+1-27)/36.
$$
Thus $v_3(z+7)=3$ and $v_3((z-20)/27)=1$. After any further odd
step in that run, $v+1$ is divisible by nine and $v_3(v+7)=1$.
Consequently the visits through time $M+1$ are **exactly** the
start and the positions immediately after each 01. Over the same
interval we have
$$
 v_2(v+1)\le7,\quad v_3(v+1)\le8,\quad
 v_2(v+7)\le5,\quad v_3(v+7)\le3.
$$
The third bound follows because $64\mid v+7$ would force 101101,
the first six digits from $-7$, whereas successive zeros are
separated by at least four ones. The two appended runs supply all
needed lookahead.

At the visits let $a=(v-20)/27$. Then $v_2(a+1)=1$ because
$v\equiv-1\bmod4$, and $v_3(a)=1$ by the calculation above or
the initial class. Each return has word $1^t01$ with
$t\ge3$ and multiplier $(3/2)^t(3/4)>1$. Hence $F$ grows on
all $(2k+1)2^k$ consecutive transitions.

## Transfer to the other maps

Set $J(a)=192a+147$. For such a return the representative satisfies
$$
 J(a)\equiv83\bmod128,\qquad F(J(a))=F(a),\qquad
 (v_2(J(a)+45),v_3(J(a)+45))=(7,1).
$$
Indeed $J(a)+45=192(a+1)$ and $a\equiv1\bmod4$.
To check the image, start at $27J(a)+20=192v+149$. The first
seven inputs have word 1000000, reaching $9(v+1)/2-1$ at
residue 26 as in [the single-class calculation](OBSTRUCTION.md).
After $t-1$ more odd steps the value is $3E-1$, where $E=y+1$
at the original even exit. Since the original exit word is 01,
$E\equiv3\bmod4$, so the new word ends in 00 with result
$(3E-1)/4=z$. This is the first landing in both cases.

The growing step from $a$ witnesses $J(a)\in H$.
At every adjacent pair of such returns, both compressed maps send
$J(a)$ to $J(F(a))$ because the omitted index $F(a)$ has a growing
successor and its representative is unique. Both accelerations
keep this step since the binary valuation is 7. The same physical
trajectory also grows on the [record clock](CLOCKS.md) starting
one step after $x$. The remaining bits through the second odd
step after the last zero of $V$ parse as 1 and 011, because every
zero is followed by at least two ones. Each output is canonical
by the next growing choice, using the extra lookahead.

Run [check_spread.py](check_spread.py) for $1\le k\le7$. At $k=7$
the 10,880-bit word has 1,920 increasing landing steps and 1,919
increasing compressed steps on an actual 10,897-bit input. The
factor test uses length 170. The word lengths grow without bound,
but the input changes each time.

## Assessment

The [finite descent theorem](WINDOW.md) needs a longer window than
the one freely prescribed by parity coding here. The construction
uses almost the entire available binary precision and has no
implication for infinite growth. It shows why limiting just the
largest runs or finding a fixed forbidden word does not suffice.

The next question is where the missing precision comes from once
the desired prefix exceeds the bit length of a *specified* source.
For the [residual problem](../../research_report/sections/residual_bridge_problem.tex)
a natural test is the exact integer numerator of a middle word
between a fixed surviving prefix and a backward suffix. Require
the original threshold, the binary source congruence, the ternary
backward lift and the numerator to hold simultaneously. A test
on parity counts alone loses the source at precisely this step.
