# Extension to every conductor

The uniform fixed-sum primitive Fourier theorem has the following further consequence. This remains a Fourier statement and does not prove full total-variation smoothing.

Let `K` be a compact interval in `(log_2 3,infinity)`. For every `A>0`, uniformly for `n>=k>=1`, `s/n in K`, and `xi mod3^k` with `3` not dividing `xi`,

\[
\left|\mathbb E_{a_1+\cdots+a_n=s}
 e^{2\pi i\xi[F_n(a)]_{3^k}/3^k}\right|
\ll_{A,K} k^{-A}.
\tag{C1}
\]

**Proof.** Modulo `3^k`, the first `n-k` terms in `F_n` vanish, leaving exactly the offset of the suffix of length `k`. Conditional on its total `T_k=t`, that suffix is a uniform positive composition of `t`. Choose a compact interval `K'` whose interior contains `K` and which is still inside `(log_2 3,infinity)`. The main theorem bounds the conditional character by `C_(A,K') k^(-A)` whenever `t/k in K'`. It remains to show

\[
\Pr(T_k/k\notin K'\mid S_n=s)\ll_K e^{-c_K k}.
\tag{C2}
\]

Choose independent `Geom(mu)` variables with `mu=s/n`. Their law conditioned on `S_n=s` is the required composition law. If `k<=n/2`, independence gives, for any event `E` determined by the suffix,

\[
\Pr(E\mid S_n=s)
\le \frac{\sup_u\Pr(S_{n-k}=u)}{\Pr(S_n=s)}\Pr(E)
\ll_K\sqrt{\frac{n}{n-k}}\Pr(E)
\ll_K\Pr(E).
\]

The local mass upper bound and the mass lower bound at the mean are the same uniform negative-binomial estimates used in the main proof. The unconditioned Chernoff bound gives `Pr(E)<=C exp(-c k)` for `E={T_k/k notin K'}`, uniformly in `mu in K`.

If `n/2<k<n`, the cruder estimate

\[
\Pr(E\mid S_n=s)\le \Pr(E)/\Pr(S_n=s)
\ll_K\sqrt n e^{-c_K k}\ll_K e^{-c'_K k}
\]

suffices, since `n<2k`. If `k=n`, the event is empty because `s/n in K`. This proves (C2), and averaging the conditional Fourier estimates proves (C1).

The conditional laws are not exactly projectively consistent: their suffix laws are mixtures over suffix totals. The argument shows that this mixture nevertheless retains rapid primitive decay at every conductor, because almost all suffix means remain in a compact supercritical interval. It still gives no summable control over the exponentially many high-conductor frequencies, so it does not defeat the support-entropy obstruction to full fine-scale smoothing.
