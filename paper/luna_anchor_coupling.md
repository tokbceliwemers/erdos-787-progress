# Anchor-bin reuse: what the direct count yields

Let \(A\subset\mathbb Z_{>0}\) be finite, \(k=M(A)\), \(W_1\subseteq A\),
and \(W_2=(W_1\mathbin{\hat+}W_1)\cap A\). Write \(m=|W_1|\),
\(u=|W_2|>0\). Let \(D\subseteq W_1\) be maximal independent in the
conflict graph on \(W_1\), with \(t=|D|\le k\). Assign every
\(x\in W_1\setminus D\) to one \(d\in D\) such that \(x+d\in W_2\),
and call the disjoint assignment classes \(X_d\). Put
\(s_d=|X_d|\), \(V_d=X_d+d\subseteq W_2\), and
\(M=\sum_ds_d=m-t\). Translation is injective, so \(s_d=|V_d|\le u\).

## Exact incidence and triple bounds

At least \(M/2\) assigned vertices lie in bins with
\(s_d\ge M/(2t)\): the smaller bins contribute less than \(M/2\).
Hence there are at least \(M/(2u)\) such bins, and each has size at least
\(M/(2k)\). If \(M\ge4k^2\), then in each such bin Turán's bound and
\(\alpha(G_A[X_d])\le k\) give
\[
e(G_A[X_d])\ge \frac{s_d(s_d-k)}{2k}\ge \frac{s_d^2}{4k}
\ge \frac{M^2}{16k^3}.
\]
Every such edge \(xy\) has \(w=x+y\in W_2\). With
\(v=x+d\), \(v'=y+d\), it gives the true relation
\[
v,v',w\in W_2,\qquad v+v'=w+2d.
\tag{1}
\]
Thus there are at least \(M^3/(32uk^3)\) bin-labelled relations (1).

This direct aggregate count does not improve the one-layer bound. Its
trivial upper bound is
\[
\sum_d\binom{s_d}{2}\le \frac{uM}{2},
\]
so it yields only \(M/u\le O(k^{3/2})\). By contrast, applying Turán
once to all of \(W_1\) gives at least \(m(m-k)/(2k)\) edges, while each
target \(w\in W_2\) supports a matching of at most \(m/2\) pairs; hence
\(u\ge(m-k)/k\). The binwise triple count is therefore weaker than
the already available \(u\gtrsim m/k\). It does not give a power saving.

There is a genuine, but small, reuse consequence. For \(z\in W_2\), set
\(\mu(z)=|\{d:z\in V_d\}|\). Since \(\sum_z\mu(z)=M\) and
\(\mu(z)\le t\le k\),
\[
H=\{z\in W_2:\mu(z)\ge M/(2u)\}
\quad\text{satisfies}\quad
|H|\ge M/(2k).
\tag{2}
\]
In the proposed near-contraction regime \(u\le m/k^{1-\delta}\), with
\(m\ge2k\), (2) gives
\[
|H|\ge \frac{u}{4k^\delta},\qquad
\mu(z)\ge \frac{k^{1-\delta}}4\quad(z\in H).
\tag{3}
\]
This is a high-multiplicity set, not a near-cover of \(W_2\), and its size
may be only a \(k^{-\delta}\) fraction of \(W_2\).

## Obstruction to a common-core inference from incidence

The specific assertion that (3) forces a large common core in many
\(V_d\)'s is false for set systems. Fix \(0<\delta<1\), let \(r=k\),
and take \(u\) so large that \(u/k^{2\delta}\gg\log k\). Choose
independently and uniformly \(r\) subsets \(V_1,\ldots,V_r\) of a
fixed \(u\)-point set \(U\), each of size
\(pu\), where \(p=\lfloor k^{-\delta}u\rfloor/u\). Each pairwise
intersection has mean \(p^2u\); hypergeometric concentration and a
union bound show that some such family has
\[
|V_i|=(1+o(1))u/k^\delta,\qquad
|V_i\cap V_j|\le 2u/k^{2\delta}\quad(i\ne j).
\]
Every point has mean multiplicity \(k^{1-\delta}\), but no set of
size \(c\,u/k^\delta\) is contained in two of the \(V_i\)'s, for any
fixed \(c>0\) and large \(k\). Thus multiplicity alone cannot supply a
common dense subpart. This example is only an incidence obstruction;
it is not asserted to realize the additive equations (1) or to come
from a host with \(M(A)=k\).

The additive equations (1) add real information, but the direct count
above sees only their total number. The first missing step is to use
those equations jointly with the anchor constraint
\(d+d'\notin A\) for distinct \(d,d'\in D\), and with the full
\(\alpha(G_A)\le k\), to prove more than (2)--(3): for example, a
near-covering structured \(B\subseteq W_2\), or a stronger upper bound
on the total number of bin-labelled relations (1). No such implication
or actual-host counterexample is established here. In particular the
random set-system example rules out only the incidence-only common-core
argument, not the proposed unrestricted conclusion.
