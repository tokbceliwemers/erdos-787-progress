# Fourier dichotomy for the rank-one two-step witness problem

Let
\[
S=\{a+dj:0\le j<s\},\qquad d>0,
\]
be a full arithmetic progression, and put
\[
W_1=(S\mathbin{\hat+}S)\cap A,\qquad
W_2=(W_1\mathbin{\hat+}W_1)\cap A.
\]
Write \(k=M(A)\), \(m=|W_1|\), and \(u=|W_2|\). Assume the induced
conflict graph on \(W_1\) has independence number at most \(k\), as it
does for this definition of \(k\), and assume \(m\ge2k\).

## Affine interval model and a verified dichotomy

Every element of \(W_1\) has a unique form \(2a+d x\), where
\(x\in I:=\{1,\ldots,2s-3\}\). Let \(U\subseteq I\) be the index set
of \(W_1\), and set \(R=|I|=2s-3\) and \(p=m/R\). Every sum of two
elements of \(W_1\) has the form \(4a+d z\), with
\(z\in I+I\subseteq\{2,\ldots,4s-6\}\). Let \(Z\) be the indices
corresponding to \(W_2\); then \(|Z|=u\). Work in
\(\mathbb Z/Q\mathbb Z\) with \(Q=8s\). The supports \(I\) and \(I+I\)
do not wrap, so all the convolution counts below are the ordinary
integer counts. The progression step and translate do not affect
additive equalities.

Regard \(1_U\) and \(1_I\) as functions on this cyclic group, and set
\[
f=1_U-p1_I,\qquad
\widehat f(r)=\sum_{x\pmod Q}f(x)e^{-2\pi i r x/Q},\qquad
\Lambda=\max_r|\widehat f(r)|.
\]
The convolution identity is
\[
1_U*1_U=p^2(1_I*1_I)+2p(1_I*f)+f*f.
\tag{1}
\]
With counting-measure \(\ell^2\) norm and this unnormalized Fourier
transform, Parseval gives
\[
\|f*f\|_2^2
=Q^{-1}\sum_r|\widehat f(r)|^4
\le\Lambda^2\|f\|_2^2
\le\Lambda^2pR,
\]
because \(\|f\|_2^2=p(1-p)R\). Also
\[
\|1_I*f\|_2^2
=Q^{-1}\sum_r|\widehat{1_I}(r)|^2|\widehat f(r)|^2
\le\Lambda^2R.
\]
Thus the error \(E:=2p(1_I*f)+f*f\) in (1) obeys
\[
\|E\|_2\le 3\Lambda\sqrt{pR}.
\tag{2}
\]

Let \(e\) be the number of edges in the conflict graph on \(W_1\).
Turán's theorem and \(m\ge2k\) give
\[
2e\ge m^2/k-m\ge m^2/(2k).
\]
Every such edge has its sum in \(W_2\). The convolution
\((1_U*1_U)(z)\) counts its two orders, and may additionally count
diagonal pairs, so
\[
\frac{m^2}{2k}
\le 2e
\le\sum_{z\in Z}(1_U*1_U)(z).
\]
Since \((1_I*1_I)(z)\le R\), (1), (2), and Cauchy--Schwarz imply
\[
\frac{m^2}{2k}
\le p^2Ru+3\Lambda\sqrt{pRu}.
\tag{3}
\]
Consequently there are absolute \(c_0,c_1>0\) such that
\[
\boxed{\quad
u\ge c_0\,\frac Rk
\quad\text{or}\quad
\Lambda\ge c_1\,\frac{p^{3/2}R}{\sqrt{k}}.
\quad}
\tag{4}
\]
Indeed, if \(u<c_0R/k\), then \(p^2Ru<c_0m^2/k\);
substituting this in (3) and using \(m=pR\) gives the second
alternative. Since \(R=\Theta(s)\), this is the proposed
\(u\gg N/k\) versus large-frequency dichotomy when \(s\asymp N\).
The size condition \(m\ge2k\) is essential for this Turán step. For
example, if the one-step bound
\(m\ge c_*s\log(2k)/k\) is available (which requires \(s\ge4k^2\)
in the cited version), then the additional explicit condition
\(c_*s\log(2k)/k\ge2k\) ensures it.

## What the large-frequency alternative gives, and the unresolved step

The large-frequency branch gives a nonzero character \(r\) (the zero
coefficient vanishes by the definition of \(p\)) with
\[
\left|\sum_{x\in I}(1_U(x)-p)e^{-2\pi i r x/Q}\right|
\ge c_1p^{3/2}R/\sqrt{k}.
\tag{5}
\]
This is a phase-weighted discrepancy, of relative size at least
\(c_1\sqrt{p/k}\) compared with \(m=pR\). A first attempt is to
partition \(U\) into a fixed number \(q\) of phase arcs and apply
Turán in each part. If \(m_j=|U\cap P_j|\), this gives
\[
\sum_j e_j\ge \sum_j\left(\frac{m_j^2}{2k}-\frac{m_j}{2}\right).
\]
When \(m\gg qk\), Cauchy--Schwarz makes this
\(\gg m^2/(qk)\). Even if the corresponding doubled phase arcs have
bounded overlap, bounding each target's representations by \(m\)
yields only a witness support estimate of order \(m/k=pR/k\) (up to
constants depending on \(q\)); (5) alone does not remove the factor
\(p\). If \(m\) is not larger than \(qk\), even this phase-partition
Turán estimate is too weak. More importantly,
the phase discrepancy (5) does not by itself say that any doubled arc
is avoided by \(Z\), or bound the number of representations of a
target in \(Z\).

The missing input is an independence-sensitive profile lemma: under
\(\alpha(G_{W_1})\le k\), a Fourier coefficient as large as (5) must
either force \(\gg R/k\) distinct targets in \(Z\), or produce an
independent subset of \(W_1\) larger than \(k\). A useful sufficient
form would control, on one or more phase arcs \(P\), both
\(|U\cap P|\) and the multiplicity profile
\[
\#\{(x,y)\in(U\cap P)^2:x\ne y,\ x+y=z\},\qquad z\in Z,
\]
with enough cross-arc separation to prevent the same target from
accounting for all Turán edges. No such lemma follows from (1)--(5),
and no power-saving two-step estimate is proved here.
