# Synthesis test: triple-sum coverage does not meet the source constraint

This note tests what the Fourier and triangle-transfer conclusions alone
can force in the small-\(W_2\) range. It does not construct a host with
both required independence bounds.

## A random three-fold-difference covering lemma

Let \(L\ge 10\), let \(u\le L\), and choose \(B\subseteq[L]\) by
independent Bernoulli sampling with probability \(\rho=u/L\). For every
integer \(t\in[2,L]\), there are \(\Theta(L^2)\) triples of distinct
\(a,b,c\in[L]\) with \(a+b-c=t\), uniformly in \(t\). Let \(X_t\) count
those triples for which \(a,b,c\in B\). Then
\[
\mathbb E X_t\asymp L^2\rho^3=\frac{u^3}{L}.
\]
The dependency sum for this 3-uniform event family is
\[
\Delta_t\ll L^3\rho^5+L^2\rho^4,
\]
since two distinct triples can share one or two vertices in
\(O(L^3)\) or \(O(L^2)\) ways, respectively. Janson's lower-tail bound
therefore gives
\[
\Pr(X_t=0)\le
\exp\!\left(-c\min\left\{\frac{u^3}{L},u\right\}\right).
\tag{1}
\]
In particular, there exists a sampled \(B\) with
\[
\bigl|[2,L]\setminus(2B-B)\bigr|
\le L\exp\!\left(-c'\min\left\{\frac{u^3}{L},u\right\}\right),
\qquad |B|=(1+o(1))u.
\tag{2}
\]
This conclusion is a coverage statement, not a small-doubling statement.

Apply it with \(L=4s\) and \(u\asymp s/k^{2-\delta}\), where
\(0<\delta<1\) is fixed and \(s/k^3\to\infty\). Then
\[
\frac{u^3}{L}\asymp \frac{s^2}{k^{6-3\delta}}
=k^{3\delta}\left(\frac{s}{k^3}\right)^2\gg\log k,
\]
and \(u\gg\log k\). Thus the missed fraction in (2) is smaller than
\(\log(2k)/k\) for large \(k\). Consequently, the set inclusion
\(W_1\subseteq\tfrac12(2W_2-W_2)\) (even with a residual of size
\(O(s\log k/k)\)) is compatible, at the level of cardinalities, with
an unstructured \(W_2\) of the proposed small size. The crude triple
sumset obstruction \(u^3\ll s\) is absent in precisely the
\(s\gg k^3\) regime where the triangle transfer can absorb its
\(O(k^2)\) clean residual.

## Fourier bias can coexist with that coverage marginal

Let \(I=[1,2s-3]\), \(R=|I|\), and choose a central interval
\(J\subset [3,2s-3]\) of length \(\ell\asymp s\log(2k)/k=o(s)\).
For a realization \(B\)
as in (2), its total missed set in \([2,4s]\) has size \(o(\ell)\).
Hence
\[
U=J\cap\{x:2x\in 2B-B\}
\]
has size \((1-o(1))\ell\), and every \(x\in U\) belongs to
\(\tfrac12(2B-B)\). For the Fourier transform on \(\mathbb Z/(8s)\),
the coefficient of \(1_I\) at frequency \(4\) is \(O(1)\), whereas
the coefficient of \(1_J\) has magnitude \(\asymp\ell\). Removing
\(o(\ell)\) points changes a Fourier coefficient by \(o(\ell)\).
Thus \(f=1_U-(|U|/R)1_I\) has
\[
|\widehat f(4)|\gg |U|.
\]
This is stronger than the large-frequency threshold
\((|U|/R)^{3/2}R/\sqrt{k}\), by a factor of order
\(k/\sqrt{\log k}\) in the one-step density range.

This marginal model fails the source independence condition in a
transparent way. If \(J=[a,a+\ell-1]\), each of
\[
[1,\lfloor(a-1)/2\rfloor]
\quad\text{and}\quad
[\lceil(a+\ell)/2\rceil,s]
\]
is independent in the source conflict graph when the witness-index
set is contained in \(J\): the first interval's pair sums lie below
\(J\), the second's lie above it. The larger independent interval has
size at least \(s/2-\ell/4-O(1)\), much larger than \(k\) when
\(s\gg k\). So this construction is not a counterexample to the
two-layer problem. It shows that triangle-sum coverage and the
Fourier large-coefficient alternative, even together, do not use the
independence bound on the source AP.

## Exact unresolved interaction

The triangle transfer supplies containment in a three-fold difference
set, and (1)--(2) show that such a set can cover nearly all relevant
indices at the proposed \(u\)-scale. The Fourier dichotomy supplies only
a coefficient of relative size \(\gg\sqrt{p/k}\), which can be much
smaller than the block bias above. Neither fact contradicts the
source-independent-set obstruction by itself. A genuine synthesis must
use \(\alpha(G_A[S])\le k\) to turn this small Fourier discrepancy into
a quantitative restriction on \(U\) that is incompatible with its
coverage by \(2W_2-W_2\), while also retaining
\(\alpha(G_A[W_1])\le k\). No such bridge or actual two-layer
counterexample is obtained here.
