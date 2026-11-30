# Monotone-height quarter blocks in a Tao–Vu lift

Let \(N=2^d\), \(d\ge5\), and consider the one-representative lift
\[
A=\{r+Nh(r):r\in Q\subseteq[0,N)\},
\]
where
\[
Q_0=\{4m+1:0\le m<2L\},\quad
Q_1=\{8u+2:0\le u<L\},\quad L=N/8.
\]
Write
\[
x_m=4m+1+Nh_0(m),\quad
y_u=8u+2+Nh_1(u).
\]
The remaining residue layers may have arbitrary heights; they cannot be
targets for a sum of two \(Q_0\)-vertices unless its residue is in
\(Q_1\).

For \(p=m+n\), a sum of two distinct \(Q_0\)-residues has residue in
\(Q_1\) exactly when \(p\) is even. If \(p\) is even, put
\[
\varepsilon=\begin{cases}0,&p<2L,\\1,&p\ge2L,\end{cases}
\qquad u=(p-2L\varepsilon)/2.
\]
Then
\[
x_m+x_n=y_u
\quad\Longleftrightarrow\quad
h_1(u)=h_0(m)+h_0(n)+\varepsilon.
\tag{1}
\]
For odd \(p\), the residue has 2-adic valuation \(1\) with odd quotient
\(3\bmod4\), hence is not in \(Q\). Formula (1) is the actual
integer-height condition; modular membership alone is not a conflict.

## A strong one-piece monotonicity result

Assume \(h_0\) is nondecreasing on \(0,\ldots,2L-1\), and \(h_1\)
is monotone on \(0,\ldots,L-1\) (either nondecreasing or
nonincreasing). Then
\[
M(A)\ge L/2=N/16=2^{d-4}.
\tag{2}
\]
The heights may have arbitrary magnitude and arbitrarily many distinct
values.

If \(h_1\) is nondecreasing, use the two middle quarter-blocks
\[
B=[L/2,L-1],\qquad C=[L,3L/2-1].
\]
Each has \(L/2\) indices. For pairs from \(B\), \(L\le p\le2L-2\),
so there is no carry and any conflict target has
\(u=p/2\in[L/2,L-1]\). For pairs from \(C\),
\(2L\le p\le3L-2\), so there is one carry and any target has
\(v=(p-2L)/2\in[0,L/2-1]\). If both blocks contained a conflict,
(1) and monotonicity of \(h_0\) would give
\[
h_1(v)=h_0(a)+h_0(b)+1
 \ge2h_0(L)+1
 >2h_0(L-1)
 \ge h_0(m)+h_0(n)=h_1(u),
\]
where \(a,b\in C\) and \(m,n\in B\). But \(v<u\) and \(h_1\)
is nondecreasing, a contradiction. Thus at least one whole block
has no internal conflict and is independent.

If \(h_1\) is nonincreasing, instead use the first and last quarter
blocks
\[
A_0=[0,L/2-1],\qquad A_3=[3L/2,2L-1].
\]
For pairs in \(A_0\), there is no carry and targets have
\(u\in[0,L/2-1]\); for pairs in \(A_3\), there is one carry and
targets have \(v\in[L/2,L-1]\). A conflict in each block would force
\[
h_1(v)=h_0(a)+h_0(b)+1
 \ge2h_0(3L/2)+1
 >2h_0(L/2-1)
 \ge h_0(m)+h_0(n)=h_1(u),
\]
contradicting \(v>u\) and nonincreasing \(h_1\). Again one full
block is independent. In both cases, odd \(p\) cannot create an
exceptional edge, and the uniqueness of the representative at each
target residue makes (1) exhaustive.

This verifies the quarter-block mechanism when the source-layer
height sequence is nondecreasing: agreeing directions use middle
quarters around the wrap; opposing directions use first/last quarters.
It yields an exponential-in-\(d\) lower bound, stronger than the
requested \(\exp(c\sqrt d)\), for this one-piece subcase.

## Why a direct monotone-subsequence extraction does not extend it

For arbitrary \(h_0,h_1\), extracting separate long monotone
subsequences does not preserve the closure used above. The proof needs
contiguous source blocks whose pair sums cover a full target-index
interval on each side of the wrap, with the target height monotone on
those entire intervals. A monotone subsequence of source indices need
not have this interval-sum property, and a separately extracted target
subsequence need not contain the resulting targets.

For instance, if retained source indices are multiples of \(4\), every
even-sum target index \(u=(m+n-2L\varepsilon)/2\) is even. A retained
target subsequence consisting of odd indices receives none of these
pair sums. In the original lift the omitted target residues still
exist and may witness conflicts, so independence cannot be inferred
by analyzing only the two extracted subsequences. Thus
Erdős–Szekeres extraction by itself supplies no extension of (2);
one would need a simultaneous sum-closed monotone selection or a
separate bound for the omitted target heights.

The argument does not cover a source sequence \(h_0\) that is
nonincreasing, nor arbitrary-order heights. No unrestricted
\(\exp(c\sqrt d)\) lower bound is claimed.