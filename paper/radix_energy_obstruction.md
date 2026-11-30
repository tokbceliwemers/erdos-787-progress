# Energy loss in radix models

Digitizing a long progression into short coordinates can destroy
additive energy even if the analysis does not discard any pairs.
This gives a limitation on applying the
[compact-core criterion](dyadic_localization_barrier.md#5-compact-cores-without-witness-closure)
to ordinary or mixed-radix models.

## Exact product calculation

Let \(P=\prod_{i=1}^d[0,B_i-1]\cap\mathbb Z^d\), with \(B_i\ge2\),
and put \(V=|P|=\prod_i B_i\). Write \(E(X)\) for the number of
ordered quadruples in \(X^4\) with equal pair sums, including
diagonals. For a one-dimensional interval of length \(B\), the
representation counts of its pair sums are
\(1,2,\ldots,B-1,B,B-1,\ldots,1\). Consequently
\[
 E(P)=\prod_i \frac{2B_i^3+B_i}{3}
     =V^3\prod_i\frac{2+B_i^{-2}}3
     \le (3/4)^d V^3.
 \tag{1}
\]
This is an upper bound for \(E(X)\) for every \(X\subseteq P\).
It also bounds the energy obtained by counting only a selected set
of pairs from \(X^2\) in each of its sum fibers, since the restricted
representation counts are pointwise at most the full counts.

## Actual conflicts still have many digit sums

Let \(A\) be a finite real host, \(n=|A|\), and \(k=\max(2,M(A))\).
Take any injective map \(\phi:S\to P\) for \(S\subseteq A\) of size
\(s\ge2k\). In particular, this includes digit encodings of the
indices of a progression core. Put
\[
 \mathcal Q=\{\phi(x)+\phi(y):x,y\in S,\ x\ne y,\ x+y\in A\},
 \qquad \delta=s/V .
\]
By Turán there are at least \(s^2/(2k)\) ordered conflict pairs
in \(S\). If \(r(q)\) counts such pairs with image sum \(q\),
Cauchy–Schwarz and (1) give
\[
 |\mathcal Q|
 \ge \frac{(\sum_q r(q))^2}{\sum_q r(q)^2}
 \ge \frac{s\,\delta^3}{4k^2}(4/3)^d .
 \tag{2}
\]
In particular, when \(s\ge n/k^C\), \(\delta\ge k^{-C}\), and
\(|\mathcal Q|\le nk^C\), necessarily \(d=O_C(\log(2k))\).
Even the full energy cannot reach \(E(\phi(S))\ge s^3/k^C\)
unless \(d=O_C(\log(2k))\), under the same density assumption.
No hypothesis on which elements of \(A\) are witnesses is
needed for either obstruction.

An ordinary base-\(B\) model of an \(N\)-term progression has
\(d=\lceil\log_B N\rceil\) and \(V<BN\) for \(N>1\).
Thus keeping \(s\ge N/k^C\) vertices and requiring
\(B\le k^C\) ensures \(\delta\ge k^{-2C}\). The same holds for a
mixed-radix representation stopped at its first sufficient
digit, with all radices at most \(k^C\).
If \(N\ge n/k^C\), bounding the number of active digit sums or
using their full additive energy cannot bypass the need to
control the digit dimension: the required energy or label
bound already implies \(d=O_C(\log(2k))\), hence
\(\log n=O_C((\log(2k))^2)\).

This does not rule out using the carries as algebraic data,
arguing across overlapping models rather than one box, or
using short-coordinate models that are not dense in a digit
box. Nor does it assert the existence of a small-\(k\) host
with \(\log n\gg(\log k)^2\).
