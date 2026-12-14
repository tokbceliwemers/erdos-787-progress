# Independent sets from a sparse arithmetic-progression witness cover

Let \(S=[s]=\{1,\ldots,s\}\), and let
\[
W_1=(S\mathbin{\hat+}S)\cap A\subseteq[2,2s].
\]
Suppose
\[
W_1\subseteq P_1\cup\cdots\cup P_r\cup E,
\tag{1}
\]
where \(E\subseteq[2,2s]\) is a residual set and each \(P_j\) is a
finite ordinary arithmetic progression of \(\ell_j\ge1\) terms in
\([2,2s]\). Write \(T=\sum_j\ell_j\), counting overlaps if any.

There are absolute constants \(K,c>0\) such that, if \(r\ge1\),
\(s\ge8r\), and
\[
T\le \frac{s}{Kr},
\tag{2}
\]
then
\[
M(A)\ge
\frac{c\,s}{2^{r+1}(r+1)(|E|+1)}.
\tag{3}
\]
In particular, after enlarging an absolute constant \(C\), this
implies the proposed weaker scale
\[
M(A)\gg
\frac{s}{(Cr)^{r+1}(2|E|+1)}.
\tag{4}
\]
For \(s<8r\), the weaker bound (4) is trivial after choosing \(C\)
sufficiently large, since its right-hand side is \(<1\) and
\(M(A)\ge1\) for nonempty \(A\).
The proof keeps every possible ambient conflict: for \(x,y\in S\),
any conflict target \(x+y\in A\) lies in \(W_1\), hence in the union
(1).

## Avoiding the progression targets

Fix absolute constants \(B=64\) and \(K=1024\). Split the progressions
into low-step ones, with step \(d_j\le Br\), and high-step ones, with
\(d_j>Br\). A singleton progression is treated as low-step, with its
real span a point.

For a low-step progression \(P_j\) with extreme terms \(a_j\le b_j\),
remove the real interval
\[
F_j=[a_j/2,b_j/2]\subseteq[1,s].
\]
If two selected integers lie in one connected component of
\([1,s]\setminus\bigcup_{\text{low }j}F_j\), their sum is either
strictly below \(a_j\) or strictly above \(b_j\), for every low-step
\(P_j\). Thus no such sum belongs to a low-step progression. The
total length of the removed intervals is at most
\[
\frac12\sum_{\text{low }j}(\ell_j-1)d_j
\le \frac{Br}{2}T
\le \frac{B}{2K}s.
\tag{5}
\]
The number of integer points removed is at most this length plus \(r\).
The intervals cut \([1,s]\) into at most \(r+1\) components.

For each high-step \(P_j\), whose first term is \(a_j\) and step is
\(d_j\), discard the integers in
\[
R_j=\{x\in[1,s]:2x\equiv a_j\pmod {d_j}\}.
\]
There are at most two solution classes modulo \(d_j\), so
\[
|R_j|\le2(s/d_j+1)\le\frac{2s}{Br}+2.
\]
Over all high-step progressions this discards at most
\(2s/B+2r\) points.

Combining these deletions, (2) leaves at least
\[
s\left(1-\frac{B}{2K}-\frac2B\right)-3r\ge s/2
\]
good integers when \(s\ge8r\). They lie in at most \(r+1\) components
of the low-step complement, so one component \(J\) contains at least
\(s/(2(r+1))\) good integers.

Now process each high-step progression separately. On the phase circle
\(\mathbb R/\mathbb Z\), let \(\beta_j=a_j/d_j\bmod1\). The equation
\(2\theta=\beta_j\pmod1\) has two roots and divides the circle into
two open semicircles. The discarded set \(R_j\) removes all candidate
points at these roots. Retain the more populated semicircle of phases
\(x/d_j\bmod1\); this loses at most a factor of two. If \(x,y\) lie
in the same semicircle, then their phase midpoint lies in that
semicircle, so their sum cannot have phase \(\beta_j\). Hence
\[
x+y\not\equiv a_j\pmod {d_j},
\]
which avoids every term of \(P_j\). Repeating for at most \(r\)
progressions leaves a set \(X\subseteq S\), of size
\[
|X|\ge \frac{s}{2^{r+1}(r+1)},
\tag{6}
\]
whose distinct pair sums avoid all \(P_j\).

Finally, for each \(e\in E\), the pairs \(x\ne y\) with \(x+y=e\)
form a matching. Thus the graph on \(X\) of conflicts with target in
\(E\) has maximum degree at most \(|E|\), and a greedy independent
set has size at least \(|X|/(|E|+1)\). By (1), there are no other
conflicts within \(S\). This proves (3).

## Relation to the small-\(W_2\) Fourier branch

If the cover (1) is independently obtained, (3) gives an actual
independent subset of the original interval; it is not merely an
endpoint count. To force \(k=M(A)\) above a target, the useful
parameter condition is
\[
2^{r+1}(r+1)(|E|+1)\ll s/k.
\]
The dichotomy in
luna_fourier_two_step.md says that a small \(W_2\) forces a large
Fourier coefficient of \(1_{W_1}-p1_I\), unless \(W_2\) already has
size \(\gg s/k\). That coefficient alone does not furnish the cover
(1), nor control \(|E|\) or \(r\). A single Fourier coefficient is
only one phase-weighted discrepancy; it does not imply that the
support of \(W_1\) is a union of a few ordinary progressions plus a
small residual. Thus the cover lemma is a valid conditional bridge,
but a separate inverse-structure lemma is still needed to use the
small-\(W_2\) hypothesis. No BSG-to-small-\(r\) implication is claimed.
