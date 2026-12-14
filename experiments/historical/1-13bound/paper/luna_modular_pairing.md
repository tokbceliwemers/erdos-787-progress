# Pairing Tao–Vu residues: actual order, Ramsey bound, and height palette

Let \(N=2^d\), \(d\ge5\), and
\[
Q_j=\{2^j(4m+1):0\le m<2^{d-j-2}\},\qquad
Q=\bigcup_{j=0}^{d-2}Q_j.
\]
A one-representative positive-integer lift has the form
\[
A=\{x(r)=r+Nh(r):r\in Q\},
\]
with arbitrary integer heights for which all \(x(r)>0\).

## Actual numerical ordering gives edge-disjoint pair-index graphs

Pair the \(Q_0\) residues as
\[
r_i=4i+1,\qquad r_i^+=r_i+N/2,\qquad
0\le i<n,\quad n=N/8.
\]
For each index \(i\), sort the two *actual integers* \(x(r_i)\) and
\(x(r_i^+)\), writing them as \(\ell_i<u_i\). This is not
necessarily the same as sorting the canonical residues. Their
difference satisfies
\[
D_i:=u_i-\ell_i>0,\qquad D_i\equiv N/2\pmod N.
\]
Thus for \(i\ne j\),
\[
(u_i+u_j)-(\ell_i+\ell_j)=D_i+D_j>0,\qquad
D_i+D_j\equiv0\pmod N.
\tag{1}
\]
The low-low and high-high sums have the same residue modulo \(N\),
but they are distinct actual integers. Since \(A\) has only one
representative of each residue in \(Q\), at most one of these two
sums belongs to \(A\). Consequently, on the common pair-index set
\(\{0,\ldots,n-1\}\), the graph of low-low conflicts and the graph
of high-high conflicts are edge-disjoint for **every** height
function \(h\).

Color each pair-index edge with one of three colors: low-low is a
conflict, high-high is a conflict, or neither is a conflict. The first
two colors cannot coincide by (1). The multicolor Ramsey theorem gives
a monochromatic set of indices of size \(\gg\log n=\Omega(d)\).
If its color is low-low, choose the corresponding high representatives;
if its color is high-high, choose the low representatives; if its
color is neither, choose either side. Each choice is an independent
subset of \(A\). Hence every one-representative lift satisfies
\[
M(A)\ge c d
\tag{2}
\]
for an absolute \(c>0\). This is only the ordinary logarithmic-scale
Ramsey consequence, not an \(\exp(c\sqrt d)\) bound.

## Why canonical-residue ordering was a false obstruction

The previous two-height example used “low/high” to mean the smaller
or larger *canonical residue*. That is not the pairing above. For
example, assigning heights \((h(r_i),h(r_i^+))=(1,0)\) swaps their
actual numerical order. Canonical low-low and high-high sums can
then coincide with the actual low-high and high-low sums. Such
overlap does not contradict (1), and it does not invalidate
edge-disjointness for the actual-order low-low/high-high graphs.
Thus the earlier canonical-order example is not an obstruction to
the paired-graph Ramsey argument.

## Bounded height-palette strengthening

Suppose \(h\) takes only \(q\) distinct values on \(Q\), and let
\(n_A=|A|=|Q|=2^{d-1}-1\) and \(k=\max(2,M(A))\). Then
\[
\log n_A\le C q\log(2k)
\tag{3}
\]
for an absolute \(C\), independent of the magnitudes of the heights.

Indeed, a height value \(H\) places its elements in the integer
interval \([NH,N(H+1))\). Positivity and \(0<r<N\) force \(H\ge0\).
Let \(R=\lfloor n_A/4\rfloor\) and use dyadic annuli
\[
D_j=(2^jR,2^{j+1}R],\qquad j\ge0.
\]
At most \(R\) positive integers are \(\le R\), so at least
\(3n_A/4\) elements of \(A\) lie in these annuli. Each height
interval meets only \(O(1)\) annuli: for \(H\ge1\), its endpoint
ratio is less than \((H+1)/H\le2\); for \(H=0\), its upper endpoint
is \(N\le16R\) for \(d\ge5\). Thus the number \(t\) of occupied
annuli is \(O(q)\).

Write \(m_j=|A\cap D_j|\). If \(x,y\in D_j\), then
\(x+y\in D_{j+1}\). For a fixed \(x\), each witness \(z=x+y\)
determines at most one neighbor \(y\), so the conflict graph on
\(A\cap D_j\) has maximum degree at most \(m_{j+1}\). Greedy
independence and \(M(A)\le k\) imply
\[
m_j\le k(m_{j+1}+1).
\]
Split the occupied annuli into consecutive runs. A run of length
\(\ell\), counted downward from its top where the next annulus is
empty, contains at most \(2\ell k^\ell\) vertices by iterating this
inequality. Summing over runs gives
\[
3n_A/4\le \sum_{j\ge0}m_j\le 2t k^t,
\]
which proves (3).

In particular \(\log(2k)\ge c d/q\). If \(q=o(\sqrt d)\), then
\(\log(2M(A))=\omega(\sqrt d)\); such a bounded-height-palette lift
cannot improve the square-root exponential scale. This uses no
bounded-height assumption: the \(q\) height values themselves may
be arbitrarily large.

The argument covers one representative per Tao–Vu residue and a
palette of \(q\) heights. It does not handle an unbounded number of
heights or multiple representatives per residue.