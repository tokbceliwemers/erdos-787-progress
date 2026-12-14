# Additive erosion from underfilled midpoint cells

**Date:** 2026-12-06. This note proves an additive, rather than multiplicative,
erosion bound for exact guarded midpoint chains when underfilled mesh cells
are counted. It also records the exact local reachability inequality and a
dilated-chain obstruction to bounding the defect count from low
independence/small doubling alone.

## Setup and defect count

Let \(F_{i+1}\subseteq\operatorname{Mid}(F_i)\subseteq\mathbb Z^r\), with
distinct-endpoint integral midpoints, and let \(\alpha_i\) be the
independence number of the actual conflict graph on \(F_i\). Assume a finite
terminal chain
\[
F_0,\ldots,F_T\ne\varnothing,\qquad F_{T+1}=\varnothing,
\qquad K=\sum_{i=0}^T\alpha_i.
\]
Then \(T+1\le K\). Fix a grid mesh \(b\in\mathbb N\) and a threshold
\(0<\delta\le1\). A grid block is \(v+[0,b)^r\), \(v\in b\mathbb Z^r\),
with its \(b^r\) lattice sites. Let \(J_i\) be the number of blocks whose
closure lies in \(\operatorname{conv}(F_i)\) but that contain fewer than
\(\delta b^r\) points of \(F_i\). These numbers are finite.

## Additive corner-erosion theorem

Suppose \(B_0=c+[-R_0,R_0]^r\subseteq\operatorname{conv}(F_0)\). Set
\[
d_i=16b\left(1+J_i+\frac{\alpha_i}{\delta b^r}\right)^{1/r}.
\tag{1}
\]
If
\[
\sum_{i=0}^T d_i<R_0, \tag{2}
\]
then the chain cannot terminate at \(F_{T+1}=\varnothing\).

More precisely, at every nonterminal transition one can retain a nested
box \(B_i=c+[-R_i,R_i]^r\subseteq\operatorname{conv}(F_i)\) with
\(R_i=R_0-\sum_{j<i}d_j\), and the terminal source layer still has
\(R_T>d_T\).

### Proof

Fix a transition \(i\), assuming \(B_i\subseteq\operatorname{conv}(F_i)\)
and \(R_i>d_i\). Put \(a_i=d_i/2\), so \(a_i\ge4b\). For a nonzero support
direction \(u\), choose its signed maximizing corner \(v_i\) in \(B_i\);
the inward corner cube \(C_{i,u}=v_i-\operatorname{sgn}(u)[0,a_i]^r\)
lies in \(B_i\). Define the next concentric box with radius
\(R_{i+1}=R_i-d_i\). The support gap between these boxes is
\(d_i\|u\|_1\), while every point of \(C_{i,u}\) is at support distance at
most \(a_i\|u\|_1=d_i\|u\|_1/2\) from the old box's maximizing corner.
Thus \(C_{i,u}\) lies strictly beyond \(h_{B_{i+1}}(u)\).

At least \((a_i/(4b))^r\) aligned full blocks fit inside \(C_{i,u}\).
At most \(J_i\) are underfilled, since every such block lies in
\(\operatorname{conv}(F_i)\). The remaining blocks contribute at least
\[
\delta b^r\left(\left(\frac{a_i}{4b}\right)^r-J_i\right)
\ge \delta b^r\left(2^r\left(1+J_i+
  \frac{\alpha_i}{\delta b^r}\right)-J_i\right)>\alpha_i
\tag{3}
\]
source points beyond \(h_{B_{i+1}}(u)\). Here (1) gives
\(a_i/(4b)=2(1+J_i+\alpha_i/(\delta b^r))^{1/r}\).

If \(i<T\) and \(h_{F_{i+1}}(u)<h_{B_{i+1}}(u)\), the points in (3) are
independent: the midpoint of any two remains beyond the support of
\(F_{i+1}\). This contradicts their number exceeding \(\alpha_i\).
Therefore \(h_{F_{i+1}}(u)\ge h_{B_{i+1}}(u)\) for every \(u\), and
\(B_{i+1}\subseteq\operatorname{conv}(F_{i+1})\). Condition (2) ensures
\(R_i>d_i\) at every step, including \(i=T\). At the terminal source
layer, (3) is an independent set larger than \(\alpha_T\), because the
successor is empty. Contradiction.

The one-step loss has the advertised additive form:
\[
d_i\le16\left(b+bJ_i^{1/r}
                  +(\alpha_i/\delta)^{1/r}\right),
\tag{4}
\]
using subadditivity of \(x\mapsto x^{1/r}\). This replaces multiplying
successive radius ratios by summing actual erosions.

## Time-aggregated defect budget

Let \(J=\sum_{i=0}^T J_i\). Hölder and \(T+1\le K\) give
\[
\sum_i d_i
\le16\left(bK+bK^{1-1/r}J^{1/r}+\delta^{-1/r}K\right).
\tag{5}
\]
Thus a sufficient aggregate budget for retaining at least half the initial
radius is
\[
R_0\ge64K(b+\delta^{-1/r}),\qquad
J\le\left(\frac{R_0}{64bK^{1-1/r}}\right)^r.
\tag{6}
\]
More generally, replacing \(R_0/2\) by any positive residual radius in
(5) gives the exact threshold. If \(r=O(\log(2K))\) and
\(R_0/b=K^{O(1)}\), the allowable \(J\) in (6), when its base exceeds
one, is \(K^{O(r)}=\exp(O(\log^2(2K)))\). This is the direct
time-aggregated defect scale furnished by the erosion argument.

Inverting (5), every terminating chain satisfies
\[
R_0\le16\left(bK+bK^{1-1/r}J^{1/r}+\delta^{-1/r}K\right).
\tag{9}
\]
Consequently, if \(J\le K^{C_1r}\), \(b,\delta^{-1}\le K^{C_2}\), and
\(r=O(\log(2K))\), then (9) forces \(R_0\le K^{O(1)}\). If also
\(F_0\subseteq c+[-AR_0,AR_0]^r\) with \(A\le K^{O(1)}\), then
\[
|F_0|\le(2AR_0+1)^r=\exp(O(\log^2(2K))).
\tag{10}
\]
Thus a \(K^{O(r)}\) aggregate defect budget suffices for the
log-squared size scale at logarithmic rank.

## What exact reachability charges

For any convex cell \(C\), put \(m=|F_i\cap C|\) and
\(n=|F_{i+1}\cap C|\). The induced conflict graph on \(F_i\cap C\) has
independence at most \(\alpha_i\). If \(e\) is its edge count, Turán gives
\(e\ge m(m-\alpha_i)/(2\alpha_i)\). Every target midpoint in \(C\)
accounts for at most \(m/2\) distinct unordered source pairs, so
\(e\le nm/2\). Therefore
\[
|F_i\cap C|\le\alpha_i(1+|F_{i+1}\cap C|). \tag{7}
\]
In particular, for a stable family of mesh cells lying in both hulls, every
target cell with fewer than \(q\) vertices must have had fewer than
\(\alpha_i(q+1)\) source vertices. Equivalently,
\[
J_{i+1}(q)\le
\#\{C:\ |F_i\cap C|<\alpha_i(q+1)\}. \tag{8}
\]
This is an exact propagation statement, but it gives no bound on the
right-hand low-occupancy tail. Reachability alone does not say that a cell
inside a convex hull contains any source points.

## Limit of a low-\(\alpha\) defect budget

For integers \(m\ge2\) and \(s\ge1\), take
\[
F_0=2^s\{0,1,\ldots,m\},\qquad
F_1=\operatorname{Mid}(F_0)
   =2^{s-1}\{1,2,\ldots,2m-1\},\qquad F_2=\varnothing.
\]
This is an exact chain. The first conflict graph is complete, so
\(\alpha_0=1\); the last graph is edgeless, so
\(\alpha_1=2m-1\) and \(K=2m\). Yet \(F_0\) has doubling ratio
\(|F_0+F_0|/|F_0|=(2m+1)/(m+1)<2\). For unit blocks and threshold
\(\delta=1\), its hull \([0,2^sm]\) contains \(2^sm\) full blocks, only
\(m\) of which contain a point of \(F_0\). Hence
\[
J_0=m(2^s-1),
\]
unbounded relative to \(K\) as \(s\to\infty\), despite exact reachability
and \(\alpha_0=1\). If \(s=O(\log K)\), the ambient density is still
inverse-polynomial and \(J_0\) can exceed \(K\) by an arbitrary fixed
polynomial factor. The example has only \(m+1=O(K)\) vertices: it shows
that fixed-hull defect control cannot be inferred from these hypotheses
alone, not that a large-cardinality counterexample exists. Rescaling the
lattice separately by layer can hide these holes; the theorem and example
both use one fixed ambient mesh.

Thus (7) charges a low-occupancy successor cell only by an upper bound on
its predecessor occupancy, not by a positive mass cost. A universal
aggregate bound on \(J\) needs an additional mass-distribution input, or a
chart/lattice mechanism that normalizes persistent sparse spacing.

## A Ruzsa-scale total-defect barrier

The reachable sparse scalar-rank-one chain in
paper/luna_sparse_affine_rigidity_2026-12-06.md supplies a stronger test
than the dilated progression above. On the high-probability event proved
there, together with Chernoff concentration for its initial Bernoulli
fibre,
\[
m_0=|Y_0|=|X_0|=\Theta(pH)=\exp(\Theta(d^2)),\qquad
K=K_Y=\exp(\Theta(d)).
\]
The initial interval hull has width at least \(m_0-1\), because it contains
\(m_0\) distinct integers. Take \(B_0\) to be that interval, so
\(R_0\ge(m_0-1)/2\). The initial average density in the ambient interval
of width \(2H\) is \(\Theta(p)=K^{-O(1)}\), and
\[
\frac{|Y_0+Y_0|}{|Y_0|}
\le\frac{4H+1}{m_0}=O(1/p)=K^{O(1)}.
\]

Apply (9) in rank one to this exact reachable chain. For every mesh
\(b\) and threshold \(\delta\) with \(b,\delta^{-1}\le K^{O(1)}\), the
terms \(bK\) and \(\delta^{-1}K/b\) are polynomial in \(K\), while
\(R_0/b=\exp(\Theta(d^2))\). Hence the total number
\(J=\sum_iJ_i\) of underfilled blocks necessarily satisfies
\[
J\ge\frac{R_0}{16b}-K-\frac{\delta^{-1}K}{b}
\ge\frac{m_0-1}{32b}-K-\frac{\delta^{-1}K}{b}
=\exp(\Theta(d^2)).
\tag{11}
\]
This is a bound on the sum over all layers; it remains true even if the
initial layer has few underfilled cells for a low threshold. The same span
argument applies to any rank-one exact midpoint chain with initial
cardinality comparable to \(m_0\) and total budget polynomial in the old
\(K=\exp(O(d))\).

Thus inverse-polynomial initial density, polynomial doubling, and a
verified post-reachability budget \(K=\exp(\Theta(d))\) do not imply a
polynomial-in-\(K\) total defect budget on a fixed original-coordinate
mesh. This is a Ruzsa-scale barrier to the additive-erosion route, not an
endpoint refutation of the target order. It relies on the actual reachable
chain with controlled post-deletion budget, not on arbitrary thinning
that might inflate that budget.
