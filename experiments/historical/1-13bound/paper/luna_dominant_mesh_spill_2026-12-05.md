# Spill-aware coloring on a dominant top-band mesh

This note tests whether the exact residue split from
[luna_top_band_midpoint_runs_2026-12-04.md](luna_top_band_midpoint_runs_2026-12-04.md)
can be iterated with all cross-child witnesses retained. It proves an
actual-witness spill inequality and gives a top-band example saturating the
cross-edge count used in it. The inequality controls highly unbalanced
target lifts, but the available estimates still permit a long \(3:1\) run.
No top-band profile is claimed to be realized with bounded \(M(A)\).

## The actual two-child graph

Let \(X\) be one odd mod-\(4\) phase in a top-band valuation, and let \(T\)
be its true next-layer midpoint set, with \(|T|\ge2\). Choose \(t_0\in T\)
and write
\[
 g=\gcd(T-T),\qquad
 T_j=T\cap(t_0+jg+2g\mathbb Z),\qquad n_j=|T_j|,
 \quad n=n_0+n_1.
\]
For the two fixed source residues modulo \(2g\), let \(X_j\) be the part in
\(t_0+jg\pmod{2g}\). Split each \(X_j\) into its two children
\[
 C_{j,\ell}=X_j\cap
 (t_0+jg+2\ell g+4g\mathbb Z),\qquad
 m_{j,\ell}=|C_{j,\ell}|.
\]
Put \(\kappa_j=\alpha(G[X_j])\), \(c_j=\rho(n_j)\), and let \(E_j\)
be the actual number of conflict edges between \(C_{j,0}\) and \(C_{j,1}\).

If both endpoints lie in one child, their midpoint lies in \(T_j\).
If they lie in different children, their midpoint lies in \(T_{1-j}\).
Thus the internal graph of either child has at most \(n_j\) distinct edge
sums and is properly colorable with at most \(c_j\) colors. Every cross
edge is an actual ambient witness in the opposite target lift; no target
point is deleted or treated as absent.

## Spill-aware independent-set inequality

For any \(0\le\theta\le1\), independently in each child choose one of its
properly colored classes uniformly from a palette padded to \(c_j\) colors
with empty classes, with probability \(\theta\), and choose the empty set
otherwise. The expected number of retained vertices is
\[
 \frac{\theta(m_{j,0}+m_{j,1})}{c_j}.
\]
Each actual cross edge survives with probability \(\theta^2/c_j^2\).
Deleting one endpoint per surviving cross edge leaves an independent set
in the full induced graph on \(X_j\). Therefore
\[
 \kappa_j\ge
 \max_{0\le\theta\le1}
 \left\{
 \frac{\theta M_j}{c_j}
 -\frac{\theta^2 E_j}{c_j^2}
 \right\},
 \qquad M_j=m_{j,0}+m_{j,1}.                     \tag{S1}
\]
The maximum is nonnegative because \(\theta=0\) is allowed.

For each \(t\in T_{1-j}\), the equation \(x+y=2t\) is a reflection
matching between the two children. Hence
\[
 E_j\le n_{1-j}\min(m_{j,0},m_{j,1}).             \tag{S2}
\]
Substituting this upper bound for the subtracted term in (S1) gives
the count-only consequence
\[
 \kappa_j\ge
 \max_{0\le\theta\le1}
 \left\{
 \frac{\theta M_j}{c_j}
 -\frac{\theta^2 n_{1-j}\min(m_{j,0},m_{j,1})}{c_j^2}
 \right\}.                                             \tag{S3}
\]
In particular, taking \(\theta=1\),
\[
 \kappa_j\ge
 \frac{M_j}{c_j}
 -\frac{n_{1-j}\min(m_{j,0},m_{j,1})}{c_j^2}
 \ge \frac{M_j}{c_j}
 \left(1-\frac{n_{1-j}}{2c_j}\right).                  \tag{S4}
\]
When \(n_{1-j}\le2c_j\), the last expression is useful as written; if it
is negative, (S3) remains the valid statement. Since
\(c_j=\rho(n_j)=n_j/2+O(1)\), a small opposite lift
\(n_{1-j}=o(n_j)\) costs only an \(o(1)\) fraction of the independent-set
mass obtained by selecting color classes in both children.

Each parent class \(X_j\) is an actual subgraph, and the two fixed parent
classes have no cross-edges. Thus
\(\kappa_0+\kappa_1\le\alpha(G(X,T))\).
Applying (S1)--(S3) separately to the fixed parent classes on stages with
\(|B_{i+1}|\ge2\), and summing over one chosen phase in each valuation,
gives the cumulative necessary inequality
\[
 k\ge\sum_i\sum_{j=0}^1
 \max_{0\le\theta\le1}
 \left\{
 \frac{\theta M_{i,j}}{\rho(n_{i,j})}
 -\frac{\theta^2 E_{i,j}}{\rho(n_{i,j})^2}
 \right\}.                                             \tag{S5}
\]
Here \(E_{i,j}\) is the exact cross-child edge count for that layer and
phase, \(n_{i,j}\) is the size of the matching target lift, and
\(M_{i,j}\) is the total source mass in that fixed parent class. The
inequality is read only for the fixed residue mass; the orbit argument
from the Dec. 4 lemma leaves at most \(2\kappa_i\) source points outside
the two fixed classes. For a target occupying both mod-\(4\) phases, a
chosen source phase intersects only one fixed parent class. For a
one-phase target, both parent classes may occur. In either case,
\(\sum_i\kappa_i^{\varepsilon_i}\le k\) remains the ambient budget; phases
within a valuation are not added.
In particular, over the same stages,
\[
 \sum_j M_{i,j}\ge m_i-2\kappa_i^{\varepsilon_i},
 \qquad
 \sum_i\sum_j M_{i,j}\ge\sum_i m_i-2k.                 \tag{S5a}
\]
Thus (S5) charges essentially all source mass on a long run; the bounded
discarded orbit mass is explicitly paid for by the same ambient budget.

## What (S3) does on a moderate-drop run

Let \(m_i=|X_i^{\varepsilon_i}|\) and \(n_i=|B_{i+1}|\), with
\(m_i=(3+o(1))n_i\). The direct edge-sum coloring estimate still gives
\[
 \kappa_i^{\varepsilon_i}\ge
 \frac{m_i}{\rho(n_i)}=6-o(1).                         \tag{S6}
\]
If the two target lifts are balanced, (S3) need not improve the direct
palette bound. For example, with \(n_0=n_1=n/2\), equal child sizes in one
parent \(M_j\), and \(c_j\sim n/4\), the cap in (S2) gives
\[
 \max_{0\le\theta\le1}
 \left\{\frac{4\theta M_j}{n}
       -\frac{4\theta^2 M_j}{n}\right\}
 =\frac{M_j}{n},
\]
whereas the direct palette bound on a \(3n\)-point source is
\(6-o(1)\). Summing the spill estimate over parents gives at most the
same \(3-o(1)\) scale in this balanced worst case. If one target lift is
\(o(n_i)\), (S4)
shows that cross-edge deletion loses only \(o(1)\) of the color-class
selection yield, but that yield is again only \(6-o(1)\) for a \(3:1\)
contraction. Consequently the total budget proves at most
\(6t-o(t)\le k\) for a run of \(t\) such stages. It allows
\(t\asymp k\), so it does not rule out the exponential count profile.

The exact \(E_{i,j}\) in (S5), unlike the cardinality surrogate (S2),
could support further structure if its repeated values are tied to the
next valuation's witness maps. No such cross-stage estimate is proved
here. The residue refinement alone only forces a nested mesh along a
dominant lift; the modulus can increase while the primitive interval
scale \(U\) also increases, so a short-depth conclusion does not follow.

## A realized sharpness test for the cross-edge cap

The bound (S2) cannot be improved to
\(o(n_{1-j}\min(m_{j,0},m_{j,1}))\) merely because the opposite lift is
small. Let \(p,r\ge2\), choose \(t_0\equiv1\pmod8\) with
\(t_0=64(p+r)+1\), and set
\[
 \begin{aligned}
 T_0&=\{t_0+4b:0\le b<r\},&
 T_1&=\{t_0+2\},\\
 C_{0,0}&=\{t_0+8a:0\le a<p\},&
 C_{0,1}&=\{t_0+4-8a:0\le a<p\}.
 \end{aligned}
\]
The targets are odd and
\(\gcd((T_0\cup T_1)-(T_0\cup T_1))=2\), so \(g=2\), \(n_0=r\), and
\(n_1=1\). The two children have the required residues modulo \(8\), and
for every \(a\)
\[
 (t_0+8a)+(t_0+4-8a)=2(t_0+2).
\]
Thus the single opposite-lift witness \(t_0+2\) supports a matching of
size \(p\): \(E_0=p=n_1\min(p,p)\), exactly saturating (S2). The minimum
of the displayed sets is \(t_0+12-8p\), while their maximum \(U\) is at
most \(t_0+8p+4r\). Since \(t_0=64(p+r)+1\),
\[
 2(t_0+12-8p)>t_0+8p+4r.
\]
Thus, taking \(U\) to be the largest of these odd numbers, all of
\(T_0\cup T_1\cup C_{0,0}\cup C_{0,1}\) lie in
\((U/2,U]\cap(2\mathbb Z+1)\). The children are one mod-\(4\) phase.
They can be embedded as true consecutive valuation layers of the positive
host
\[
 A=\{2^i x:x\in C_{0,0}\cup C_{0,1}\}
   \cup\{2^{i+1}t:t\in T_0\cup T_1\}.
\]
The cross edges are then exactly ambient midpoint witnesses.

This is only a local sharpness example for the spill count, not a host
realizing the proposed bounded-\(k_i\) profile; the within-child graphs
and all other ambient conflicts still determine the actual \(M(A)\).
It shows why a proof must retain the explicit factor
\(n_{1-j}\min(m_{j,0},m_{j,1})\), rather than asserting that a small
target lift creates no cross-child conflicts.

## Calibration and surviving route

The calculation puts no cap on the number of nested meshes. That is
necessary: Ruzsa hosts have long realized doubling chains, so mesh depth
alone is not a usable loss parameter. This is not a claim that those
hosts realize this top-band setup. A possible next step would need to
relate the exact cross-edge counts \(E_{i,j}\) across several consecutive
valuations through common witness translations, while charging the
discarded target points as ambient witnesses. The present inequalities
make no quasipolynomial bound for general top bands or unrestricted hosts.
