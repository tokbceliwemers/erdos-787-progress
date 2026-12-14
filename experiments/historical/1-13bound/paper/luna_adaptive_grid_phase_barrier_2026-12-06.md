# Adaptive-grid phase concentration and a sparse-tower barrier

**Date:** 2026-12-06. Exact midpoint equations impose a sharp phase
restriction when the successor chart keeps only a few translates of a
coarser lattice. In rank one, the reachable sparse Ruzsa tower has
\(\exp(\Theta(d^2))\) occupied fine cells but budget
\(\exp(\Theta(d))\). Coarsening its full fine population by \(b\mapsto qb\)
to a single translated phase forces the anchor independence number to be
\(\exp(\Theta(d^2))\), even after deleting polynomially many anchors.
Keeping all residue tags is an exact repair with polynomial *aggregate*
chart budget in this rank-one example; it does not by itself prove a size
bound.

## Phase concentration lemma

Let \(S\subset\mathbb Z^r\) be a finite source-anchor set and let
\(T\subseteq\bigcup_{a\in A}(a+b'\mathbb Z^r)\), where \(b'\ge1\) is an
integer and \(A\subset\mathbb Z^r/b'\mathbb Z^r\) consists of \(s\)
distinct phases. Form the exact witness graph \(G\) on \(S\): distinct
\(x,y\) are adjacent when \((x+y)/2\in T\). Only integral midpoints can
belong to \(T\). Write \(\alpha=\alpha(G)\).

Reduce source anchors modulo \(2b'\mathbb Z^r\). For two realized residue
classes \(c,d\), place a quotient edge if some witnessed pair has these
classes. If a target belongs to phase \(a\), then
\[
 c+d\equiv 2a\pmod{2b'\mathbb Z^r},
 \qquad\text{so}\qquad d\equiv2a-c\pmod{2b'\mathbb Z^r}.
 \tag{1}
\]
Thus each quotient class has at most one neighbor class per target phase,
and degree at most \(s\). A loop at \(c\) would require
\(2c\equiv2a\pmod{2b'\mathbb Z^r}\), hence \(c\equiv a\pmod{b'\mathbb Z^r}\).
There are no loops on source classes outside the represented phases
\(A\bmod b'\).

The quotient graph restricted to those outside classes is loopless and has
maximum degree at most \(s\), so it is \((s+1)\)-colorable. The union of
source anchors in any one color is independent in \(G\): a same-class edge
would be a loop, while an edge between two classes of one color would
contradict proper coloring. Consequently
\[
 \boxed{\ |S\setminus\{x:x\bmod b'\in A\}|\le(s+1)\alpha.\ }
 \tag{2}
\]
More generally, for nonnegative vertex weights \(\omega_x\), the same
coloring gives
\[
 \sum_{\substack{x\in S\\x\bmod b'\notin A}}\omega_x
 \le (s+1)\alpha_\omega(G),
 \tag{3}
\]
where \(\alpha_\omega\) is maximum total weight of an independent set.
Residue-sensitive refinement: if a set \(C\) of outside quotient classes
has maximum degree \(\Delta_C\) in its induced quotient graph, then its
total vertex weight is at most
\((\Delta_C+1)\alpha_\omega(G)\); equation (1) bounds each class degree by
the number of phases \(a\in A\) whose complement \(2a-c\) is realized.

This is a statement about the *actual* witness graph. If an anchor graph
is only a subgraph of the actual source conflict graph, (2) still applies
using its own independence number; if its edges include non-midpoint
conflicts, the residue argument need not apply.

## Application to the reachable sparse scalar tower

Use the rank-one reachable chain \(Y_i\) and its budget
\(K_Y=\sum_i\alpha_i=\exp(\Theta(d))\) from
[the sparse affine-rigidity note](luna_sparse_affine_rigidity_2026-12-06.md).
The full-prefix argument in
[the block-rounding note](luna_block_rounding_transfer_2026-12-06.md)
shows that, with probability \(1-o(1)\), every whole fine block of side
\[
 b=\lceil C p^{-3}\log(HR)\rceil=K_Y^{O(1)}
\]
inside \([-H,H]\) contains a point of \(Y_0=X_0\). Take one such actual
point \(x_j\) from each of \(N=\Theta(H/b)=\exp(\Theta(d^2))\)
consecutive fine blocks \(Q_j=c+bj+[0,b)\). This uses only the initial
grade. A graph that keeps only a phase-restricted subset of the
\(Y_0\)-to-\(Y_1\) witnesses need not have independence number at most
\(K_Y\): deleting witness edges can increase independence. The conclusion
below is a lower bound on that restricted graph.

Switch to mesh \(b'=qb\), with arbitrary translated target phases
\(A\subset\mathbb Z/b'\mathbb Z\), \(|A|=s\), and target labels
\(T\subseteq Y_1\cap\bigcup_{a\in A}(a+b'\mathbb Z)\). A phase progression
has spacing \(b'=qb\), so in an interval covered by \(N\) fine blocks it
hits at most \(N/q+O(1)\) distinct fine blocks. This is independent of
both grid translations. Hence at most \(sN/q+O(s)\) selected anchors can
lie in represented phases. After deleting at most \(L\) source anchors,
the exact witness graph \(G_T\) on the remaining anchors satisfies
\[
 \alpha(G_T)\ge
 \frac{N(1-s/q)-O(s)-L}{s+1},
 \tag{4}
\]
whenever the numerator is positive. Thus a proposed comparator whose source
independence budget is \(B\) and whose relevant edge graph is exactly this
phase-restricted graph must satisfy
\[
 \frac{s}{q}\ge
 1-\frac{L+O(s)+(s+1)B}{N}.
 \tag{5}
\]
For \(s\le q\), \(q\le K_Y^{O(1)}\), \(L\le K_Y^{O(1)}\), and a proposed
\(B\le K_Y^{O(1)}\), the error in (5) is \(o(1)\), because
\(N=\exp(\Theta(d^2))\) whereas \(q,K_Y,L,B\) are \(\exp(O(d))\).
Thus retaining all but polynomially many fine anchors with a polynomial
local budget requires \(s\ge(1-o(1))q\) represented phases. For a single
phase and \(L\le K_Y^{O(1)}\),
\[
 \alpha(G_T)\ge N/4-o(N)=\exp(\Theta(d^2)),
 \tag{6}
\]
so this exact phase-restricted comparator cannot have polynomial budget.
This rules out a single-phase \(b\to qb\) coarsening that keeps the full
robust fine population and uses only witnesses landing in that phase, even
with arbitrary translation and polynomially many source-anchor deletions.
A graph enlarged by other witness edges or non-midpoint edges is outside
this claim.

For a retained subset of \(m\ge\eta N\) anchors and a proposed local
budget \(B\), the same count only yields the necessary condition
\[
 s\ge\frac{\eta N-B}{N/q+O(1)+B},
 \tag{7}
\]
when the numerator is positive. For \(s=1\), phase counting gives
\(\alpha\ge(\eta-1/q-o(1))N/2\); if \(\eta\le1/q+o(1)\), it does not
rule out a low-budget subchart. One phase can contain \(N/q\) candidates,
but that does not guarantee their restricted witness graph has low
independence. Thus the verified result is the full-population barrier,
not a claim that every polynomial-fraction subchart works or fails.

## Shared-mesh filled-phase corollary

A useful positive variant is available when target phases are geometrically
filled. Suppose
\[
 T\subseteq\widetilde T
 :=\bigcup_{a\in A}\bigl((a+b'\mathbb Z^r)\cap P_a\bigr),
 \qquad |A|=s,
\]
where the phases are distinct and each \(P_a\) is a bounded convex polytope
described by at most \(h\) supporting halfspaces. Let
\(E=|\widetilde T\setminus T|\) be the total number of holes, and let \(G\)
be the exact source witness graph for \(T\), with independence number
\(\alpha\). Then
\[
 |S\setminus\widetilde T|\le h(s+1)\alpha,\qquad
 |S|\le |T|+E+h(s+1)\alpha.
 \tag{8}
\]
For axis-aligned boxes one can take \(h=2r\).

To prove it, form the quotient graph on *all* realized source classes
modulo \(2b'\mathbb Z^r\), putting edges only between distinct classes and
ignoring loops. Equation (1) bounds its degree by \(s\), so color it with
\(s+1\) colors. A class \(c\) whose phase \(c\bmod b'\) is not in \(A\)
has no loop, and all of its source anchors outside \(\widetilde T\) can be
kept. If \(c\bmod b'=a\in A\), every anchor of that class outside
\(\widetilde T\) is outside \(P_a\). The complement of \(P_a\) is covered
by at most \(h\) exterior halfspaces; one contains at least a \(1/h\)
fraction of these anchors. Two points in that same exterior halfspace
have midpoint outside \(P_a\). Their residues modulo \(2b'\) force that
midpoint into phase \(a\), so it is not in \(T\subseteq\widetilde T\).
Thus the selected tail is independent within class \(c\). In one quotient
color, choose this tail for each loop-bearing class and keep every
outside anchor in loopless classes. There are no edges between distinct
classes of one color, and the within-class choices have no edges; this
gives an independent set of size at least
\(|S\setminus\widetilde T|/[h(s+1)]\), proving (8).

For an exact chain \(F_0,\ldots,F_T\), if every nonterminal successor
\(F_{i+1}\) has such a representation with at most \(s_i\) phases,
at most \(h_i\) halfspaces per phase, and \(E_i\) holes, apply (8) at
each transition and use \(|F_T|=\alpha_T\). If \(h_i\le h\) and
\(s_i\le s\), then
\[
 |F_0|\le \sum_{i<T}E_i+h(s+1)K.
\]
This is linear in the number of represented phases, with no phase-count
product over time. It requires actual phase boxes with few holes; sparse
random target fibres need not satisfy that hypothesis.

## Phase-tagged repair without time compounding

Do not choose one successor phase. For an integer mesh \(b_i\) and
translation \(\tau_i\), tag each actual label \(x\in F_i\) by its exact
remainder
\[
 \rho_i(x)=(x-\tau_i)\bmod b_i\in[0,b_i)^r.
\]
There are at most \(S_i=b_i^r\) possible tags for integer \(x\), even when
\(\tau_i\) is an arbitrary real translation: the possible remainders form a
translate of the \(b_i^r\) integer residues. Store the remainder together
with the coarse cell. A target is
always assigned its own successor tag, and every equation is checked after
evaluation in the common physical coordinates. In particular, no midpoint
equation is inferred from rounded cell indices alone.

To keep *all* source-pair equations in a phase-chart bundle, for every
unordered pair of source tags \(\{\rho,\sigma\}\) form the chart on
\(F_i^\rho\cup F_i^\sigma\), where
\(F_i^\rho=\{x\in F_i:\rho_i(x)=\rho\}\). Put an edge exactly when the
actual midpoint lies in the full successor \(F_{i+1}\), whose target is
stored with its own tag. Each chart graph is induced from the original
conflict graph, so its independence number is at most \(\alpha_i\). Every
actual source pair appears in one such chart, including pairs from
different phases; no witness is lost. If \(S_i\) tags occur, this bundle
has per-layer cost at most
\[
 \binom{S_i+1}{2}\alpha_i,\qquad
 K_{\rm tag}:=\sum_i\sum_{\{\rho,\sigma\}}\alpha_{i,\rho,\sigma}
 \le \left(\max_i\binom{S_i+1}{2}\right)K.
 \tag{9}
\]
This is a layerwise sum, not a product of phase counts along a path.
For the scalar tower, \(S_i\le b_i\), so meshes polynomial in \(K_Y\)
give polynomial aggregate phase-chart budget. In rank \(r\), the direct
all-residue cover costs at most \(b_i^{2r}K\), polynomial only when that
phase count is polynomial. If chart vertices are tagged *cells* of side
\(b_i\), a full residue tag has at most one lattice point per such cell;
this repair therefore preserves the data exactly rather than giving a
genuine vertex-count compression.

This repair preserves every exact witness equation and a polynomial
aggregate budget in the rank-one scale, but keeps the fine phase
information rather than compressing it away. The bundle is not a single
untagged midpoint chain on coarse cell indices; any geometric argument
using it must carry the residue coordinate and handle cross-tag charts.
It is a budget-safe phase-complete alternative, not an endpoint bound.
