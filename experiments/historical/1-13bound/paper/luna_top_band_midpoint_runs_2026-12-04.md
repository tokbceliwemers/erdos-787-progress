# Phase-resolved mesh stability in a top primitive band

**Result.** In a true top odd-primitive band, the midpoint graph in one
valuation and one mod-\(4\) phase has an exact residue-orbit decomposition
controlled by the gcd mesh of its actual next-layer witnesses. Small local
independence forces all but \(2\kappa\) source points into at most two
specific residue classes, and the two residue branches have additive
independence budgets. This is stronger than the count-only flow inequality.
The ordinary edge-sum palette bound already forces the local independence
number in a one-phase \(3:1\) profile to be at least \(6-o(1)\), rather than
the count-only greedy charge \(3\). The residue refinement records which
target lift supports each source branch, but does **not** raise the balanced
case to \(12\) or rule out an exponential profile: the total budget still
permits \(t\asymp k\). The remaining obstruction is to control a long
chain of these actual mesh branches without imposing an invalid short-gap
bound.

## Top-band setup and phase bookkeeping

Let \(A\subset\mathbb Z_{>0}\), \(M(A)=k\), and let \(U\) be the largest odd
part of an element of \(A\). Put
\[
 P=(U/2,U]\cap(2\mathbb Z+1),\qquad
 B_i=\{u\in P:2^i u\in A\}.
\]
For \(\varepsilon\in\{1,3\}\pmod4\), write
\(X_i^\varepsilon=B_i\cap(\varepsilon+4\mathbb Z)\), and let
\(\kappa_i^\varepsilon\) be the independence number of the graph on
\(X_i^\varepsilon\) with edges
\[
 x\ne y,\qquad (x+y)/2\in B_{i+1}.
\]
If \(x,y\in X_i^\varepsilon\), their midpoint is an odd integer in \(P\):
it lies strictly above \(U/2\) and at most \(U\). Consequently
\[
 2^i x+2^i y=2^{i+1}(x+y)/2
\]
is an actual ambient witness exactly when this midpoint belongs to
\(B_{i+1}\). There are no omitted witness layers for this same-phase
subgraph. Further, distinct valuations in \(P\) have no cross-conflicts:
for \(i<i'\), the odd part of \(2^ix+2^{i'}y\) is
\(x+2^{i'-i}y>U\). Thus, for any chosen phase in each occupied valuation,
\[
 \sum_i \kappa_i^{\varepsilon_i}\le k.                 \tag{1}
\]
This inequality is only for chosen same-phase subsets. The two phases inside
one valuation need not have additive independence numbers: their cross-sums
can have valuation \(i+2\) and land outside this top band. No phase
independence numbers are added below unless a residue argument proves there
are no cross-edges.

## Exact residue-orbit lemma

Let \(X\subset\mathbb Z\) be finite and contained in one odd mod-\(4\) phase,
let \(T\subset\mathbb Z\) be a set of odd target midpoints with
\(|T|\ge2\), and join distinct \(x,y\in X\) when \((x+y)/2\in T\).
Set \(\kappa=\alpha(G(X,T))\), choose \(t_0\in T\), and let
\[
 g=\gcd\{t-t':t,t'\in T\}>0.
\]
Then:

1. All but at most \(2\kappa\) points of \(X\) lie in the two residue
   classes
   \[
    t_0\pmod{2g},\qquad t_0+g\pmod{2g}.                \tag{2}
   \]
2. The two parts \(X_0,X_1\) in (2) have no cross-edges. If
   \(\kappa_j=\alpha(G[X_j])\), then
   \[
    \kappa_0+\kappa_1\le\kappa.                         \tag{3}
   \]
3. Write \(T_j=T\cap(t_0+jg+2g\mathbb Z)\), \(n_j=|T_j|\), and split
   \(X_j\) further into \(X_{j,0},X_{j,1}\) modulo \(4g\), where
   \(X_{j,\ell}\) has residue \(t_0+jg+2\ell g\pmod{4g}\). An edge in
   one child has midpoint in \(T_j\), while an edge between the two
   children can have midpoint in the other lift. The direct palette on
   \(X_j\) is all of \(T\). Thus, with
   \(\rho(s)=\max(1,\lfloor(s+3)/2\rfloor)\), the edge-sum coloring
   lemma gives
   \[
    |X|\le 2\kappa+\sum_{j=0}^1\kappa_j
        \min\{\rho(n),2\rho(n_j)\},
    \qquad \kappa_0+\kappa_1\le\kappa.                 \tag{4}
   \]
   The \(2\kappa\) term is the explicit discarded mass outside the two
   residue classes.

**Proof.** Every edge satisfies
\[
 x+y\equiv 2t_0\pmod{2g},
\]
so if \(x\equiv r\pmod{2g}\), its partner must lie in the residue
\(\sigma(r)=2t_0-r\pmod{2g}\). The map \(\sigma\) is an involution. Distinct
\(\sigma\)-orbits have no edges between them. For a nonfixed orbit
\(\{r,\sigma(r)\}\), edges go only between the two residue classes; each
class by itself is independent. Taking the larger occupied side in every
nonfixed orbit gives one independent set, so the sum of these larger-side
sizes is at most \(\kappa\). The total number of points in all nonfixed
orbits is consequently at most \(2\kappa\).

The fixed residues solve \(2r=2t_0\pmod{2g}\), so are exactly the two
classes in (2). They have no cross-edges, since their pairwise residue sum
is \(2t_0+g\pmod{2g}\), not \(2t_0\). This proves (2) and (3). Each
target lift \(T_j\) is nonempty: if all targets were in the same lift,
their differences would all be divisible by \(2g\), contrary to the
definition of \(g\). For
\(x,y\in X_{j,\ell}\), their common residue modulo \(4g\) implies
\((x+y)/2\equiv t_0+jg\pmod{2g}\), so the midpoint lies in \(T_j\).
The coloring lemma on each child, with palette \(2T_j\), gives
\(|X_{j,\ell}|\le\kappa_j\rho(n_j)\); summing the two child bounds
gives \(|X_j|\le2\kappa_j\rho(n_j)\). Separately, the direct palette
\(2T\) on \(X_j\) gives \(|X_j|\le\kappa_j\rho(n)\). Taking the
minimum, summing over \(j\), and charging the discarded points proves
(4). \(\square\)

The number \(\rho(n_j)\) is the actual palette-coloring bound from
[the magnitude-shell argument](magnitude_shell_profile.md), not the
weaker greedy \(n_j+1\) estimate. The lemma is exact for arbitrary
locations of \(X,T\); it does not assume they are intervals or progressions.

## Phase consequences in the actual band

Apply the lemma with \(X=X_i^\varepsilon\) and \(T=B_{i+1}\). Because all
elements of \(T\) are odd, \(g\) is even. If \(T\) has both mod-\(4\)
phases, then \(v_2(g)=1\); the two fixed residues in (2) have opposite
mod-\(4\) phases. A source phase \(X_i^\varepsilon\) therefore meets only
one fixed parent residue class modulo \(2g\). Within that parent class,
the two child residues modulo \(4g\) have internal witnesses only in its
matching target lift; edges between the children can instead use the other
target lift.

If \(T\) occupies only one mod-\(4\) phase \(\tau\), then \(4\mid g\).
When \(\tau\ne\varepsilon\), neither fixed class in (2) meets
\(X_i^\varepsilon\), so
\[
 |X_i^\varepsilon|\le2\kappa_i^\varepsilon.            \tag{5}
\]
Thus a large source phase cannot contract into a target consisting solely
of the opposite phase. When \(\tau=\varepsilon\), both fixed classes may
meet the source phase, but their local independent numbers add as in (3);
the target's two lifts \(T_0,T_1\) must be tracked separately by (4).
If the target has both mod-\(4\) phases, the source phase instead meets
only one parent class \(X_j\), and (4) applies with just that parent's
term after the \(2\kappa\) discarded mass.

In particular, if the source phase has \(m\) points and the two target
lifts have \(n_0,n_1\) points, the correct bound is
\[
 m\le 2\kappa+\sum_{j=0}^1\kappa_j
       \min\{\rho(n),2\rho(n_j)\},
 \qquad \kappa_0+\kappa_1\le\kappa.                    \tag{6}
\]
Here \(n=n_0+n_1\). If both lifts are balanced,
\(n_0,n_1=(1/2+o(1))n\), then
\[
 m\le (1/2+o(1))\kappa n+2\kappa.                       \tag{7}
\]
Thus a \(3:1\) contraction forces only \(\kappa\ge6-o(1)\), not 12.
If one lift, say \(T_j\), has \(n_j=o(n)\), then the corresponding source
parent satisfies
\[
 |X_j|\le 2\kappa_j\rho(n_j)=O(\kappa_j(n_j+1)).
\]
All but this small parent branch and the at-most-\(2\kappa\) discarded
mass must therefore lie in the other fixed residue class, which can follow
the dominant target lift.

This is a residue-stability statement absent from the scalar flow ledger:
it identifies a small parent branch when its corresponding target lift is
small, but gives no extra balanced-lift cost. It tracks both mod-\(4\)
phases and the at-most-\(2\kappa\) discarded source points explicitly.

## What it does to the proposed \(3:1\) profile—and what it does not

For the profile \(m_i=3^{t-i}\) with every \(B_i\) in one mod-\(4\)
phase, the edge-sum coloring lemma applied directly to \(X=B_i\),
\(T=B_{i+1}\) gives
\[
 \kappa_i\ge \frac{m_i}{\rho(m_{i+1})}=6-o(1),           \tag{8}
\]
not the count-only greedy charge \(3\). This is a genuine obstruction to
the stated local realization with \(k_i\le3\). It is not yet an obstruction
to an exponential total profile: for \(t=\lfloor k/12\rfloor\), the
improved necessary cost \(6t\sim k/2\) still fits under (1). With the
residue refinement, all but \(2\kappa_i\) points of a phase class must
lie in at most two fixed residue classes modulo the actual next-layer
\(2g_i\) mesh. In a strongly unbalanced target split, the source parent
corresponding to the small target lift has size at most
\(O(\kappa_i(n_{i,j}+1))\); the bulk can follow the dominant lift.
Balanced target lifts add no stronger than the \(6-o(1)\) per-layer lower
bound.

That last alternative is the unresolved point. A single dominant mesh
branch can persist through many layers, and the band interval \((U/2,U]\)
can contain arbitrarily many points of a very coarse progression when
\(U\) is large. The lemma does not bound \(g_i\), the gap lengths, or the
number of such mesh refinements from \(k\) alone. It therefore does not
rule out a profile with a long nearly single-lift chain. The numerical
profile is still not asserted to be realizable: realizing every required
midpoint graph simultaneously remains the main additive constraint.

## Ruzsa calibration and exact remaining gap

The lemma is local to a true top primitive band and makes no claim that
different mod-\(4\) source phases can be combined. This matters for
calibration: Ruzsa's standard tower has \(\Theta(4^d)\) consecutive dense
magnitude shells while \(M(A)\le 2^{3d}\), so run length cannot be forced
to \(O(\log k)\). Its center is also carried through a long exact doubling
chain by realized ambient parallelogram relations
([relation-quotient calibration](ruzsa_relation_quotient_calibration.md)).
Any successful use of (2)--(7) must permit long mesh depth and must charge
only gaps or branches that the actual witness maps \(y\mapsto y+x\) fail
to reuse; a global short-gap or short-run assumption would reject the
calibration example.

The proved output here is (2)--(7), plus the local \(6-o(1)\) cost (8).
The open step is to turn the dominant-mesh alternative into a cumulative
ambient witness-reuse bound (or a size contraction) strong enough to rule
out a run of length \(\Theta(k)\). No quasipolynomial bound for general
top bands or unrestricted hosts follows from this note.
