# A common-center two-generation palette extraction

**Date:** 2026-12-05. This note couples two actual witness generations
through one fixed vertex of the original conflict graph. The second palette
is not obtained by applying a set theorem to an unrelated successor: every
second-generation witness is a translate of a sum of two neighbors of that
same center, and the rectangle energy comes from the conflict graph on the
first-generation star itself.

## The extraction theorem

Let \(A\subset\mathbb Z_{>0}\) be finite, let
\(k=\max(2,M(A))\), and use the shells
\[
 A_j=A\cap[2^ja,2^{j+1}a),\qquad a=\min A.
\]
Write \(m_j=|A_j|\). Suppose the three consecutive shells are a moderate
drop,
\[
 2\le m_i/m_{i+1}\le8,\qquad
 2\le m_{i+1}/m_{i+2}\le8.
 \tag{1}
\]
There is a vertex \(x\in A_i\) and a set
\[
 U_x\subseteq C_i:=\{u+v\in A:u,v\in A_i,\ u\ne v\}
                       \cap A_{i+1}
\]
such that, writing
\[
 T_x=\{u+v\in A:u,v\in U_x,\ u\ne v\}\subseteq A_{i+2},
\]
the following hold whenever \(m_i\ge4k^2\):
\[
 |U_x|\ge \frac{m_i}{2k},\qquad
 |T_x|\ge\frac{|U_x|}{2k}\ge\frac{m_i}{4k^2}.
 \tag{2}
\]
Thus both actual palettes lose only a polynomial factor in \(k\), and the
two stages share a common affine normalization. If in addition
\[
 m_i\ge8k^3,
 \tag{3}
\]
then \(T_x\) contains a subset \(T'_x\) with
\[
 |T'_x|\ge m_i/k^{O(1)},\qquad
 |T'_x+T'_x|\le k^{O(1)}|T'_x|.
 \tag{4}
\]
The constants in the \(O(1)\)'s are absolute. The second assertion uses
both moderate-drop lower bounds in (1); the upper bounds \(8\) are not
used. The first assertion only needs \(m_i\ge4k^2\).

## Proof and the retained provenance

Form the graph on \(B=A_i\) whose edges are distinct pairs with sum in
the original host \(A\). Its independence number is at most \(k\), so
Turan's bound gives
\[
 e(G[B])\ge \frac{m_i(m_i-k)}{2k}.
\]
Some \(x\in B\) has degree
\[
 d:=|N(x)|\ge\frac{m_i-k}{k}\ge\frac{m_i}{2k}.
 \tag{5}
\]
For \(Y=N(x)\), define the first-generation star palette
\[
 U_x=x+Y=\{x+y:y\in Y\}.
\]
Translation is injective, and each \(x+y\) is an actual sum in \(A\),
so \(U_x\subseteq C_i\cap A_{i+1}\) and \(|U_x|=d\). The dyadic
shell inclusion follows directly from
\(x,y\in[2^ia,2^{i+1}a)\).

The conflict graph induced by \(U_x\subseteq A\) still has independence
number at most \(k\). Since \(d\ge m_i/(2k)\ge2k\), another application
of Turan gives at least
\[
 e(H_x)\ge\frac{d(d-k)}{2k}\ge\frac{d^2}{4k}
 \tag{6}
\]
conflict edges. A fixed second-generation witness \(t=u+v\in A\)
colors a matching in \(H_x\), of size at most \(d/2\). Therefore its
actual witness palette \(T_x\) satisfies
\[
 |T_x|\ge\frac{2e(H_x)}d\ge\frac d{2k},
\]
which proves (2). Since \(U_x\subseteq A_{i+1}\), its pair sums that lie
in \(A\) belong to \(A_{i+2}\).

The important point is the exact normalization. For \(y,z\in Y\),
\[
 (x+y)+(x+z)=t\in A
 \quad\Longleftrightarrow\quad
 2x+(y+z)=t\in A.
 \tag{7}
\]
Put \(Z_x=T_x-2x\). Then every \(s\in Z_x\) is a sum \(y+z\) of
distinct members of the *same* original neighborhood \(Y\), with its
lift \(2x+s\) actually in \(A\). Also
\[
 (x+y)-(x+z)=y-z,
\]
so the full difference multiset of the first palette \(U_x\) is exactly
that of \(Y\). No new chart or Freiman re-embedding is used.

For clarity, define
\[
 r_x(s)=|\{\{y,z\}\subseteq Y:y\ne z,\ y+z=s\}|,
 \qquad s\in Z_x.
\]
Then \(e(H_x)=\sum_{s\in Z_x}r_x(s)\), and Cauchy together with (6)
gives the fiberwise mixed constraint
\[
 \sum_{s\in Z_x}r_x(s)^2
 \ge \frac{e(H_x)^2}{|T_x|}
 \ge \frac{d^4}{16k^2|T_x|}.
 \tag{8}
\]
Each term in (8) is an actual second-generation witness fiber, after
subtracting the same \(2x\). This is a palette-size versus popular-sum
energy tradeoff for a single realized center, rather than a count of
unrelated BSG pieces.

## Nonzero popular differences shared across the two generations

The same center gives a stronger incidence statement when \(d\ge4k^2\).
For a finite set \(S\), let
\[
 r_S(h)=|\{(a,b)\in S^2:a-b=h\}|
\]
be its ordered difference multiplicity. Then
\[
 \sum_{h\ne0}r_Y(h)r_{T_x}(h)\ge\frac{d^3}{8k^2}.
 \tag{8a}
\]
Moreover, at least \(5d/(32k^3)\) nonzero differences satisfy both
\[
 r_Y(h)\ge\frac{d}{16k^4},
 \qquad
 r_{T_x}(h)\ge\frac{d}{32k^2}.
 \tag{8b}
\]
Here \(T_x\) is the actual second palette, not its normalization.

To prove (8a), identify \(H_x\) with its graph on \(Y=N(x)\). Let
\(D_z\) be the degree of \(z\) there, and count ordered wedges
\[
 \mathcal W=\sum_{z\in Y}D_z(D_z-1).
\]
By (6), \(e(H_x)\ge d(d-k)/(2k)\). Jensen gives
\[
 \mathcal W\ge \frac{(2e(H_x))^2}{d}-2e(H_x)
 \ge \frac{d(d-k)(d-2k)}{k^2}
 \ge \frac{d^3}{8k^2}.
\]
For the middle inequality, \(4E^2/d-2E\) is increasing for
\(E\ge d/4\), and the lower edge bound exceeds \(d/4\); the last
inequality follows from \(d\ge4k^2\), \(k\ge2\).

An ordered wedge \((y,z,y')\), where \(y,y'\) are distinct neighbors of
\(z\), has actual witnesses
\[
 t=2x+y+z\in T_x,\qquad t'=2x+y'+z\in T_x.
\]
It maps to the pair of ordered differences
\[
 (y',y,t',t),\qquad h=y'-y=t'-t\ne0.
\]
This map is injective: \(y,y',t,t'\) recover
\(z=t-2x-y\). Its image is counted by
\(\sum_{h\ne0}r_Y(h)r_{T_x}(h)\), proving (8a).

For the popularity assertion, put \(q=|T_x|\le kd/2\), using (10), and
set \(a_0=d/(16k^4)\), \(b_0=d/(32k^2)\). The contribution to the sum
in (8a) from differences with \(r_Y(h)<a_0\) is at most
\(a_0q^2\le d^3/(64k^2)\). The contribution from those with
\(r_{T_x}(h)<b_0\) is at most \(b_0d^2=d^3/(32k^2)\). Thus the
differences satisfying both (8b) carry total product mass at least
\(5d^3/(64k^2)\). Each such difference contributes at most
\(r_Y(h)r_{T_x}(h)\le dq\le kd^2/2\); there must be at least
\(5d/(32k^3)\) of them.

This is not just the usual repeated-sum mixed energy: it couples
nonzero difference fibers in the original neighbor set \(Y\) to actual
second-palette differences \(t'-t\), through the same shared endpoint
\(z\) and the identity \(t'-t=y'-y\). Existing cross-layer
\(K_{2,2}\) energy controls equal-sum rectangles in a witness palette;
the present estimate controls popular *differences across generations*.
It remains fiberwise in the selected center and gives no bound on
collisions between the shifted palettes \(2x+Z_x\) for different centers.

To prove (4), use the rectangle-energy lemma in
[luna_moderate_drop_realization_2026-12-05.md](luna_moderate_drop_realization_2026-12-05.md):
its first inequality says that for any \(S\subseteq A_j\) with
\(|S|\ge4k^2\), the actual palette
\[
 C(S)=\{u+v\in A:u,v\in S,\ u\ne v\}
\]
obeys
\[
 E_+(C(S))\ge |S|^3/(5000k^4).
 \tag{9}
\]
The proof of (9) uses Turan, a balanced cut, and actual \(K_{2,2}\)'s;
the shell-mass ratio is not needed for this energy inequality. To obtain
the stated version for an arbitrary \(S\), run that proof with \(B=S\):
all estimates use only \(|S|\), the bound \(\alpha(G_A[S])\le k\), and
the fact that sums of two members of one dyadic shell lie in the next.
Under (3), (5) gives \(d\ge4k^2\), so (9) applies to \(S=U_x\) and
\(C(S)=T_x\).
The two lower bounds in (1) also imply
\[
 |T_x|\le m_{i+2}\le m_i/4\le (k/2)d.
 \tag{10}
\]
Combining (9) and (10),
\[
 \frac{E_+(T_x)}{|T_x|^3}
 \ge \frac{d^3/(5000k^4)}{(kd/2)^3}
 =\frac{8}{5000k^7}.
 \tag{11}
\]
Polynomial BSG applied once, to this **actual second-generation
palette**, yields \(T'_x\subseteq T_x\) with size
\(|T'_x|\ge |T_x|/k^{O(1)}\) and doubling at most \(k^{O(1)}\).
Using (2) gives (4). Translating \(T'_x\) by \(-2x\) preserves its
size and doubling; every point of that normalized subset still has the
actual form \(y+z\), \(y,z\in N(x)\), with \(2x+y+z\in A\).

The additive parallelograms behind (9) retain this provenance as well.
If a \(K_{2,2}\) in the cut of \(H_x\) has endpoints
\(x+y_1,x+y_2\) and \(x+z_1,x+z_2\), its four actual second witnesses
are
\[
 t_{ab}=2x+y_a+z_b\in A\quad(a,b\in\{1,2\}),
 \qquad t_{11}+t_{22}=t_{12}+t_{21}.
\]
After subtracting \(2x\), the parallelogram is still an equality among
four pair sums from the one fixed neighborhood \(N(x)\).

## Reindexing wedges across centers

The wedge count can also be reindexed by its common base endpoint and its
two actual second-generation witnesses. Put \(m=m_i\), and suppose
\[
 m\ge16k^3
\]
in addition to (1). For each \(x\in A_i\), let \(d_x\) be its degree in
the base conflict graph. Since
\[
 \sum_{x\in A_i}d_x\ge\frac{m(m-k)}k,
\]
at least \(m/(2k)\) vertices \(x\) have \(d_x\ge m/(4k)\): the low
degree vertices contribute at most \(m^2/(4k)\), while the total degree
is at least \(3m^2/(4k)\). Each such \(x\) has \(d_x\ge4k^2\), so the
ordered wedge bound above gives at least \(d_x^3/(8k^2)\) wedges. Summing
over these centers yields at least
\[
 \frac{m^4}{1024k^6}
 \tag{12}
\]
wedges.

For a wedge \((y,z,y')\) at center \(x\), set
\[
 t=2x+y+z,\qquad t'=2x+y'+z.
\]
Then \(z\in A_i\), \(t,t'\in A_{i+2}\), and \(t\ne t'\). For fixed
\((z,t,t')\) and \(x\), the other two wedge vertices are uniquely
\(y=t-2x-z\) and \(y'=t'-2x-z\). The number of possible ordered triples
\((z,t,t')\) is at most
\[
 m\,m_{i+2}(m_{i+2}-1)\le m^3/16,
\]
using the two lower drop ratios in (1). Averaging (12) therefore gives
one fixed \((z,t,t')\) supported by a center set
\[
 \mathcal X=\{x\in A_i:
       z,\ y=t-2x-z,\ y'=t'-2x-z\in N(x),\
       y\ne z,\ y'\ne z,\ y\ne y'\},
 \qquad |\mathcal X|\ge\frac{m}{64k^6}.
 \tag{13}
\]

For each \(x\in\mathcal X\), the four base points
\(x,z,y=t-2x-z,y'=t'-2x-z\) lie in \(A_i\), and the three successor
points
\[
 u_x=x+z,\qquad v_x=t-x-z=x+y,\qquad
 w_x=t'-x-z=x+y'
 \tag{14}
\]
are distinct elements of \(A_{i+1}\). They satisfy
\[
 u_x+v_x=t,\qquad u_x+w_x=t'.
 \tag{15}
\]
Thus the same anchor \(u_x\) participates in two actual reflection
matchings, with centers the distinct host vertices \(t,t'\).

One can remove all affine collisions with constant loss. For distinct
\(x,x'\), same-coordinate equalities among the triples
\(\{u_x,v_x,w_x\}\), \(\{u_{x'},v_{x'},w_{x'}\}\) are impossible.
Cross-coordinate equalities force one of
\[
 x+x'=t-2z,\quad x+x'=t'-2z,\quad
 x'-x=t'-t,\quad x'-x=t-t'.
 \tag{16}
\]
For fixed \(x\) these give at most four candidates \(x'\). The collision
graph on \(\mathcal X\) therefore has maximum degree at most four; it
has an independent subset \(\mathcal X'\) of size at least
\(|\mathcal X|/5\). Consequently the triples in (14) are pairwise
vertex-disjoint, and
\[
 U=\{u_x:x\in\mathcal X'\},\quad
 V=\{v_x:x\in\mathcal X'\},\quad
 W=\{w_x:x\in\mathcal X'\}
\]
are pairwise disjoint sets of the same size \(r=|\mathcal X'|\).
Equations (15) are now two genuine matchings of size \(r\), not merely
two lists with possible endpoint collisions.

This does not yet trigger the reflection-match independence theorem:
that theorem requires independent layers, whereas \(U,V,W\) need not be
independent. It does force a residual-palette cost. The set \(U\) has no
internal edge with witness \(t\) or \(t'\). For example, if
\(u_x+u_{x'}=t\), then \(u_{x'}=t-u_x=v_x\), contradicting \(U\cap V\)
\(=\varnothing\); the \(t'\) case is identical. Since
\(\alpha(G_A[U])\le k\), for \(r>k\) Turan gives at least
\(r(r-k)/(2k)\) actual conflict edges inside \(U\), all with witnesses
in \(A_{i+2}\setminus\{t,t'\}\). Each such witness colors a matching
of size at most \(r/2\), so the number of distinct residual witnesses
is at least
\[
 \frac{r-k}{k}\ge \frac{m}{320k^7}-1.
 \tag{17}
\]
In particular, if \(m\ge640k^7\), at least \(m/(640k^7)\) additional
actual second-shell witnesses are forced.

This is a cross-center consequence, not a bound obtained by summing
\(|T_x|\): the triple space is explicitly bounded by \(m m_{i+2}^2\),
and the extracted matching copies are disjoint after the finite affine
collision pruning. It still permits the residual palette in (17) to
absorb the remaining conflicts, and gives no independent set of size
\(r\). Thus it quantifies the obstruction to applying reflection-match
rigidity rather than supplying its missing independent-layer hypothesis.


## Scope and the remaining gluing gate

The point is not just that two structured subsets share an affine span:
the first palette is an actual translated neighborhood, and the second
palette is generated by conflict edges on precisely that translated
neighborhood. The proof uses no assumed conflict closure and tests every
edge in the original host \(A\).

It is compatible with Ruzsa and guarded/thinned Ruzsa examples. It does
not assert that \(U_x\) or \(T'_x\) is dense in any proper chart, nor that
the normalized sums \(Z_x\) themselves belong to \(A\); only their lifts
\(2x+Z_x=T_x\) do. Thus it does not contradict the sparse-chart thinning
obstruction.

Nor may the estimates be summed over different centers. Even if the star
fibers \(U_x\) are disjoint, second outputs can coincide whenever
\[
 2x+s=2x'+s',\qquad s\in Z_x,\ s'\in Z_{x'}.
\]
No bound here controls this shifted-fiber overlap, or selects an
independent set across the stars. That common-center output-collision
problem is the precise remaining gap for turning the local bridge into a
moderate-drop run-length or unrestricted square-root-order bound.
