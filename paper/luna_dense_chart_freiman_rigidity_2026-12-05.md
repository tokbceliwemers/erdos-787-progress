# Dense Freiman charts are affine on the box

**Date:** 2026-12-05. This note proves a quantitative extension lemma for
near-full subsets of a finite coordinate box. It also checks a midpoint-only
variant when both a source and its actual target set are near-full. These are
local rigidity statements, not a lower bound for the unrestricted
Erdős–Moser problem.

The motivation is the independent-thinning obstruction in
[luna_witness_clique.md](luna_witness_clique.md): a positive Ruzsa host can
have \(n\asymp N\), \(M(A)=\exp(O(\sqrt{\log N}))\), and no witnessed clique
larger than \(O((\log N)^3)\). The lemma below says that a Freiman-2 chart
occupying almost all of a proper coordinate box cannot be nonlinearly
re-embedded into a torsion-free ambient group. It does not by itself turn
the thinning obstruction into a contradiction or prove a global bound.

## 1. Quantitative affine extension

Let \(r\ge1\) and
\[
 P=\prod_{i=1}^r\{0,1,\ldots,L_i-1\}\subset\mathbb Z^r,
 \qquad L_i\ge1,
 \tag{1}
\]
and suppose \(S\subseteq P\) has at most \(256^{-r}|P|\) missing points.
Let \(G\) be an abelian group and \(f:S\to G\) satisfy the Freiman
two-sum implication
\[
 x+y=z+w\quad\Longrightarrow\quad
 f(x)+f(y)=f(z)+f(w)
 \tag{2}
\]
for all \(x,y,z,w\in S\). Repeated endpoints are allowed in (2).

Then there are \(b,c_1,\ldots,c_r\in G\) such that
\[
 f(x)=b+\sum_{i=1}^r x_i c_i\qquad(x\in S).
 \tag{3}
\]
No torsion-free assumption on \(G\) is needed for this affine extension.

### Small increments

Set \(s_i=0\) if \(L_i=1\), and otherwise
\[
 s_i=\max\{1,\lfloor L_i/4\rfloor\},\qquad
 H=\prod_i\{-s_i,\ldots,s_i\}.
\]
For \(h\in H\), define
\[
 P_h=\{x\in P:x+h\in P\}.
\]
In each non-singleton coordinate, \(L_i-|h_i|\ge L_i/2\), including
the short case \(L_i=2\). Hence \(|P_h|\ge2^{-r}|P|\). At most
\(2|P\setminus S|\) points of \(P_h\) have \(x\) or \(x+h\) missing
from \(S\), so \(S\cap(S-h)\ne\varnothing\).

For every \(x\in P_h\) with \(x,x+h\in S\), write
\(\Delta_h(x)=f(x+h)-f(x)\). If \(x,y\) are any two such bases, then
\[
 (x+h)+y=x+(y+h).
\]
Applying (2), including when some endpoints coincide, shows
\(\Delta_h(x)=\Delta_h(y)\). Thus there is a well-defined \(c_h\in G\)
such that
\[
 f(x+h)-f(x)=c_h
\quad\text{whenever }x,x+h\in S.
 \tag{4}
\]
Also \(c_0=0\).

If \(h,g,h+g\in H\), the set of \(x\) for which
\(x,x+h,x+h+g\in P\) has size at least \(2^{-r}|P|\). Indeed, in each
coordinate the three offsets \(0,h_i,h_i+g_i\) have pairwise distances
at most \(s_i\), so their common translated interval has length at least
\(L_i-s_i\ge L_i/2\). Excluding the at most \(3|P\setminus S|\)
positions where one of these three points is missing leaves a valid
triple, since \(3\cdot256^{-r}<2^{-r}\). Applying (4) to its three
edges gives
\[
 c_{h+g}=c_h+c_g \qquad(h,g,h+g\in H).
 \tag{5}
\]

Let \(e_i\) be the \(i\)-th coordinate vector, and set \(c_i=c_{e_i}\)
for \(L_i\ge2\), \(c_i=0\) for \(L_i=1\). Decompose any \(h\in H\)
into signed unit coordinate steps, keeping every partial sum in \(H\).
Equation (5) then yields
\[
 c_h=\sum_i h_i c_i \qquad(h\in H).
 \tag{6}
\]
For \(L_i=2\) or \(3\), \(s_i=1\), so a coordinate is used at most once;
there is no attempt to form the invalid displacement \(2e_i\) in a
two-point side.

### Connecting the whole set

Partition each coordinate interval with \(L_i\ge16\) into 16 consecutive
intervals whose sizes differ by at most one. Each has size at least
\(L_i/32\), and the distance between any two points in a common or
adjacent interval is at most \(s_i\). If \(2\le L_i<16\), use singleton
intervals; adjacent representatives differ by \(1=s_i\). A singleton
coordinate has just one interval.

Every product cell has size at least \(32^{-r}|P|\), larger than the
number \(256^{-r}|P|\) of holes. Therefore every cell meets \(S\). For
\(x,y\in S\) in one cell, \(y-x\in H\), so (4) and (6) give
\[
 \bigl(f(y)-\textstyle\sum_i y_i c_i\bigr)
 =\bigl(f(x)-\textstyle\sum_i x_i c_i\bigr).
\]
The grid of product cells is connected. Choose one point of \(S\) in
each cell; representatives in adjacent cells also differ by a vector in
\(H\), so the same identity propagates between cells. The parenthesized
quantity is consequently one fixed \(b\) on all of \(S\), proving (3).

The constants are deliberately wasteful: the proof only needs a hole
fraction smaller than the minimum pair/triple overlap and the smallest
product-cell fraction. The explicit \(256^{-r}\) works uniformly for
singleton, short, and long coordinate sides.

## 2. What “proper re-embedding” follows

Suppose additionally that \(f\) is injective on \(S\), as it is for a
Freiman-2 isomorphism. Let
\[
 P_{1/4}=\prod_i\{0,\ldots,\lfloor L_i/4\rfloor\}\subseteq P.
\]
This is a proper subbox and
\[
 |P_{1/4}|\ge4^{-r}|P|.
 \tag{7}
\]
The affine extension (3) is injective on \(P_{1/4}\), and in fact is a
Freiman-2 isomorphism there as a coordinate box. To see this, suppose
\[
 f_{\rm aff}(u)+f_{\rm aff}(v)
   =f_{\rm aff}(u')+f_{\rm aff}(v'),\qquad u,v,u',v'\in P_{1/4}.
\]
Writing \(h=u+v-u'-v'\), affineness gives
\(\sum_i h_i c_i=0\), while \(|h_i|\le2\lfloor L_i/4\rfloor\le L_i/2\).
If \(h\ne0\), then
\[
 |\{x\in P:x,x+h\in P\}|
   =\prod_i(L_i-|h_i|)\ge2^{-r}|P|.
\]
After deleting at most \(2|P\setminus S|\), some \(x,x+h\) both lie
in \(S\). By (3), \(f(x+h)-f(x)=\sum_i h_ic_i=0\), contradicting
injectivity of \(f\). Thus \(h=0\). This proves reflection of
coordinate two-sum equalities; preservation follows from (3).

Consequently, if the original progression chart is itself a
Freiman-2-isomorphism from its coordinate box, a near-full Freiman-2
re-embedding contains a genuine Freiman-2 chart on a subbox of relative
size at least \(4^{-r}\). If “proper progression” means only pointwise
injectivity and permits extra ambient two-sum relations not present in the
coordinate box, the conclusion is only affine on coordinates; one must
not silently call the resulting subbox a Freiman-2-isomorphism of those
extra relations.

The extension need not be injective on all of \(P\). The proof only rules
out a nonzero kernel vector \(h\) while its translate overlap exceeds the
hole budget. It does rule out every kernel vector with
\(|h_i|\le L_i/2\), which is enough for the proper subbox above.

## 3. Bonus: midpoint equations with dense source and target

There is a related version requiring fewer equations. Let \(r\ge1\) and
let \(X,T\subseteq P\) each omit at most \(256^{-r}|P|\) points. Let \(G\) be an abelian
group, \(a:X\to G\), and \(b:T\to G\), and assume only that
\[
 a(x)+a(y)=b((x+y)/2)
 \tag{8}
\]
whenever \(x,y\in X\) are distinct, \(x+y\) is even
coordinatewise, and their midpoint lies in \(T\). No Freiman-2
preservation/reflection assumption is made.

Let \(M_i=\lceil L_i/2\rceil\), \(J=\prod_i[0,M_i-1]\), and take the
even parity subbox \(2J\subseteq P\). It satisfies
\[
 |J|\ge2^{-r}|P|,\qquad J+J\subseteq P.
\tag{9}
\]
Write \(X_J=\{w\in J:2w\in X\}\). For a small displacement
\(h\in H_J=\prod_i[-s_i,s_i]\), with \(s_i=0\) if \(M_i=1\) and
\(s_i=\max(1,\lfloor M_i/4\rfloor)\) otherwise, consider any
\(w,v\in X_J\) such that \(w+h,v+h\in X_J\).

There is a mediator \(z\in J\cap(J-h)\) such that
\[
 z,z+h\in X_J,\qquad
 w+z+h,\ v+z+h\in T,
\tag{10}
\]
and the four endpoint inequalities
\(w\ne z+h,\ w+h\ne z,\ v\ne z+h,\ v+h\ne z\) hold, provided
\[
 |P|\ge 8\cdot4^r.
\tag{11}
\]
Indeed, \(|J\cap(J-h)|\ge2^{-r}|J|\ge4^{-r}|P|\). At most
\(2|P\setminus X|\) candidates fail the two source conditions; at most
\(2|P\setminus T|\) fail the two target conditions, since each target
is an injective translate of \(z\); and at most four further candidates
violate one of the endpoint inequalities. Put \(Q=4^{-r}|P|\). The
initial candidate count is at least \(Q\ge8\), while the total hole
exclusions are at most
\[
4\cdot256^{-r}|P|=\frac{4}{64^r}Q\le Q/16
\]
for \(r\ge1\). After also excluding at most four endpoint collisions,
at least \(15Q/16-4\ge7/2>0\) candidates remain. Thus a mediator exists;
this comparison is relative to the candidate pool and is valid for
arbitrarily large \(|P|\).

For this \(z\), the two equations
\[
\begin{aligned}
 a(2w)+a(2z+2h)&=b(w+z+h),\\
 a(2w+2h)+a(2z)&=b(w+z+h)
\end{aligned}
\]
are both instances of (8), with distinct endpoints. Hence
\[
 a(2w+2h)-a(2w)=a(2z+2h)-a(2z).
\]
Using the same \(z\) for \(v\) shows that this increment is independent
of the source base:
\[
 a(2w+2h)-a(2w)=a(2v+2h)-a(2v).
 \tag{12}
\]
The common increment for every small \(h\) is therefore well-defined.
For \(h,g,h+g\in H_J\), a triple
\(w,w+h,w+h+g\in X_J\) exists: its unpunctured overlap is at least
\(2^{-r}|J|\ge4^{-r}|P|\), and at most \(3|P\setminus X|\) positions
are lost. The same telescoping proves additivity of these increments.
The block partition from §1, now applied to \(J\) and \(X_J\), completes
the argument: \(a(2w)\) is affine in \(w\) on all \(w\in X_J\), and
extends affinely to \(J\).

On any target point \(t=w+z\in T\) with distinct \(w,z\in X_J\), (8)
then forces \(b(t)=2b_0+\sum_i t_i c_i\). This conclusion is only on
the actually represented midpoint subset of \(T\); the hypotheses do
not assert that every point of \(T\) has such a representation.

If \(a\) is also injective, the source chart \(w\mapsto a(2w)\) on
\(X_J\) has at most \(2^r256^{-r}|J|=128^{-r}|J|\) holes. Since
\(2\cdot128^{-r}<2^{-r}\), the translate-overlap argument of §2 still
finds a source pair for every nonzero displacement with
\(|h_i|\le M_i/2\); hence the affine extension is injective on a central
half-box of \(J\). Restricting further to a quarter-box gives a Freiman-2
embedding of the coordinate box. This bonus applies to two dense true successor charts
with all actual midpoint targets present. It does not handle an isolated
dense chart whose witnesses may lie outside the target chart, nor does it
give a global Erdős–Moser bound.

## 4. Consequence for the fixed-model thinning obstruction

Apply the fixed-integer-model result in
[`luna_thinning_sparse_chart_obstruction_2026-12-05.md`](luna_thinning_sparse_chart_obstruction_2026-12-05.md)
on its high-probability event, with fixed retention probability \(p=1/4\)
and density threshold \(\rho=3/4\). That result excludes a proper
ambient GAP of rank \(s\), volume at least
\(C_{p,\rho}(s+1)\log n\), and fill at least \(\rho\). Uniformly in
rank the cutoff is \(O((\log n)^2)\); when \(s\le r=O(\log k)\), the
sharper relevant cutoff is \(O((r+1)\log n)\). A chart whose output
volume is merely polynomial in \(k\) need not exceed this cutoff; the
large-volume comparison below is essential.

First, suppose \(S\subseteq P\) has at most \(256^{-r}|P|\) holes, and an injective
Freiman-2 map \(f:S\to A_p\subset\mathbb Z\) is given. Section 2 makes
the affine map injective on \(P_{1/4}\), so its image is a proper GAP of
volume \(V\ge4^{-r}|P|\), rank \(s\le r\), and ambient points from
\(A_p\) at every image of \(S\cap P_{1/4}\). Its fill fraction is at
least
\[
1-\frac{|P\setminus S|}{|P_{1/4}|}\ge1-64^{-r}\ge63/64>3/4.
\]
Also \(|P|\le |S|/(1-256^{-r})\le2|A_p|\le2n\), so the thinning
theorem's volume upper range applies. Therefore this chart is impossible
whenever
\[
4^{-r}|P|\ge C_{p,\rho}(r+1)\log n.
\tag{13}
\]

The same conclusion holds for the two-chart, actual-witness hypothesis
of §3. Let \(X,T\subseteq P\) each have at most \(256^{-r}|P|\) holes,
let \(a:X\to A_p\) be injective, and let \(b:T\to A_p\) satisfy (8)
for the specified distinct source endpoints and actual midpoint targets.
The bonus argument gives the affine source chart on \(J\). Its central
quarter-box has volume \(V\ge4^{-r}|J|\ge8^{-r}|P|\), rank at most
\(r\), and actual fill at least
\[
1-\frac{|P\setminus X|}{V}\ge1-32^{-r}\ge31/32>3/4.
\]
Since \(|P|\le2|A_p|\le2n\), it contradicts the same thinning result
provided the mediator-size hypothesis (11) also holds and
\[
8^{-r}|P|\ge C_{p,\rho}(r+1)\log n.
\tag{14}
\]
The second statement needs the dense actual successor chart and all
midpoint witness equations in §3; an isolated exact-witness source chart
with targets outside \(T\) is not covered.

In particular, if \(r\le C_0\log(2k)\) and \(|P|\ge n/k^C\), the
output volumes in (13) or (14) are at least \(n/k^{C'}\) for a constant
\(C'=C+O(C_0)\). They contradict constant-\(p\) thinning when this
volume exceeds \(C_{p,\rho}(r+1)\log n\); for example, it suffices that
\(n/k^{C'}\gg (\log k)\log n\), and, in the two-chart case, (11) holds
as well. These conditions hold in the Ruzsa
thinning family: \(n=\exp(\Theta(d^2))\), while the proved bound for
\(M(A_p)\) is \(\exp(O(d))\), so any fixed power loss in \(k\) leaves
volume far above the rank-sensitive \(O(d^3)\) cutoff. This is a
fixed-model obstruction to ultra-dense large re-embeddings in that
thinned family, not a general lower bound for arbitrary hosts.
