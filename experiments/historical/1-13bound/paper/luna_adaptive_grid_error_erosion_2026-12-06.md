# Adaptive-grid midpoint error and erosion

**Date:** 2026-12-06. This note gives a no-parity comparator for changing
floor-anchor grids, a varying-grid additive erosion criterion, and a
scoped approximate-rigidity barrier on the reachable sparse scalar tower.
The comparison graph is deliberately not an exact integer host.

## No-parity comparison graph

Let \(F_{i+1}\subseteq\operatorname{Mid}(F_i)\subseteq\mathbb Z^r\), and
let \(\alpha_i\) be the independence number of the actual midpoint
conflict graph on \(F_i\). At layer \(i\), choose any floor grid with
integer side \(b_i\ge1\) and origin \(o_i\in\mathbb R^r\). For \(x\in\mathbb Z^r\),
write coordinatewise
\[
a_i(x)=o_i+b_i\left\lfloor\frac{x-o_i}{b_i}\right\rfloor,
\qquad r_i(x)=x-a_i(x)\in[0,b_i)^r.
\]
The active anchors are \(A_i=\{a_i(x):x\in F_i\}\). For a target
\(z=(x+y)/2\in F_{i+1}\), its target anchor \(q=a_{i+1}(z)\) satisfies
\[
q-\frac{a_i(x)+a_i(y)}2
=\frac{r_i(x)+r_i(y)}2-r_{i+1}(z),
\qquad
\left\|q-\frac{a_i(x)+a_i(y)}2\right\|_\infty
<\epsilon_i,
\quad
\epsilon_i=\max(b_i,b_{i+1}). \tag{1}
\]
The origin cancels; only the two cell widths matter. The same statement
holds for arbitrary anchor maps if every actual witness has uniform
midpoint defect at most \(\epsilon_i\).

Define the comparison graph \(\Gamma_i\) on the distinct active anchors
\(A_i\): distinct \(a,a'\) are adjacent if some \(q\in A_{i+1}\) obeys
\[
\left\|q-\frac{a+a'}2\right\|_\infty\le\epsilon_i.
\tag{2}
\]
This is a geometric comparison graph, not an exact host graph: (2) may
hold without any source-pair witness. Nevertheless, if \(S\subseteq A_i\)
is independent in \(\Gamma_i\), choose one representative
\(x_a\in F_i\) from each cell \(a\in S\). If two representatives had an
actual midpoint in \(F_{i+1}\), (1) would create a comparison edge between
their distinct cells. Thus the representatives are independent in the
actual conflict graph, and
\[
\beta_i:=\alpha(\Gamma_i)\le\alpha_i,\qquad
\sum_i\beta_i\le\sum_i\alpha_i=K. \tag{3}
\]
There is no parity split or \(2^r\) factor. In particular, actual
integrality is used only for the genuine midpoint witnesses; the coarse
anchors and comparison edges may be half-integral or real.
The erosion proof uses the full active target-anchor set \(A_{i+1}\);
false-positive comparison edges are harmless because their target anchors
still belong to \(P_{i+1}\) and certify its support.

## Varying-grid corner erosion

Let \(P_i=\operatorname{conv}(A_i)\), and let \(J_i\) count grid cells of
side \(b_i\) whose closures lie in \(P_i\) but contain fewer than
\(\delta_i b_i^r\) vertices of \(F_i\), for any chosen \(\delta_i>0\).
A cell not counted by \(J_i\) is active. Suppose
\(B_0=c+[-R_0,R_0]^r\subseteq P_0\), and the chain has nonempty layers
\(F_0,\ldots,F_T\) followed by \(F_{T+1}=\varnothing\). Put
\[
a_i=8b_i(1+J_i+\alpha_i)^{1/r},\qquad
\rho_i=2a_i+\epsilon_i\ (i<T),\qquad
\rho_T=2a_T. \tag{4}
\]
If
\[
\sum_{i=0}^{T}\rho_i<R_0, \tag{5}
\]
then the chain cannot terminate.

Indeed, inductively retain the concentric box of radius
\(R_i=R_0-\sum_{j<i}\rho_j\) in \(P_i\). In any nonzero support
direction \(u\), the inward corner cube of side \(a_i\) contains at least
\((a_i/(4b_i))^r=2^r(1+J_i+\alpha_i)\) whole grid cells. At most
\(J_i\) are underfilled; the rest supply more than \(\alpha_i\) distinct
active anchors in the cap. For \(i<T\), this exceeds \(\beta_i\), so a
comparison edge joins two cap anchors. Its target anchor lies within
\(\epsilon_i\) of their midpoint. Since the support gap between consecutive
boxes is \(\rho_i\|u\|_1\), every cap anchor lies at least
\[
(\rho_i-a_i)\|u\|_1=(a_i+\epsilon_i)\|u\|_1
\]
beyond the next box; the target anchor is therefore still strictly beyond
that box. This proves \(P_{i+1}\) contains the next box. At \(i=T\), the
same cap has more than \(\alpha_T\) distinct source cells, impossible
because the actual terminal conflict graph has no edges. Condition (5)
keeps every tested corner cube inside its current box.

The threshold \(\delta_i\) affects which cells are counted as defective,
but not the erosion formula: every nondefective cell contains at least
one actual vertex, which is all the comparison-graph argument needs.
For \(J=\sum_iJ_i\), \(b_*=\max_i b_i\), \(n=T+1\le K\), and
\(E=\sum_{i<T}\epsilon_i\), subadditivity and Hölder give
\[
\sum_i\rho_i
\le16b_*\left(2K+K^{1-1/r}J^{1/r}\right)+E. \tag{6}
\]
For floor grids, \(E\le Kb_*\), regardless of how far the origins move.
Thus termination implies
\[
R_0\le33b_*K+16b_*K^{1-1/r}J^{1/r}. \tag{7}
\]
More generally, for arbitrary anchor charts the required chart-motion
budget is exactly the additive support loss \(E=\sum_i\epsilon_i\);
movement with \(E\) comparable to \(R_0\) can consume the entire retained
radius, while smaller \(E\) enters (5) additively.

For example, if \(r=O(\log(2K))\), \(b_*,E\le K^{O(1)}\), and
\(J\le K^{O(r)}\), then (5) forces any terminating chain to have
\(R_0\le K^{O(1)}\). If the ambient box has side \(K^{O(1)}R_0\), this
gives \(|F_0|\le\exp(O(\log^2(2K)))\). In anchor form, it suffices to
assume the whole initial anchor hull \(P_0\) lies in such an outer box:
for floor anchors, \(|F_0|\le b_0^r|A_0|\), and the outer-box cell count
bounds \(|A_0|\). An inner surviving box alone does not bound an arbitrary
outer spike; for general many-to-one charts one also needs a
fiber-multiplicity bound.

There is a sharp rank-one consequence for the reachable sparse tower from
the affine-rigidity note. Here
\(R_0\ge(|Y_0|-1-b_0)/2=\exp(\Theta(d^2))\),
while \(K_Y=\exp(\Theta(d))\). If the diagnostic sides satisfy
\(b_i\le K_Y^{O(1)}\), then \(b_*=\max_i b_i\le K_Y^{O(1)}\) and
\(E\le K_Yb_*\). Applying the rank-one form of (6) to any terminating
chain gives
\[
R_0\le33b_*K_Y+16b_*J,\qquad
J\ge\frac{R_0}{16b_*}-\frac{33}{16}K_Y
=\exp(\Theta(d^2)). \tag{8}
\]
This holds for arbitrary origins and any positive thresholds \(\delta_i\),
in particular inverse-polynomial thresholds. Thus adaptive polynomial
floor meshes cannot make the total number of underfilled cells polynomial
in \(K_Y\); their movement error remains only \(E\le K_Yb_*\), negligible
on this span scale.

## Approximate affine rigidity on the sparse scalar tower

Use the reachable rank-one chain \(Y_i\) and retained sets \(X_0,X_1\)
from paper/luna_sparse_affine_rigidity_2026-12-06.md. On its
high-probability combinatorial event,
\[
|X_0|=\Theta(pH)=\exp(\Theta(d^2)),\qquad
K_Y=\exp(\Theta(d)),\qquad p=e^{-\gamma d}.
\]
Every retained actual witness has the form
\[
(G+m)+(G+n)=2(G+t),\qquad t=(m+n)/2.
\]
Let \(V\) be any normed vector space, and suppose \(f:X_0\to V\),
\(g:Y_1\to V\) satisfy the uniform approximate witness equations
\[
\left\|f(m)+f(n)-g((m+n)/2)\right\|\le\varepsilon
\tag{8}
\]
Every witness used below has its target in \(Y_1\) by definition, so no
values of \(g\) outside \(Y_1\) are required.
for every retained actual witness with distinct endpoints.

The combinatorial event in the sparse-affine note, augmented by two
retained grade-one targets in separated central intervals, implies
\[
\left\|f(m)-\left(b+\frac m2\theta\right)\right\|
\le C\varepsilon\qquad(m\in X_0) \tag{9}
\]
for some \(b,\theta\in V\) and an absolute \(C\). Here is the stability
argument.

For a parity \(\sigma\) and \(1\le h\le L=\lfloor H/8\rfloor\), write
\[
\Delta_h^\sigma(u)=f(2(u+h)+\sigma)-f(2u+\sigma).
\]
The disjoint mediator supports used in the exact note still exist.
Subtracting the two approximate witness equations at a successful
mediator gives a \(2\varepsilon\) error; comparing two bases through the
same mediator gives
\[
\|\Delta_h^\sigma(u)-\Delta_h^\sigma(v)\|\le4\varepsilon. \tag{10}
\]
With probability \(1-o(1)\) every \(h\le L\) has a retained base pair,
since \(Hp^2\gg\log H\). Choose one increment value \(a_\sigma(h)\).
For each \(h,g\ge1\) with \(h+g\le L\), the retained-triple event from
the exact note and the algebraic identity
\(\Delta_{h+g}(u)=\Delta_h(u)+\Delta_g(u+h)\) yield
\[
\|a_\sigma(h+g)-a_\sigma(h)-a_\sigma(g)\|\le12\varepsilon. \tag{11}
\]
Set \(a_\sigma(0)=0\) and extend to all integers \(n=qL+t\),
\(0\le t<L\), by \(\widetilde a_\sigma(n)=q a_\sigma(L)+a_\sigma(t)\).
For residues crossing \(L\), put \(r=s+t-L\) and compare
\(L=(L-s)+s\) with \(t=(L-s)+r\); (11) shows that this extension has
global additive defect at most \(24\varepsilon\). Also
\(\widetilde a_\sigma(Lh)=h a_\sigma(L)\). Repeating the addition of
\(h\) exactly \(L\) times and dividing by \(L\) gives, with
\(\theta_\sigma=a_\sigma(L)/L\),
\[
\|a_\sigma(h)-h\theta_\sigma\|\le24\varepsilon
\quad(1\le h\le L). \tag{12}
\]

The longest unretained run in each parity class is
\(D=O(p^{-1}\log H)=o(H)\). To connect arbitrary retained bases, partition
their interval into 32 equal windows and choose a retained point near
each interior boundary. The resulting consecutive gaps are at most
\(H/32+2D<L\), so (10)--(12) telescope through only \(O(1)\) increments.
Thus for each parity there is \(b_\sigma\) with
\[
\|f(2u+\sigma)-(b_\sigma+u\theta_\sigma)\|\le C_0\varepsilon
\quad(u\in U_\sigma). \tag{13}
\]
This constant-size bridge is essential; summing over all retained gaps
would introduce a factor depending on \(p^{-1}\) or \(H\).

Choose retained targets \(t_-,t_+\in Y_1\) with
\(t_-\in[-H/16,-H/32]\) and \(t_+\in[H/32,H/16]\). Each has, with high probability, a retained
distinct-endpoint decomposition in both parities, by the decomposition
event in the exact note. Applying (8) and (13) to these two targets gives
\[
\|2(b_0-b_1)+t\theta_0-(t-1)\theta_1\|\le C_1\varepsilon
\quad(t=t_-,t_+).
\]
Since \(|t_+-t_-|\gg H\),
\(\|\theta_0-\theta_1\|=O(\varepsilon/H)\), and either displayed
identity then gives \(2(b_1-b_0)=\theta_0+O(\varepsilon)\).
Substitution in (13) proves (9). The event is host-combinatorial, so
(9) holds simultaneously for every map satisfying (8).

## Capacity consequence and scope

Specialize to \(V=\mathbb R^s\) with sup norm, and suppose
\(f:X_0\to\mathbb Z^s\) is injective with each coordinate diameter at most
\(D\). Put \(E=C\varepsilon\). If \(\theta\ne0\), choose \(j\) with
\(|\theta_j|=\max_k|\theta_k|\). For any fixed integer value of coordinate
\(j\), an image within sup distance \(E\) of the line in (9) has each
other coordinate within \(2E\) of a determined real value. Hence
\[
|X_0|\le(D+1)\bigl(C(\varepsilon+1)\bigr)^{s-1}. \tag{14}
\]
If \(\theta=0\), instead
\[
|X_0|\le\bigl(C(\varepsilon+1)\bigr)^s. \tag{15}
\]
For \(D\le K_Y^{O(1)}\) and \(s=O(\log(2K_Y))\), while
\(\log|X_0|=\Theta(d^2)\) and \(\log K_Y=\Theta(d)\), these inequalities
force \(\varepsilon+1\ge K_Y^c\) for some \(c>0\), unless no such
injective map exists. Thus subpolynomial uniform witness error cannot
compress this actual sparse host into polynomial coordinate diameter at
logarithmic rank. This does not rule out polynomial errors: the floor-grid
comparator itself pays \(\epsilon_i=\max(b_i,b_{i+1})\), and polynomial
mesh widths incur polynomial error.
