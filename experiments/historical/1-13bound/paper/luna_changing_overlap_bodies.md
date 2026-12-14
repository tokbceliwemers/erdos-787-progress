# The \(c_1>2R\) tower theorem: truncated rays and a hard-direction gadget

## Model

Let \(K_i\subset\mathbb R^d\) be compact centered symmetric convex bodies, each contained in the common slab \(\{|x_1|\le R\}\) (no nesting or monotonicity is assumed), let \(\Lambda_i\) be full lattices, and let
\[
  c_1>2R,\qquad A_i=2^i(c+\Lambda_i\cap K_i),\qquad A=\bigcup_{i=0}^T A_i.
\]

## Theorem

There is an absolute constant \(C\), independent of the ambient dimension, the bodies, the lattices, and \(T\), such that every such host satisfies
\[
  \log |A|\le C\bigl(\log(2+k)\bigr)^2,
  \qquad k=\alpha(G_A).
\]

Conflicts are distinct pairs \(x,y\in A\) with \(x+y\in A\); write \(k=\alpha(G_A)\). Since \(c_1>2R\), every host point has positive first coordinate. Let \(H=\langle A\rangle_{\mathbb Z}\), a finitely generated free abelian group. The first-coordinate homomorphism on \(H\) is positive on the finite set \(A\), so positivity persists on an open neighborhood in \(\operatorname{Hom}(H,\mathbb R)\). Choose a rational homomorphism in that neighborhood avoiding the finitely many hyperplanes \(\phi(a-b)=0\) for distinct hosts and \(\phi(a+b-z)=0\) whenever \(a+b\ne z\) originally, then clear denominators. The resulting map into \(\mathbb Z\) is injective on hosts, positive, and preserves the conflict graph exactly. Write \(C=\phi(c)>0\). Since \(0\in\Lambda_i\cap K_i\), every center \(2^ic\) belongs to \(A\), and its image is \(2^iC\). These are positive integers in distinct absolute dyadic magnitude bins. The universal [magnitude-bin lemma](luna_magnitude_profile.md) (\(\le k^3\) occupied bins) therefore gives the exact bound \(T+1\le k^3\). No geometric layer ordering is required for this count; all geometric slab comparisons below are performed in the original vector host.

The fixed truncated-ray argument below proves \(\log |A|=O(\log^2(2k))\) for every \(c_1>2R\), with arbitrary changing bodies and lattices. The quotient criterion and local gadget isolate why an untruncated ray argument alone does not give that conclusion.

There is also a direct terminal-layer check. At level $T$, the offsets with $u_1\ge0$ form at least half of $\Lambda_T\cap K_T$ by central symmetry. Any two distinct corresponding host points have sum first coordinate at least $2^{T+1}c_1$, strictly above the host maximum $2^T(c_1+R)$ since $c_1>R$. This half-layer is independent, so $|A_T|\le2k$. This explains the terminal condition in the ray recurrence and is independent of nesting or inter-level overlap.

## A quotient-separation criterion

This diagnostic subsection additionally assumes a common origin-symmetric convex body \(K\) with \(K_i\subseteq K\subseteq\{|x_1|\le R\}\). The truncated-ray theorem itself needs only the common slab bound.

Fix a source line \(\ell=\mathbb Re\), and let \(h_K(\varphi)=\sup_{x\in K}\varphi(x)\) be the support function. There exists a linear functional \(\varphi\) such that
\[
 \varphi(e)=0,\qquad \varphi(c)>2h_K(\varphi) \tag{1}
\]
if and only if \(c\notin 2K+\ell\).

Indeed, \(2K+\ell\) is closed and convex. Strict separation of \(c\) from this set gives a functional annihilating \(\ell\), since otherwise its support on the subspace \(\ell\) is infinite. Its support on \(2K+\ell\) is \(2h_K(\varphi)\), giving (1). Conversely, (1) separates \(c\) from \(2K+\ell\).

When (1) holds, every sum of two source-layer points on \(c+\ell\) has \(\varphi\)-value exactly \(2^{i+1}\varphi(c)\). A point of \(A_j\) has value in
\[
 2^j[\varphi(c)-h_K(\varphi),\ \varphi(c)+h_K(\varphi)].
\]
Since \(\varphi(c)>2h_K(\varphi)\), these intervals show that the sum can belong only to layer \(i+1\): for \(j\le i\) the target interval is strictly below the sum value, and for \(j\ge i+2\) it is strictly above it. Thus the ray has a unique successor target, even though the ambient layer slabs overlap.

For arbitrary centered ray sections, this gives the separated-ray recurrence. If the next ray mesh ratio has reduced numerator \(p>1\), the sum congruence yields an independent subset of at least one quarter of the source indices, so \(N_i(\ell)\le4k\). If \(p=1\), the old ray mesh is contained in the next; old source points outside the next centered section form an independent tail, so \(N_i(\ell)\le N_{i+1}(\ell)+k\). The terminal ray has \(N_T(\ell)\le k\). Using \(T+1\le k^3\), every quotient-separated ray has \(N_i(\ell)=O(k^4)\).

## The hard directions are not one center ray

The criterion fails exactly for lines \(\ell\) with \(c\in2K+\ell\). These lines can form a continuum. For example, take
\[
 K=[-R,R]\times[-L,L],\qquad c=(5R/2,0).
\]
For every \(\ell_m=\mathbb R(1,m)\) with \(|m|\le4L/R\), put \(v=(R/2,mR/2)\) and \(u=c-v=(2R,-mR/2)\). Then \(u\in2K\) and \(v\in\ell_m\), so \(c=u+v\in2K+\ell_m\). Increasing \(L\) makes the hard directions occupy an arbitrarily wide angular range. They cannot be charged to a single exceptional direction using this separation criterion alone.

## An exact local collapse on a hard ray

The hard set is not merely a failure of the projection argument. A nested, genuinely changing two-dimensional body model can have a source ray whose induced conflict graph has independence number at most \(2\), with all edges realized in the two different target layers.

Let \(N\ge2\), \(\delta>0\), \(R=N\delta\), and \(c=(2R+\delta,0)\), so \(2R<c_1\le3R\). For finitely many consecutive levels containing \(i,i+1,i+2\), choose nested rectangles
\[
 K_j=[-R,R]\times[-L_j,L_j],\qquad L_{j+1}<L_j,
\]
with \(L_j>0\). Take diagonal full lattices \(\Lambda_j=\delta_j\mathbb Z\times\eta_j\mathbb Z\), where each \(\eta_j>0\) and the specified first-coordinate meshes are
\[
 \delta_i=\delta,\qquad \delta_{i+1}=2\delta,\qquad \delta_{i+2}=\delta.
\]
The second-coordinate meshes are immaterial, since all offsets below have second coordinate zero. On the positive \(x\)-ray, the source vertices at level \(i\) are
\[
 x_m=2^i(c+(m\delta,0)),\qquad 1\le m\le N.
\]
For distinct \(m,m'\), put \(s=m+m'\), so \(3\le s\le2N-1\).

- If \(s\equiv0\pmod4\), the next-layer offset \((s\delta/2,0)\) lies in \(\Lambda_{i+1}\cap K_{i+1}\): it is a multiple of \(2\delta\) and its first coordinate is at most \(N\delta=R\). Hence \(x_m+x_{m'}\in A_{i+1}\).
- If \(s\equiv2\pmod4\), write \(s=4a+2\). The \(i+2\) target offset is
  \[
    -c/2+(s\delta/4,0)=((a-N)\delta,0).
  \]
  This belongs to \(\Lambda_{i+2}\cap K_{i+2}\), because \(0\le a\le(N-1)/2\), so \(|a-N|\le N\).

Thus every same-parity pair of source indices is an edge, witnessed in \(A_{i+1}\) or \(A_{i+2}\). The induced graph on this ray has \(\alpha\le2\), despite \(N\) being arbitrary. This direction is hard: \(c\in2K+\mathbb R(1,0)\).

This local gadget does not contradict the fixed truncated-ray theorem below: it uses the positive \(x\)-ray, while the theorem selects a long truncated segment in the opposite orientation, where all pair sums have the unique successor \(i+1\). It is not a full-host upper construction.

## Fixed truncated rays: arbitrary changing bodies

In fact, no quotient separation or nesting is needed for a uniform ray cap. For a line \(\ell=\mathbb Re\), orient \(e\) so \(e_1\le0\); this does not change the number of positive lattice points on the line, since \(K_i\) and \(\Lambda_i\) are symmetric. If \(e_1<0\), define the same cutoff at every level by
\[
 H_\ell=\frac{c_1-R}{4|e_1|};
\]
if \(e_1=0\), set \(H_\ell=\infty\). Write
\[
 \Lambda_i\cap\ell=\delta_i\mathbb Ze,\quad
 K_i\cap\ell=[-\rho_i e,\rho_i e],\quad
 N_i=\lfloor\rho_i/\delta_i\rfloor,\quad
 q_i=\left\lfloor\frac{\min(\rho_i,H_\ell)}{\delta_i}\right\rfloor,
\]
with \(N_i=q_i=0\) if the lattice does not meet the line nontrivially.

For \(e_1<0\), \(\rho_i|e_1|\le R\), so
\[
 H_\ell\ge\frac{c_1-R}{4R}\rho_i>\frac{\rho_i}{4},
 \qquad q_i\ge\lfloor N_i/4\rfloor\ge N_i/4-1. \tag{2}
\]
For \(e_1=0\), \(q_i=N_i\), so the last inequality also holds.

Consider distinct source points with offsets \(m\delta_i e,m'\delta_i e\), where \(1\le m,m'\le q_i\). Their sum has first coordinate
\[
 2^i\bigl(2c_1-(m+m')\delta_i|e_1|\bigr).
\]
For \(e_1<0\), the subtracted term is at most
\(2H_\ell|e_1|=(c_1-R)/2\). Therefore the sum coordinate is at least
\[
 2^i\frac{3c_1+R}{2}>2^i(c_1+R).
\]
For \(e_1=0\), it equals \(2^{i+1}c_1>2^i(c_1+R)\). In either case it is at most \(2^{i+1}c_1\), which is strictly less than \(2^{i+2}(c_1-R)\) because \(c_1>2R\).

Every layer \(A_j\) lies in the first-coordinate slab
\[
 I_j=2^j[c_1-R,c_1+R].
\]
The preceding strict inequalities put each distinct-pair sum strictly above the upper endpoint of \(I_i\) and strictly below the lower endpoint of \(I_{i+2}\). Since \(c_1-R>0\), all earlier slabs lie below \(I_i\) and all later slabs lie above \(I_{i+2}\). Thus the only possible witness layer for a pair from this truncated ray is \(i+1\), regardless of the shapes \(K_j\), their nesting, or their ray radii.

The normalized midpoint offset \((m+m')\delta_i e/2\) is still on the same positive ray and at distance at most \(H_\ell\), so the cutoff is compatible across levels. If the next ray lattice is absent or its mesh ratio \(\delta_{i+1}/\delta_i\) is irrational, no positive pair midpoint can lie in it; hence \(q_i\le k\). Otherwise write the ratio as \(p/q\) in lowest terms. A midpoint is in the next ray lattice only if
\[
  2p\mid q(m+m'),\qquad\text{equivalently}\qquad m+m'\equiv0\pmod t,
  \quad t=\frac{2p}{\gcd(q,2p)}.
\]
If \(p>1\), then \(t\ge3\): for odd \(q\), \(t=2p\ge4\); for even \(q\), coprimality makes \(p\ge3\) odd and \(t=p\). In the residue graph on \(\mathbb Z/t\mathbb Z\), each non-self-inverse residue class is paired only with its negative, while each self-inverse class is a clique. Choose the larger occupied class in each opposite pair and at most one point from each self-inverse class. Let \(v\) be the number of indices in the occupied self-inverse classes, and let \(s\) be the number of such classes. If \(s=0\), then \(v=0\). If \(t\) is odd and \(s=1\), \(v\le\lceil N/3\rceil\le N/2+2s\); if \(t\) is even (so \(t\ge4\)), then \(v\le s\lceil N/4\rceil\le N/2+2s\), where \(N=q_i\). The chosen set therefore has size at least \((N-v)/2+s\ge N/4\), so \(q_i\le4k\). If \(p=1\), then \(\delta_i=q\delta_{i+1}\) and the old ray mesh is contained in the next. Old truncated points inside \(K_{i+1}\) are among the next truncated points; those outside form an independent tail, since pairwise midpoints stay beyond that centered section. Thus \(q_i\le q_{i+1}+k\). The terminal truncated ray has \(q_T\le k\). Backward iteration and \(T+1\le k^3\) give \(q_i=O(k^4)\); by (2),
\[
 N_i\le4(q_i+1)=O(k^4) \quad\hbox{for every layer and line}. \tag{3}
\]

### Dimension-free transfer

The ray cap (3) gives the same lattice packing consequence in each \(K_i\): every nonzero vector of \(\Lambda_i\) has \(K_i\)-gauge greater than \(\mu=(C_0k^4+1)^{-1}\), for an absolute \(C_0\). In an affine \(r\)-flat, a \(\mu/2\)-scaled copy of \(K_i\) around each point is disjoint; translating one point to zero places all centers in \(2K_i\). Hence any subset of \(\Lambda_i\cap K_i\) in that affine flat has size at most \((C_1k^4)^r\).

For \(B=A_j\), every pair sum from \(B\) lies in the slab \(I_{j+1}\). The inequalities \(4(c_1-R)>c_1+R\) (which follow from \(c_1>2R\)) show that this slab can intersect only \(I_j,I_{j+1},I_{j+2}\). Thus all edge witnesses from the induced conflict graph lie among \(A_j,A_{j+1},A_{j+2}\), with at most \(3n\) possible values even if layers overlap. Put \(n=|A|\), and choose a largest layer \(B=A_j\) of size \(b\). Since \(n\le\sum_i|A_i|\le (T+1)b\le k^3b\), we have \(b\ge n/k^3\). If \(n>Ck^4\) for a sufficiently large absolute \(C\), then \(b>2k\). Turán and Cauchy-Schwarz give
\[
 E_+(B)\gg \frac{b^4}{k^2n}\gg\frac{b^3}{k^5},
\]
because the graph has independence number at most \(k\), at least \(b^2/(4k)\) edges, and at most \(3n\) witness sums; also \(n\le k^3b\). To apply additive structure theorems without mixing the affine layer offset into the group operation, pull \(B\) back by the bijection
\[
  2^j(c+x)\longmapsto x,\qquad x\in B_j:=\Lambda_j\cap K_j.
\]
This affine rescaling preserves all equalities between pair sums, so the pullback has the same additive energy. Transport the induced graph \(G_A[B]\) to \(B_j\); its independence number remains at most \(k\). BSG gives a subset \(U\subseteq B_j\) with \(|U|\ge b/k^{O(1)}\) and \(|U+U|\le k^{O(1)}|U|\). Apply the unconditional weak PFR theorem over \(\mathbb Z^d\) in a lattice basis: [Gowers--Green--Manners--Tao, Theorem 1.3](https://arxiv.org/html/2311.05762) gives \(U'\subseteq U\) with \(|U'|\ge n/k^{O(1)}\) and affine dimension \(r=O(\log(2k))\). The lattice-basis map is an invertible real-linear map, so the image of \(U'\) in \(B\) has the same affine dimension. Packing in that actual affine span using (3) gives \(|U'|\le(C_2k^4)^r\), hence \(\log n=O(\log^2(2k))\). The case \(n\le Ck^4\) is immediate.

Consequently, for any common center with \(c_1>2R\), the bound holds for arbitrary centered symmetric convex bodies individually contained in the common slab and arbitrary full lattices; neither a common outer body, nesting, nor a quotient-separation condition is needed. In particular it covers both overlapping slabs \(2R<c_1\le3R\) and the separated regime. The local positive-ray gadget above remains valid but cannot defeat the fixed opposite-orientation truncation.
