# Arbitrary-lattice separated tower: ray packing and dimension-free transfer

This note verifies a restricted upper-side statement for the separated tower model. It permits arbitrary full lattices and arbitrary centered convex bodies, but is not a statement about unrestricted positive-integer hosts.

## Theorem

Let $K_i\subset\mathbb R^d$ be compact, full-dimensional, convex, origin-symmetric bodies contained in the slab $\{|x_1|\le R\}$, and let $\Lambda_i$ be arbitrary full lattices. Let $c\in\mathbb R^d$ satisfy $c_1>8R$, and set
\[
 B_i=\Lambda_i\cap K_i,\qquad A_i=2^i(c+B_i),\qquad A=\bigcup_{i=0}^T A_i.
\]
Interpret $A$ first as a finite vector host, with an edge between distinct $x,y\in A$ when $x+y\in A$; write $k=\alpha(G_A)\ge2$. Equivalently, take a finite order-preserving Freiman-2 projection of this model to positive integers. To see existence, let $H=\langle A\rangle_{\mathbb Z}$ and choose a $\mathbb{Z}$-basis $h_1,\dots,h_s$ for the finitely generated torsion-free group $H$. Homomorphisms $H\to\mathbb R$ are parametrized by their $s$ values on this basis. The original first-coordinate map is a point in this parameter space satisfying finitely many strict inequalities: positivity of every host point and all strict layer-order comparisons used in the proof. Those inequalities continue to hold on an open neighborhood. The finitely many forbidden collapses (distinct host points, distinct pair sums, and a pair sum versus a host point when these were unequal originally) are proper hyperplanes. Choose a rational parameter point in the open neighborhood outside their union and clear denominators. All original equalities are preserved by the homomorphism, no forbidden new equalities arise, and the image is a positive-integer host with the same conflict graph and layer ordering.

Then, with no lower bound on $d$ and no long-line assumption,
\[
 \log |A|=O(\log^2(2k)).
\]
The proof uses neither nestedness nor simultaneous diagonalizability of the lattices, no midpoint-closure hypothesis, and no initial long-ray hypothesis.

## Proof

Each layer lies in the first-coordinate interval
\[
 I_i=[2^i(c_1-R),\,2^i(c_1+R)].
\]
These intervals are disjoint and strictly ordered, since $c_1>8R>3R$.

First, $T+1\le k$. In each layer choose $z_i\in A_i$ with maximal first coordinate $\beta_i$. For $i<j$, the first coordinate of $z_i+z_j$ is greater than $\beta_j$, since $z_i$ has positive first coordinate. It is therefore above all layers through $j$. Also
\[
 (z_i+z_j)_1\le \tfrac32 2^j(c_1+R)<2^{j+1}(c_1-R),
\]
where the last inequality follows from $c_1>7R$. Thus this sum lies below all later layers. The $z_i$ form an independent set. The entire terminal layer $A_T$ is independent as well, because every same-layer pair sum has first coordinate at least $2^{T+1}(c_1-R)>2^T(c_1+R)$. In particular, every positive ray in the terminal layer contains at most $k$ points.

For a line $\ell$ through the origin and a level $i$, let $N_i(\ell)$ be the number of positive points in $\Lambda_i\cap K_i\cap\ell$. If $\Lambda_i\cap\ell\ne\{0\}$, its intersection with $\ell$ is a one-dimensional lattice $\delta_i\mathbb Z u$, for a fixed unit direction $u$ and mesh $\delta_i>0$; the positive points in $K_i$ are exactly the consecutive indices $1,\ldots,N_i(\ell)$. By layer separation, a sum of two elements of $A_i$ can only be in layer $i+1$. For two points on $\ell$ with positive indices $m,m'$, membership of their sum in $A_{i+1}$ requires
\[
 \frac{m+m'}2\delta_i u\in \Lambda_{i+1}\cap K_{i+1}.
 \tag{1}
\]

Fix $i<T$ and a line with $N_i=N_i(\ell)>0$. If $\Lambda_{i+1}\cap\ell=\{0\}$, or if its mesh ratio $\delta_{i+1}/\delta_i$ is irrational, (1) is impossible for positive $m,m'$, so all these $N_i$ points are independent and $N_i\le k$.

Otherwise write the ratio in lowest terms as $p/q>0$. Equation (1) implies
\[
 m+m'\equiv0\pmod t,\qquad t=\frac{2p}{\gcd(q,2p)}.
 \tag{2}
\]
If $p>1$, then $t\ge3$: if $q$ is odd, $t=2p\ge4$; if $q$ is even, coprimality forces odd $p\ge3$, and $t=p\ge3$. The graph on $\{1,\ldots,N_i\}$ whose edges satisfy (2) has an independent set of size at least $N_i/4$. Indeed, pair each non-self-inverse residue class $r$ with $-r$, choose the larger class from each pair, and choose at most one index from each self-inverse class (residue $0$, and residue $t/2$ when $t$ is even). For odd $t$, there is at most one self-inverse class; for even $t\ge4$, there are two. If there are $s$ occupied self-inverse classes of total size $v$, the chosen set has size at least $(N_i-v)/2+s$. If $t$ is odd, $s\le1$ and $v\le\lceil N_i/3\rceil\le N_i/2+2s$; if $t$ is even, $t\ge4$, $s\le2$ and $v\le2\lceil N_i/4\rceil\le N_i/2+2s$. Hence this size is at least $N_i/4$ (and for $s=0$ the same conclusion is immediate). The selected set is independent by (2), so $N_i\le4k$.

It remains to consider $p=1$. Then $\delta_i=q\delta_{i+1}$, so the old ray lattice is contained in the next ray lattice. Among the $N_i$ source points, let $M_i$ count those which also lie in $K_{i+1}$. They are positive points of $\Lambda_{i+1}\cap K_{i+1}\cap\ell$, hence $M_i\le N_{i+1}(\ell)$. The remaining source points lie outside the centered convex section $K_{i+1}\cap\ell$, all on its positive tail. Any two such tail points have midpoint still beyond that section, so by (1) they have no witness in layer $i+1$; layer separation excludes every other layer. They form an independent set. Therefore
\[
 N_i(\ell)\le N_{i+1}(\ell)+k.
 \tag{3}
\]
The $p>1$ estimate is $N_i\le4k$, while in the $p=1$ case (3) applies. Together with the terminal bound $N_T\le k$ and $T+1\le k$, backward induction gives
\[
 N_i(\ell)\le 4k(T+1)\le4k^2
 \qquad(0\le i\le T,\ \ell\ni0).
 \tag{4}
\]

Here is the needed lattice-point packing consequence, with no assumption on lattice orientation. If every line contains at most $N$ positive points of $\Lambda\cap K$, then $\Lambda\cap (K/(N+1))$ has no nonzero point: a nonzero lattice vector there has a primitive lattice generator $u$ on its ray, and $u,2u,\ldots,(N+1)u\in K$, contradicting the ray bound. Thus the translates
\[
 x+\frac{1}{2(N+1)}K,\qquad x\in\Lambda\cap K,
\]
are pairwise disjoint up to boundaries. They all lie in $(1+1/(2(N+1)))K$, since $K$ is convex and symmetric. Comparing volumes yields
\[
 |\Lambda\cap K|\le(2N+3)^d.
 \tag{5}
\]
Apply (5) to (4): every layer has at most $(8k^2+3)^d$ points. This by itself depends on the ambient dimension. The following additive-structure argument eliminates that dependence.

## Dimension-free finish by weak PFR

Write $b_i=|A_i|$, so $n=|A|=\sum_i b_i$. If $n\le2k^2$, then $\log n=O(\log(2k))$ and we are done. Otherwise choose a largest layer $B=A_j$, of size $b\ge n/(T+1)\ge n/k>2k$. The terminal layer is independent, so $j<T$.

For the additive arguments, identify the chosen layer $A_j$ with $B_j=\Lambda_j\cap K_j$ by the bijection $2^j(c+x)\mapsto x$. This affine rescaling preserves equal-sum counts and sumset cardinalities; from here through (10), write $B,U,U'$ for the corresponding pulled-back sets in $B_j$. Let $G_B$ be the conflict graph induced on $A_j$, transported by this bijection to $B_j$. Its independence number is at most $k$. Tur\'an's theorem applied to its complement gives
\[
 |E(G_B)|\ge \frac{b(b-k)}{2k}\ge\frac{b^2}{4k}.
 \tag{6}
\]
Every edge has its distinct-summand witness in $A_{j+1}$, by layer separation. In pulled-back coordinates, a pair sum $x+y$ corresponds to the actual sum $2^{j+1}c+2^j(x+y)$, so the number of distinct sums represented by edges is at most $|A_{j+1}|\le n$. Let $m_w$ count unordered distinct edges with pulled-back sum $w$, and let $r_B(w)$ count ordered pairs in $B^2$ (including the diagonal) with sum $w$. Then $r_B(w)\ge2m_w$, so Cauchy-Schwarz and (6) yield
\[
 E_+(B):=\sum_w r_B(w)^2
 \ge4\sum_w m_w^2
 \ge\frac{4|E(G_B)|^2}{n}
 \ge\frac{b^4}{4k^2n}
 \ge\frac{b^3}{4k^3},
 \tag{7}
\]
where the final inequality uses $n\le kb$.

Balog-Szemer\'edi-Gowers applied to (7) supplies $U\subseteq B$ with
\[
 |U|\ge b/k^{O(1)}\ge n/k^{O(1)},\qquad |U+U|\le k^{O(1)}|U|.
 \tag{8}
\]
Put $K_0=\max(2,|U+U|/|U|)$, so $K_0\le k^{O(1)}$. Use a lattice basis to identify $\Lambda_j$ additively with $\mathbb Z^d$. The weak PFR theorem of Green--Manners--Tao, Theorem 1.3 of [*On a conjecture of Marton*](https://arxiv.org/html/2311.05762), gives from (8) a subset $U'\subseteq U$ with
\[
 |U'|\ge k^{-O(1)}|U|\ge n/k^{O(1)},\qquad r:=\dim_{\mathbb R} U'=O(\log k).
 \tag{9}
\]
More explicitly, their Theorem 1.3 states that one may take $|U'|\ge K_0^{-110}|U|$ and $\dim_{\mathbb R}U'\le(40/\log 2)\log K_0$ (the constants are traced in its footnote). These are unconditional consequences of their proved characteristic-two Marton theorem. Since $K_0\le k^{O(1)}$, they imply (9) with absolute implicit constants.

It remains to use the ray spacing in the actual affine span. Put $N=4k^2$. By (4), no nonzero lattice vector lies in $K_j/(N+1)$: otherwise its primitive generator and its first $N+1$ multiples would contradict the ray bound. Thus every nonzero vector of $\Lambda_j$ has gauge norm in $K_j$ strictly greater than $\mu=1/(N+1)$. Let $x_0\in U'$ and let $V$ be the $r$-dimensional direction space of its affine span. Then $U'-x_0\subseteq 2K_j\cap V$. The translates
\[
 (u-x_0)+\frac{\mu}{2}(K_j\cap V),\qquad u\in U',
\]
are disjoint, since the difference of two distinct centers is a nonzero vector of $\Lambda_j$ whose gauge is $>\mu$. They lie in $(2+\mu/2)(K_j\cap V)$. Comparing $r$-dimensional volumes (with the $r=0$ case immediate) gives
\[
 |U'|\le\left(1+\frac4\mu\right)^r\le(18k^2)^r.
 \tag{10}
\]
Combining (9)--(10),
\[
 \log n-O(\log k)\le O(\log k)\log(18k^2)=O(\log^2(2k)),
\]
which proves the claimed dimension-free bound for this tower family. $\square$

## Scope and limitations

The ray recurrence is orientation-free and uses only the exact next-layer midpoint condition; it does not assume any relation between consecutive lattices. The packing step is essential: a ray bound alone does not bound the number of rays, but the absence of nonzero lattice points in $K/(N+1)$ gives disjoint convex translates and hence the volume estimate.

This theorem is only for the separated finite tower model with a common center and common slab bound. It does not cover arbitrary hosts or arbitrary external witnesses. A positive-integer realization must preserve the finite sum-conflict graph and the strict layer-order inequalities under its Freiman-2 projection.

