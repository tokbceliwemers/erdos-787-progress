# Witness escape in expanding progression cores

For \(A\) a finite subset of a torsion-free abelian group, let \(M(A)\)
be the maximum size of a subset in which no sum of distinct elements
belongs to \(A\). Take \(n=|A|\), \(k=\max(2,M(A))\), and put
\[
 a=\log(2k),\qquad b=\log\log(3k).
\]
There is an absolute \(C\) with the following property. If
\(0<\epsilon\le1/2\) and \(\log n\ge C\epsilon^{-1}ab\), put
\[
 T=\left\lfloor\frac{\epsilon\log n}{C a}\right\rfloor.
\]
There is a symmetric convex progression of rank \(O(ab)\), given by
a body \(Q\), lattice \(\Lambda\), and homomorphism \(\Psi\), with
\(\Psi\) injective on \(2^{T+1}Q\cap\Lambda\). For the nested regions
\(D_j=A\cap\Psi(2^j Q\cap\Lambda)\), there are
\(L_j\subseteq D_j\setminus D_{j-1}\) for \(0\le j\le T\) such that
\[
 (L_j\mathbin{\hat+}L_j)\cap A
 \ \subseteq\ L_{j+1},\qquad
 |(L_j\mathbin{\hat+}L_j)\cap A|\ge n^{1-\epsilon}
 \qquad(0\le j<T).
 \tag{1}
\]
In addition, the sets \((\sum_{i\in I}L_i)\cap A\), for distinct
nonempty \(I\subseteq\{0,\ldots,T\}\), are pairwise disjoint. In
particular, every cross-layer pair has a separate region for its
witnesses. These sums are read in the same lattice coordinates.

Sections 1–4 give bounds on the total number of conflicts lost when
restricting to a small-doubling core, extending
[adaptive witness packing](adaptive_witness_packing.md). Section 5
uses properization, scalar caps, and congruence classes to obtain
the layered statement (1). Neither argument yet gives an improved
unrestricted bound on \(M(A)\).

## 1. Packing above a minimum mass

Let \(D\) be a nonempty finite host. Suppose for real parameters
\(m\ge1\), \(h\ge2\) that every subset \(X\subseteq D\) of size \(>m\)
has at least \(|X|^2/h\) ordered pairs of distinct elements whose
sum belongs to \(D\). Let \(S\subseteq D\) be nonempty, contained in
an affine box model \(c+\Phi(B\cap\mathbb Z^d)\), with \(d\ge1\)
and positive integer half-widths. As in the adaptive packing proof,
write \(s=|S|\), \(V=|B\cap\mathbb Z^d|\), \(H=|D+S|\), and
\(\Delta=\log_2(4HV/s^2)\). Then
\[
 \log(s/m)\ll \big((d+1)\Delta+d^3\log(2d)\big)\log(2h).
 \tag{2}
\]
No injectivity of \(\Phi\) is required.

To check the change in the packing argument, use the same cells
and the same scale \(q=2^t\). For a convex coordinate cell \(C\),
let \(D_i=D\cap(2^i c+\Phi(2^i C\cap\mathbb Z^r))\) at the current
rank \(r\), and \(m_i=|D_i|\). All its internal conflicts have
witnesses in \(D_{i+1}\), and a fixed witness accounts for at most
one neighbor of any vertex in \(D_i\). When \(m_i>m\) this gives
\(m_i^2/h\le m_i m_{i+1}\). Thus
\[
 m_i\le \max(m,h m_{i+1}).
\]
If \(m_t=0\), then \(m_0\le m h^t\). In the wide-and-proper case,
if \(s\ge4q^r m h^t\), at least half the points of \(S\) lie in
cells with more than \(2m h^t\) such points. Each of those cells
has a witness in its \(q\)-dilate. The unchanged disjoint-translate
argument is a contradiction, giving
\(\log_2(s/m)<2+t(r+\log_2 h)\).

Neither the short-side slice nor the short-relation quotient changes
the host \(D\), so \(m,h\) do not change with rank. The estimates for
\(\Delta\) and for the cumulative loss in \(\log_2 s\) are exactly
those in adaptive packing. At rank zero \(s\le1\le m\).
These facts prove (2).

If no initial model is specified, put \(K=|D+D|/|D|\) and
\(F=1+\log(3K)\log\log(9K)\). Taking a largest slice in the same
[Freiman–Ruzsa cover](https://arxiv.org/html/2512.11217v2) and
using the same conversion of the convex progression to a box gives
\[
 \log(|D|/m)\ll F^3\log(2F)\log(2h).
 \tag{3}
\]

## 2. An estimate for omitted conflicts

Now let \(D\subseteq A\), and put \(N=|D|\). Let \(E_{\mathrm{out}}\)
be the number of ordered distinct pairs in \(D^2\) with sum in
\(A\setminus D\). Turán's theorem applied in the original host
gives at least \(|X|^2/(2k)\) ordered conflicting pairs for
any \(X\subseteq D\) of size at least \(2k\). At most
\(E_{\mathrm{out}}\) of the pairs can be missing in \(D\).
Consequently (2) and (3) apply to \(D\) with
\[
 h=4k,\qquad m=2\max\big\{k,\sqrt{k E_{\mathrm{out}}}\big\}.
 \tag{4}
\]
For example, (3) implies that, for an absolute \(C_1\), if
\(L=C_1 F^3\log(2F)\log(2k)\) and \(N>2ke^L\), then
\[
 E_{\mathrm{out}}\ge \frac{N^2}{4k}e^{-2L}.
 \tag{5}
\]
If \(K\le k^{O(1)}\) and \(N\) exceeds the stated size threshold, the
fraction of ordered pairs lost is bounded below by an inverse
quasipolynomial in \(k\). The estimate needs no uniform bound on
the degrees of the omitted-conflict graph.

## 3. Properness at a prescribed depth

Start with a symmetric convex body \(B\) in dimension \(d\), a
full-rank lattice \(\Gamma\), and a homomorphism \(\Phi:\Gamma\to G\).
For \(q\ge1\), one can change these to \(Q,\Lambda,\Psi\) of rank
at most \(d\), such that every old dilated image is contained in
the corresponding new one, \(\Psi\) is injective on \(qQ\cap\Lambda\),
and
\[
 |Q\cap\Lambda|\le \exp(O(d\log(2q)+d^2))|\Phi(B\cap\Gamma)|.
 \tag{6}
\]

To see this, if the current map is not injective on the \(q\)-dilate
of its body \(B_0\), find a primitive kernel vector \(v\in2qB_0\)
and project along \(v\) as in adaptive packing. Every lattice point
in the projected unit body lifts to \(B_0+[-v/2,v/2]\). This tube is
covered by \(O(q)\) translates of \(2B_0\). In dimension \(r\), each
translate has image size at most \(4^r|\Phi_0(B_0\cap\Gamma_0)|\),
where \(\Phi_0,\Gamma_0\) are the current map and lattice. Indeed,
within a single congruence class modulo \(4\Gamma_0\), subtract
a fixed representative and divide by four to land in \(B_0\).
Thus the image size inflates by at most \(O(q)4^r\) at this step.
Projecting also sends each lattice point in the old \(t\)-dilate
to one in the new \(t\)-dilate, with the same image in \(G\).
After at most \(d\) steps the map is injective on the required
scale, so the final unit image size equals its lattice cardinality.
Multiplying the costs gives (6). The same congruence argument at
the end gives \(|2^j Q\cap\Lambda|\le 2^{(j+1)d}|Q\cap\Lambda|\).

## 4. Scalar shells inside a proper convex progression

Suppose \(D\) of size \(N\ge2\) has an injective model in
\(Q_0\cap\Lambda\) for a symmetric convex body \(Q_0\) of dimension
\(r\), and this model preserves all conflicts witnessed in \(D\).
Write \(V_0=|Q_0\cap\Lambda|\). With the same conflict-density
hypothesis \(m,h\) as in Section 1, one has
\[
 \log(N/m)\ll r+\log(2V_0/N)\log(2h).
 \tag{7}
\]

Let \(\|\cdot\|\) have unit ball \(Q_0\). The dual unit ball has a
half-net of at most \(5^r\) linear functionals, by taking a maximal
half-separated subset and comparing the volumes of the disjoint
quarter-balls with that of the \(5/4\)-ball. For each nonzero \(x\),
some functional \(p\) in the net satisfies \(p(x)\ge\|x\|/2\).
Fix such a functional from the net, and for \(i\ge0\) count the
model vertices with \(2^{-i-1}<p(x)\le2^{-i}\); denote the count
by \(N_i\). The corresponding \(i=-1\) shell is empty. An internal
conflict in shell \(i\) is witnessed in shell \(i-1\), by linearity
of \(p\) and preservation of that equation. As in Section 1,
\(N_i\le\max(m,h N_{i-1})\). The first \(J\) shells for this \(p\)
thus contribute at most \(m h^J\) vertices.

For \(0<\theta\le1/32\) one has
\(|\theta Q_0\cap\Lambda|\le\max(1,7\theta V_0)\).
If the smaller body contains a nonzero lattice point, take an
integer multiple \(w\) of that point with \(\theta\le\|w\|<2\theta\).
The translates by \(3jw\), \(0\le j\le\lfloor(1-\theta)/(6\theta)\rfloor\),
of its lattice points are disjoint and lie in \(Q_0\). The number
of translates is at least \(1/(7\theta)\), proving the claim.
Take \(\theta=N/(32V_0)\) and \(J=\lceil\log_2(2/\theta)\rceil\).
At most \(N/2\) model points are in the contracted body, and each
point outside it is in the first \(J\) shells for at least one of
the \(5^r\) functionals. Thus \(N/2\le5^r m h^J\), proving (7).

## 5. Extracting successive escaping layers

Assume \(n\ge2k\); smaller hosts do not meet the size hypothesis in
(1) for large enough \(C\). The original conflict count and
Cauchy–Schwarz give additive energy at least \(n^3/(4k^2)\).
By the polynomial [Balog–Szemerédi–Gowers theorem](https://arxiv.org/abs/2308.10245)
and the sum–difference inequality, some \(U\subseteq A\) has
\(|U|\ge n/k^{O(1)}\) and \(|U+U|\le k^{O(1)}|U|\).
Apply the Freiman–Ruzsa cover to \(U\) and take a largest slice \(S\).
Then \(s=|S|\ge n\exp(-O(ab))\), and \(S\) lies in a translate
of a convex progression of rank \(O(ab)\) and size \(s\exp(O(ab))\).
Add a coordinate of half-width one to absorb the translate into
the homomorphism. This increases the rank by at most one and
the unit image size by at most three.

**A cap containing many vertices.** Apply (6) at depth \(q=2^{T+1}\);
call the resulting body \(Q_*\), and set \(V=|Q_*\cap\Lambda|\).
Then
\[
 \log V\le \log n+O\big(ab(T+1)+a^2b^2\big).
\]
The classical logarithmic lower bound \(k\gg\log n\) (see the
[summary in Sanders, Section 1](https://arxiv.org/pdf/1804.03356))
holds here too: the group generated by a finite set is free abelian,
and a generic integer linear form preserves its finite list of
vertex distinctions and sum relations. It follows that
\(\log\log(2V)=O(a)\).

For any nonzero \(x\in Q_*\cap\Lambda\) the lattice points
\(j x\) for \(|j|\le1/\|x\|_{Q_*}\) belong to \(Q_*\); hence
\(\|x\|_{Q_*}\ge1/V\). Partition the nonzero lifted vertices of
\(S\) into the \(O(\log(2V))\) bands \((2\rho/3,\rho]\) of this norm,
with \(\rho=(3/2)^{-i}\), \(i\ge0\). Take the largest band.
As in Section 4, a quarter-net of the dual unit ball has at
most \(9^d\) functionals and gives, for each vertex \(x\) in the
band, a functional \(p\) with
\(p(x)\ge3\|x\|_{Q_*}/4>\rho/2\). Keep the vertices using one
common \(p\) and put \(Q=\rho Q_*\). These vertices are in \(Q\)
and have \(p(x)\in(\rho/2,\rho]\).

**Congruence tags.** The largest \(\nu\) with a nonzero
\(x\in Q_*\cap 2^\nu\Lambda\) is at most \(\log_2 V\):
all multiples of \(x/2^\nu\) by integers between \(-2^\nu\)
and \(2^\nu\) belong to \(Q_*\). Keep a largest class of the
cap vertices by their exact valuation \(\nu\). In a basis for
\(\Lambda\), each \(x/2^\nu\) then has an odd coordinate. A
linear form \(\chi:\Lambda\to\mathbb Z\) with independently
uniform coefficients in \(\{0,1\}\) is odd on each such vector
with probability \(1/2\). Choose a form odd on at least half
of the remaining vertices. Put \(q_0=2^{T+1}\), and keep a
largest odd residue class \(r\) of \(\chi(x/2^\nu)\bmod q_0\),
retaining at least a \(1/q_0\) fraction of the pre-form class.

For \(0\le j\le T\), let \(L_j\) be all members of \(D_j\)
whose coordinates \(x\in2^j Q\cap\Lambda\) satisfy
\[
 p(x)>2^{j-1}\rho,\qquad x\in 2^\nu\Lambda,\qquad
 \chi(x/2^\nu)\equiv 2^j r\pmod {q_0}.
\]
This implies \(L_j\subseteq D_j\setminus D_{j-1}\) because
\(p\) is bounded above by \(2^{j-1}\rho\) on \(2^{j-1}Q\).
The selection of the cap and tags gives
\[
 \log(n/|L_0|)\le O(ab+T+1).
\]
All sums of points of \(L_j\) that belong to \(A\) satisfy the
conditions for \(L_{j+1}\), for \(j<T\). Put
\(W_j=(L_j\mathbin{\hat+}L_j)\cap A\). A fixed witness gives
at most one neighbor of any fixed vertex in \(L_j\), so
\(|L_j|\le k(|W_j|+1)\). Since \(W_j\subseteq L_{j+1}\), iteration
gives \(|W_j|\ge |L_0|/k^{j+1}-2\). Increasing \(C\) if necessary,
the hypotheses and the choice of \(T\) give
\(\log(n/|L_0|)+T\log k\le\epsilon\log n/2\);
the witness count is therefore at least \(n^{1-\epsilon}\).

For nonempty \(I\subseteq\{0,\ldots,T\}\), a sum using one point
per layer in \(I\) has coordinates in \(2^{T+1}Q\cap2^\nu\Lambda\),
since \(\sum_{i\in I}2^i<2^{T+1}\). Its tag is
\(r\sum_{i\in I}2^i\bmod q_0\). Multiplication by the odd \(r\)
is invertible, and the binary subset sums are distinct and
strictly less than \(q_0\). Injectivity on the enlarged scale
makes the same distinctions hold in \(A\), proving the
disjointness claim.

The disjointness gives a single cardinality budget for the
external witness regions of all cross-layer pairs. It does not
make the layers mutually sum-avoiding: each of those disjoint
regions can still contain actual witnesses. A useful next bound
would convert that budget into a large independent set across
many \(L_j\), rather than pay for each layer separately.

The [tagged triangle bound](tagged_witness_triangle_bound.md)
improves the one-layer contraction factor by \(\log(2k)\) and
separates bounded-order cross-layer sums with polynomial-size
tags. It also identifies a limit of using degree and clique
counts without further additive information.
