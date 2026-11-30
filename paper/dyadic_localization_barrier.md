# Localization barriers in the Ruzsa tower

A single family of positive-integer hosts at Ruzsa's scale obstructs
both the [low-common-energy cut](energy_cut_independence.md) and the
[single-core localization target](adaptive_witness_packing.md#4-a-quantitative-target-for-localization).
It has doubling of order \(n\), but no low-energy balanced cut
unless a boundary of size \(n^{1-o(1)}\) is removed. Moreover, every
subset of size \(n^{1-o(1)}\) and doubling \(n^{o(1)}\) loses
\(n^{2-o(1)}\) ordered conflicts to witnesses outside itself.
These claims are obstructions to particular reductions, not bounds
for unrestricted hosts. Section 5 gives a different sufficient
condition, in terms of short coordinate ranges rather than retaining
witnesses in one small-doubling subset.

## 1. The family

Take a large even \(d\), \(R=2^{d/2}\), \(r=R^2\), and
\(c=(8R,\ldots,8R)\). In \(\mathbb Z^d\) let
\[
 B_s=\{x\in\mathbb Z^d:\|x\|_2^2\le s\},\qquad
 A_i=2^i\cdot(c+B_{r-i})\ (0\le i\le r),\qquad
 A=\bigcup_{i=0}^r A_i .
\]
Here \(q\cdot P=\{qx:x\in P\}\) denotes scalar dilation. This is
the nested-ball construction of [Ruzsa](https://doi.org/10.1007/s11139-005-0826-4).
The first-coordinate bands \([7R2^i,9R2^i]\) are disjoint.
Distinct normalized points in the same layer and congruent modulo
\(2\mathbb Z^d\) have integral midpoint with squared norm at most
\(r-i-1\) after subtracting \(c\), by the parallelogram identity.
Their sum thus belongs to the next layer. There are \(2^d\)
parity classes, and the last layer is a singleton.

Write \(n=|A|\) and \(k=M(A)\). We have
\[
 (1/2-o(1))d^2\le\log_2 n\le (1/2+o(1))d^2,\qquad
 r+1\le k\le (r+1)2^d .
 \tag{1}
\]
For size, compare \(B_r\) with its inscribed box of half-width
\(\lfloor R/\sqrt d\rfloor\) and its enclosing box of half-width
\(R\). For the lower bound on \(k\), choose an element maximizing
the first coordinate in each layer. The sum with a representative
from a lower layer exceeds the first-coordinate maximum in the
higher layer \(j\), and is below the next band because
\((3/2)9R<2(7R)\). It is therefore not in \(A\).

All claims transfer to positive integers: choose an integer linear
form with positive coefficients that is injective on \(A\cup(A+A)\).
Such a form exists by avoidance of finitely many rational
hyperplanes. It preserves all conflicts, doubles, sumset
cardinalities and common energies used below.

## 2. Large cuts and the price of a separator

For \(X,Y\subseteq A\), let \(E(X,Y)\) count the ordered
equalities \(x+y=x'+y'\) with \(x,x'\in X\) and \(y,y'\in Y\).
Suppose \(X,Y,Z\) partition \(A\) with
\(u=\min(|X|,|Y|)>0\) and \(|Z|\le u/(2(r+1))\). Then
\[
 E(X,Y)\ \ge\
 \frac{u^4}{256\,(r+1)^4\,6^d\,n}\ \ge\ \frac{u^4}{256\, k^7 n}.
 \tag{2}
\]
In fact, put \(m=u/(r+1)\). Some layer has at least \(m\)
elements of \(X\), and some layer has at least \(m\) of \(Y\).
All layers between them have size at least \(m\) by monotonicity
of layer sizes, so each has at least \(m/2\) elements outside \(Z\).
If one layer has at least \(m/4\) of both sides, use that layer.
Otherwise, along the interval the side with at least \(m/4\)
must change between two consecutive layers. Thus in either case
there are \(i,j\) with \(|i-j|\le1\) and
\(|X\cap A_i|,|Y\cap A_j|\ge m/4\).

After translating and dividing by the smaller scalar dilation, the
mixed sumset of these two slices is contained in the radius-\(3R\)
ball of the lattice. This ball has at most \(6^d|B_r|\) points:
in each occupied class modulo \(6\mathbb Z^d\), subtract a fixed
representative and divide by \(6\) to inject into \(B_r\).
Cauchy–Schwarz proves the first inequality in (2); use
\(r=2^d\) and \(6^d\le r^3\) for the second. In particular, if
\(Z\) is empty, no cut with both sides of size at least \(m_0\)
can meet the \(m_0^4/(C k^{12}n)\) threshold of the cut lemma
for all large \(d\).

There is nonetheless a separator of size \(O(d^2 n/2^d)\).
To see this, first note that the first \(\lfloor r/(4d)\rfloor+1\)
layers each have at least half as many points as \(A_0\) for large
\(d\). Unit lattice cubes bound a radius-\(s\) lattice ball between
the Euclidean volumes of the radius-\(s-\sqrt d/2\) and
radius-\(s+\sqrt d/2\) balls. For these layers, \(s\ge
R(1-1/(4d))\) and \(\sqrt d/(2R)\le1/(16d)\), so the resulting
volume ratio is at least \((1-1/(2d))^d\ge1/2\).
Thus even the largest layer has at most \(8dn/r\) points.

Let \(i\) be the first index for which the union \(X\) of layers
through \(i\) has size at least \(n/2\). Take \(Y\) to be the
union from \(i+\ell\) onward, where \(\ell=d/2+4\).
The unused layers \(Z\) have at most \(8d\ell n/r\) points
and both sides have size at least \(n/3\) for large \(d\).
Every mixed sum is unique. Sums using an upper layer \(j\)
lie in first-coordinate bands \([7R2^j,(27/2)R2^j]\),
disjoint for different \(j\). For fixed \(j\), a collision would
require a difference of two lower vertices to lie in
\(2^j\mathbb Z^d\). Every coordinate of this difference has
absolute value less than \(9R2^i<2^j\), forcing equality.
Consequently \(E(X,Y)=|X||Y|\), and \(|A+A|\ge n^2/9\).
By (2), making such a low-energy cut between sides of size
\(\gg n\) requires deleting \(\Omega(n/2^d)\) vertices.
The constructed separator is within a polynomial factor in \(d\)
of this lower bound.

## 3. Nearly complete restrictions of a sumset in a box

Suppose \(P\subset[-R,R]^d\cap\mathbb Z^d\) has \(p\) points,
and \(W\) contains the sums of all but at most \(p^2/32\)
ordered pairs in \(P^2\). If \(b\ge1\) and \(2^b>2R\), then
\[
 \frac{|W|}{p}\ \ge\ \frac{1}{\sqrt{2}}\,(3p/4)^{1/(6b)} .
 \tag{3}
\]
Discard points with more than \(p/8\) missing partners.
The remaining \(P'\) has size \(p'\ge3p/4\).
For each difference \(x-y\) of elements of \(P'\), there are
at least \(3p/4\) choices of \(v\in P\) with \(x+v,y+v\in W\).
They give distinct representations of \(x-y\) as a difference
of two elements of \(W\). Summing over the differences gives
\[
 K'=\frac{|P'-P'|}{p'}\le 2(|W|/p)^2 .
\]
For any nonempty finite lattice set \(U\), put \(K_U=|U-U|/|U|\).
[Plünnecke's inequality in Petridis's form](https://arxiv.org/abs/1101.3507)
gives a nonempty \(F\subseteq-U\) with
\(|F+U|\le K_U|F|\) and \(|F+U+U|\le K_U^2|F|\).
The triangle inequality with intermediate set \(-F\) gives
\[
 |U-2\cdot U|\le |U-(U+U)|\le K_U^3 |F|\le K_U^3 |U|.
\]
The same bound holds at every common dyadic dilation. Apply
the triangle inequality along \(U,2\cdot U,\ldots,2^b\cdot U\):
\[
 |U-2^b\cdot U|\le K_U^{3b}|U|.
 \tag{*}
\]
Now use \(U=P'\). If \(2^b>2R\), the difference set in (*)
has size \((p')^2\).
The two inputs in this difference are uniquely determined:
equality of differences would give a vector of coordinate
sizes at most \(2R\) divisible by \(2^b\). This proves (3).

## 4. Large low-doubling subsets omit many conflicted pairs

For \(D\subseteq A\), write
\[
 e_{\rm out}(D)=|\{(x,y)\in D^2:x\ne y,\ x+y\in A\setminus D\}|.
\]
Fix \(0<\epsilon\le1/2\), put \(\eta=\epsilon/4096\), and take
\(d\) sufficiently large in terms of \(\epsilon\). Then
\[
 |D|\ge n^{1-\eta},\quad e_{\rm out}(D)\le n^{2-\epsilon}
 \quad\Longrightarrow\quad |D+D|\ge n^{\eta}|D|.
 \tag{4}
\]

Choose \(i\) maximizing \(|D\cap A_i|\). Write \(s_j=|D\cap
A_{i+j}|\), put \(T=\lfloor\epsilon d/16\rfloor\), and start with
\(s_0\ge |D|/(r+1)\). For \(j<T\), take the largest parity class
\(P_j\) in the normalized slice \(2^{-(i+j)}\cdot(D\cap A_{i+j})-c\).
It has size \(p_j\ge s_j/2^d\). We prove successively
\[
 s_{j+1}\ \ge\ 2^{-d+d/32}s_j .
 \tag{5}
\]
At each step the weaker induction estimate \(s_j\ge 2^{-dj}s_0\)
already gives \(p_j\ge n^{1-\epsilon/4}\), since \(j<T\),
\(\log_2 n\ge 2d^2/5\) for large \(d\), and
\(\eta\log_2 n+d(j+2)+1\le(\epsilon/4)\log_2 n\).
In particular, the current layer is not the singleton final
layer, and \(p_j^2/32\ge e_{\rm out}(D)+p_j\).

All pairs of distinct points of \(P_j\) have their actual sum
witness in the next layer of \(A\). For all but at most
\(e_{\rm out}(D)+p_j\) pairs their witness is in \(D\), with the
extra \(p_j\) allowing for the diagonal. Apply (3) to the
normalized sums of the retained pairs. With \(b=d/2+2\le d\) and
\(\log_2(3p_j/4)\ge d^2/4\), for large \(d\) it gives at least
\(2^{d/32}p_j\) sums. They inject into \(D\cap A_{i+j+1}\).
This proves (5) and allows the induction to continue to \(T\).

The bottom normalized slice of size \(s_0\) occupies at least
\(s_0(2^T/(3R))^d\) distinct residue classes modulo
\(2^T\mathbb Z^d\). Indeed \(2^T\le R\), and each class contains
at most \((1+2R/2^T)^d\) representatives in the box.
Add one element from each class to the entire upper slice,
which is a multiple of \(2^T\) after dividing by \(2^i\).
These translates are disjoint by residues. By (5),
\[
 \frac{|D+D|}{|D|}
 \ge \frac{s_0s_T\,2^{dT}}{|D|(3R)^d}
 \ge \frac{|D|\,2^{dT/32}}{(r+1)^2(3R)^d}
 \ge n^{-\eta}2^{dT/32-O(d\log(2d))}.
\]
The last inequality uses the inscribed box bound on \(n\) from
Section 1. Now \(T\ge\epsilon d/32\) and \(\log_2 n\le d^2\)
for large \(d\). The right-hand side is at least \(n^\eta\),
as required.

In particular, if \(|D|=n^{1-o(1)}\) and
\(|D+D|/|D|=n^{o(1)}\) along this family, then for every fixed
\(\epsilon>0\) there are more than \(n^{2-\epsilon}\)
ordered external conflicts once \(d\) is large. The maximum
external-conflict degree is then \(n^{1-o(1)}\). By (1)
this disproves the simultaneous bounds in the single-core
localization target for every fixed exponent \(a<2\).
Unlike a small-doubling core, a multiscale model must retain
the inter-layer witnesses. The result does not rule out
a localization theorem with costs \(\exp(O((\log k)^a))\)
for \(a\ge2\), or a decomposition that carries the boundary
witnesses explicitly.

## 5. Compact cores without witness closure

The dilation estimate (*) also gives a sufficient condition
at Ruzsa's scale that never requires throwing away a witness.
Take a finite host \(A\) of size \(n\) with
\(k=\max(2,M(A))\). Suppose \(S\subseteq A\) has size \(s\ge2k\)
and admits an injective map \(\phi\) into
\(\prod_{i=1}^d[-R_i,R_i]\cap\mathbb Z^d\) that preserves
equalities \(x+y=x'+y'\) with all endpoints in \(S\) and
common sum in \(A\). No condition is imposed on the images
of witnesses outside \(S\).
Let \(v=|(S\mathbin{\hat+}S)\cap A|\) and
\(\Lambda=\log(2+k^2v/s)\). For each integer \(b\ge1\),
\[
 \log s\le
 \sum_i\log\!\left(1+\left\lfloor 2R_i/2^b\right\rfloor\right)
       +O((b+1)\Lambda).
 \tag{6}
\]

Turán's theorem gives at least \(s^2/(2k)\) ordered conflict
pairs in \(S\). Their image sums take at most \(v\) values.
By Cauchy–Schwarz, the additive energy of \(\phi(S)\) is at
least \(s^4/(4k^2v)\).
The polynomial [Balog–Szemerédi–Gowers theorem](https://arxiv.org/abs/2308.10245)
therefore gives \(U\subseteq\phi(S)\) with
\(|U|\ge s\exp(-O(\Lambda))\) and \(K_U\le\exp(O(\Lambda))\).
If \(U\) occupies \(a_b\) residue classes modulo \(2^b\mathbb Z^d\),
the difference set \(U-2^b\cdot U\) contains \(a_b\) disjoint
translates of \(-2^b\cdot U\), one per residue. By (*),
\(a_b\le K_U^{3b}\). Each residue class has at most
\(\prod_i(1+\lfloor 2R_i/2^b\rfloor)\) points in the model box.
This proves (6).

In particular, if \(s\ge n/k^C\) and all \(R_i\le k^C\)
for fixed \(C\), take \(2^b>2\max_i R_i\).
Then \(\Lambda=O_C(\log(2k))\) since \(v\le n\), so
\(\log n=O_C((\log(2k))^2)\). This criterion allows any
dimension and keeps all ambient conflicts. The missing input is
a suitably large model with short side lengths. Modeling a long
progression by its digits without restrictions is not enough:
carries can erase the four-term equalities needed in (6).
More generally, if one witness can give at most \(H\) distinct
image sums over its representations, the same proof with \(Hv\)
in place of \(v\) charges \(\log H\) for this ambiguity.
For near-dense digit images, the
[product energy obstruction](radix_energy_obstruction.md)
shows that using only the active sums, or even using the full
image energy, still incurs an exponential loss in the number
of digits. This leaves open models that keep the carry
relations across scales rather than flattening all digits.
