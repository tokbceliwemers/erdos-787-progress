# Random thinning of a positive Ruzsa tower: sparse charts and controlled independence

## Statement and scope

Fix a retention probability \(p\in(0,1)\). For each sufficiently large
dimension \(d\), take the guarded-grade positive integer Freiman
realization of the Ruzsa ball tower with radius parameter \(R=2^d\), and
retain each point independently with probability \(p\). Write \(n\) for
the full tower size and \(A_p\) for the random retained host. All
logarithms are natural.

For every fixed threshold
\[
\rho>\max(p,1/2),\qquad \rho<1,
\]
with probability tending to one as \(d\to\infty\), simultaneously:

1. \(|A_p|=(p+o(1))n\), and
   \[
   \log M(A_p)=\sqrt{8(\log 2)(\log n)}+O_p(\log\log n).
   \]
2. Every proper generalized arithmetic progression (GAP) \(P\) in the
   actual torsion-free ambient group of this realization (in particular,
   in the positive integer model) with
   \(|A_p\cap P|\ge\rho |P|\), rank \(s\), and volume \(|P|\le 2n\)
   satisfies
   \[
   |P|< C_{p,\rho}(s+1)\log n.
   \]
   In particular, uniformly over all possible ranks, such a chart has
   volume \(O_{p,\rho}((\log n)^2)\).

The progression assertion concerns GAPs in the fixed ambient group of the
host, including both the guarded \(\mathbb Z^{d+1}\) model and its positive
integer realization. It does not concern arbitrary re-modelings or
Freiman-isomorphic charts. The proof accounts for witnesses removed by
thinning; it does not infer monotonicity of \(M\).

## The exact positive integer tower

Let
\[
B_s=\{u\in\mathbb Z^d:\|u\|_2^2\le s\},\qquad
c=(4R+1,\ldots,4R+1),\qquad
\widetilde{\mathcal A}_i=
 \{(2^i,2^i(c+u)):u\in B_{R-i}\}\subset\mathbb Z^{d+1}
 \quad(0\le i\le R),
\]
and \(\widetilde{\mathcal A}=\bigcup_{i=0}^R\widetilde{\mathcal A}_i\).
Define
\[
Q=2^{R+1}(5R+1)+1,
\qquad \Phi_Q(g,x)=gQ^d+\sum_{j=0}^{d-1}x_jQ^j,
\qquad A=\Phi_Q(\widetilde{\mathcal A})\subset\mathbb Z_{>0}.
\]
Here \(R=2^d\), and throughout take \(d\ge2\). The first coordinate
\(2^i\) guards the grade: a sum from two different grades cannot land
in any grade of the tower.

For \(u\in B_R\), each coordinate satisfies \(|u_j|\le\sqrt R\le R\).
Thus each coordinate of \(c+u\) lies in \([3R+1,5R+1]\), and every
coordinate, including the grade coordinate, of every vector in
\(\widetilde{\mathcal A}\) lies in \([1,M_0]\), where
\(M_0=2^R(5R+1)\). The grade coordinate separates layers, and within a
layer the fiber translation and scaling are injective. Hence
\[
|\widetilde{\mathcal A}|=\sum_{s=0}^R|B_s|.
\tag{1}
\]

The map \(\Phi_Q\) is an exact positive Freiman realization for all
two-point sums used here. Its inputs have base-\(Q\) digits in
\([0,M_0]\), and the coordinate sums of any two inputs are at most
\(2M_0<Q\). Hence there are no carries in a pair sum. Uniqueness of
base-\(Q\) expansion makes \(\Phi_Q\) injective on
\(\widetilde{\mathcal A}\) and
shows that
\[
\Phi_Q(x)+\Phi_Q(y)=\Phi_Q(z),\quad
x,y,z\in\widetilde{\mathcal A}
\quad\Longleftrightarrow\quad x+y=z.
\tag{2}
\]
All coordinates are positive, so every integer host point is positive.
This verifies actual witness equalities, not just formal relations in a
quotient. In particular, \(n=|A|=|\widetilde{\mathcal A}|\), so (1) is
also the exact integer-host cardinality.

The size has \(\log n=\Theta(d^2)\). Indeed,
\[
n\le (R+1)(2\lfloor\sqrt R\rfloor+1)^d
   \le (R+1)(3\sqrt R)^d,
\]
whereas, for \(a_d=\lfloor\sqrt{R/(2d)}\rfloor\), the cube
\([-a_d,a_d]^d\) lies in \(B_{R/2}\), giving
\[
n\ge(2a_d+1)^d
 =\exp\!\left(\tfrac12(\log2)d^2-O(d\log d)\right).
\tag{3}
\]
With \(R=2^d\), (1) and (3) imply the claim.
More precisely,
\[
\log n=\tfrac12(\log2)d^2+O(d\log d).
\tag{3a}
\]

## Layer/parity clique cover, including the terminal layer

Form the graph on \(A\) in which distinct \(x,y\) are adjacent when
\(x+y\in A\). For each \(i<R\) and parity vector
\(\epsilon\in(\mathbb Z/2\mathbb Z)^d\), define
\[
C_{i,\epsilon}=\{\Phi_Q(2^i,2^i(c+u)):u\in B_{R-i},\ u\equiv\epsilon\pmod2\}.
\]
These sets cover the first \(R\) layers. If \(u\ne v\) belong to the
same parity class, then \(w=(u+v)/2\in\mathbb Z^d\) and
\(u-v\in(2\mathbb Z)^d\setminus\{0\}\), so \(\|u-v\|_2^2\ge4\).
The parallelogram identity gives
\[
\|w\|_2^2
=\frac{\|u\|_2^2+\|v\|_2^2}{2}-\frac{\|u-v\|_2^2}{4}
\le (R-i)-1.
\]
Therefore \(w\in B_{R-i-1}\), and the exact distinct-sum witness is
\[
(2^i,2^i(c+u))+(2^i,2^i(c+v))
 =(2^{i+1},2^{i+1}(c+w))\in\widetilde{\mathcal A}_{i+1}.
\tag{4}
\]
By (2), this is also an actual integer equality in \(A\). Thus each
\(C_{i,\epsilon}\) is a clique. If two points lie in different grades
\(i<j\), their first-coordinate sum is \(2^i+2^j\), not a power of two,
so there is no cross-grade edge. Within one grade, points of different
parity vectors cannot sum to a host point: their fiber sum would require
the nonintegral vector \((u+v)/2\). Hence the parity cells are exactly the
within-grade clique components, not just a cover with possible omitted
cross-cell edges.

At \(i=R\), the ball is \(B_0=\{0\}\). There is one top point
\(\Phi_Q(2^R,2^Rc)\), in the zero parity class, and it has no distinct pair
inside its class. Count it as a singleton clique. This handles the
terminal layer, where the successor argument (4) is unavailable. Hence
the full tower is covered by at most
\[
J=R2^d+1=4^d+1
\tag{5}
\]
cliques. In particular the same cover gives \(M(A)\le J\).

The guarded grade also supplies a matching independent-set certificate.
For every \(i\le R-d\) and \(\epsilon\in\{0,1\}^d\), the vector
\(\epsilon\) lies in \(B_{R-i}\). Let
\[
I=\{\Phi_Q(2^i,2^i(c+\epsilon)):
        0\le i\le R-d,\ \epsilon\in\{0,1\}^d\}.
\]
Different grades have no edges by the grade guard. In the same grade,
distinct binary vectors have a nonintegral coordinate midpoint, hence no
edge. Thus \(I\) is sum-avoiding in the full host, with
\[
|I|=(R-d+1)2^d.
\tag{6}
\]
After thinning, \(I\cap A_p\) remains sum-avoiding, and
\(|I\cap A_p|\sim\operatorname{Bin}(|I|,p)\). Therefore, with
probability at least \(1-\exp(-p|I|/8)\),
\[
M(A_p)\ge \tfrac p2(R-d+1)2^d.
\tag{7}
\]
Deleting witness points cannot destroy this lower certificate.

## Sidon extraction and the thinning bound for \(M\)

Call a subset \(S\) Sidon for distinct pair sums if all sums
\(x+y\), over unordered pairs of distinct elements of \(S\), are
distinct.

**Lemma.** Every \(m\)-element subset of a torsion-free abelian group
contains a distinct-pair-sum Sidon subset of size at least
\(m^{1/3}/5\).

**Proof.** A collision between two different unordered distinct pairs
cannot share a vertex, by cancellation. It therefore gives a four-element
configuration \(a+b=c+d\) on four distinct vertices. For an \(m\)-set
there are at most \(m^3\) such four-element forbidden sets: an ordered
triple determines the fourth element. Sample each vertex with probability
\(q=1/(4m^{2/3})\), obtaining \(R_0\). Then
\[
\mathbb E|R_0|=\tfrac14m^{1/3},\qquad
\mathbb E e(R_0)\le q^4m^3=\tfrac1{256}m^{1/3},
\]
where \(e(R_0)\) is the number of forbidden four-sets contained in
\(R_0\). Delete one point from each remaining forbidden set, greedily.
At most \(e(R_0)\) points are deleted and no new forbidden set is
created. Some outcome leaves at least
\((63/256)m^{1/3}>m^{1/3}/5\) points, proving the claim. \(\square\)

Let \(c_p=-\log(1-p)>0\), put \(C_p=\max(2,8/c_p)\), and choose
\[
t=\lceil C_p\log n\rceil.
\]
There are at most \(J n^t\) candidate Sidon \(t\)-sets lying within the
clique cover (overcounting is harmless). For any one such set \(S\),
all \(\binom t2\) pair sums are distinct actual points of \(A\), by
(4) and (2). If \(S\subseteq A_p\) is sum-avoiding in \(A_p\), every
one of these witness points must have been deleted. The probability of
that event is at most \((1-p)^{\binom t2}\); if a witness is itself in
\(S\), the event is impossible, which only improves the bound. Therefore
\[
\Pr[\exists\text{ such an independent Sidon }t\text{-set}]
 \le Jn^t(1-p)^{\binom t2}=o(1).
\tag{8}
\]
For example, for \(t\ge2\), \(\binom t2\ge t^2/4\), and the chosen
constant gives \(c_p\binom t2\ge2t\log n\); the residual \(\log J\)
is \(O(d)=o(t\log n)\).

On the complementary event, if a sum-avoiding \(S_0\subseteq A_p\)
had \(|S_0\cap C|\ge125t^3\) for some clique \(C\), the lemma would
give an independent Sidon \(t\)-set inside that clique, contradicting
(8). Thus
\[
M(A_p)\le125Jt^3
 \le \exp\!\bigl(O_p(d+\log d)\bigr)
 =\exp\!\bigl(O_p(\sqrt{\log n})\bigr).
\tag{9}
\]
This is proved by charging the distinct witnesses lost in thinning; no
monotonicity assertion about \(M\) is used.

Combining the lower certificate (7) and upper bound (9), and intersecting
their high-probability events, gives
\[
\log M(A_p)=2d\log2+O_p(\log d).
\]
Since (3a) gives \(\log n=\tfrac12(\log2)d^2+O(d\log d)\), this is equivalently
\[
\log M(A_p)=\sqrt{8(\log2)(\log n)}+O_p(\log\log n).
\]
Thus the guarded-grade family has the matching square-root leading
constant after thinning, not just an upper bound.

Independently, Chernoff's inequality gives
\[
\Pr\bigl[\bigl||A_p|-pn\bigr|>\eta pn\bigr]
 \le 2\exp(-\eta^2pn/3)
\tag{10}
\]
for every fixed \(0<\eta<1\). This proves the retained-size assertion.
Taking \(\eta=n^{-1/4}\) gives the displayed \(o(1)\) relative error
with probability tending to one.

## No large near-full proper GAP in the fixed ambient model

Fix \(\rho\in(\max(p,1/2),1)\), and let
\[
P=x_0+\sum_{j=1}^s\{0,1,\ldots,L_j-1\}g_j\subset G
\]
be a proper GAP in the actual torsion-free ambient group \(G\), of rank
\(s\), with each nontrivial side length
\(L_j\ge2\). Proper means its coordinate map is injective, so its volume
is \(V=|P|=\prod_jL_j\). If \(|A_p\cap P|\ge\rho V\), then
\(V\le n/\rho<2n\) and \(2^s\le V\), hence
\(s\le\log_2(2n)\).
The rank-zero singleton case has volume one and is harmless, so below take
\(s\ge1\).

Let \(E\subseteq\prod_j[0,L_j-1]\cap\mathbb Z^s\) be the unique
coordinate pullback of \(A_p\cap P\). If \(|E|>V/2\), it is not
contained in any proper affine hyperplane: if the coefficient of
coordinate \(j\) in a hyperplane equation is nonzero, fixing all other
coordinates leaves at most one possible \(j\)-coordinate, so the
hyperplane contains at most \(V/L_j\le V/2\) box points. Thus the exposed
coordinate set spans rank \(s\), and contains \(s+1\) affinely
independent coordinate labels.

We count all possible charts that could have this fill. For each axis
\(j\), the box has \(V/L_j\) fibers parallel to that axis. If every
fiber contained at most \(L_j/2\) exposed points, then \(|E|\le V/2\).
So some fiber contains more than \(L_j/2\) exposed points, in particular
two with coordinate gap \(h_j\in\{1,\ldots,L_j-1\}\). Their actual
host values \(a_j,b_j\in A\) satisfy
\[
b_j-a_j=h_jg_j.
\]
Consequently the generator \(g_j\) is determined by an ordered pair of
points of \(A\) and a gap \(h_j\); torsion-freeness ensures uniqueness
whenever this division exists. Once all generators and side lengths
are given, any one exposed host point \(a_0\in A\), together with its
coordinate label \(u\) in the box, determines the translate:
\(x_0=a_0-\sum_ju_jg_j\).

For fixed rank \(s\), an upper bound for the number of candidate charts
of volume at most \(2n\) is therefore
\[
\underbrace{(2n)^s}_{\text{side lengths}}
\underbrace{n^{2s}}_{\text{generator endpoint pairs}}
\underbrace{2n}_{\prod_j h_j\le V}_{\text{gaps}}
\underbrace{2n^2}_{\text{anchor and its label}}
\le 2^{s+2}n^{3s+3}\le n^{4s+5}
\tag{11}
\]
for \(n\ge2\). This deterministic superset includes every chart with
fill greater than one half; it counts charts by exposed host points and
their coordinate gaps, not by an unbounded choice of ambient generators.

For a fixed candidate \(P\) of volume \(V\), \(|A_p\cap P|\) is
stochastically dominated by \(\operatorname{Bin}(V,p)\). Put
\[
c_{p,\rho}=D(\rho\Vert p)
=\rho\log\frac\rho p+(1-\rho)\log\frac{1-\rho}{1-p}>0.
\]
The Chernoff bound gives
\(\Pr[|A_p\cap P|\ge\rho V]\le e^{-c_{p,\rho}V}\).
Choose \(C_{p,\rho}=10/c_{p,\rho}\). By (11), the probability that
there is a rank-\(s\) chart of volume at least
\(C_{p,\rho}(s+1)\log n\) and fill at least \(\rho\) is at most
\[
n^{4s+5}n^{-10(s+1)}=n^{-6s-5}.
\]
Summing over \(1\le s\le\lfloor\log_2(2n)\rfloor\) gives at most
\(2n^{-11}\). Therefore with probability \(1-o(1)\), every such chart
satisfies
\[
|P|<C_{p,\rho}(s+1)\log n
 \le O_{p,\rho}((\log n)^2).
\tag{12}
\]

Equations (8), (10), and (12) hold simultaneously with probability
\(1-o(1)\). For the natural rank-\(d\) inner cube of the Ruzsa layers,
(12) gives the sharper rank-sensitive cutoff \(O_{p,\rho}(d\log n)
=O_{p,\rho}(d^3)\), while its original volume is exponential in \(d^2\).
Thus constant-probability thinning destroys near-fullness of all sufficiently
large proper GAP charts in the original ambient model, even though the
thinned host still has the stated small sum-avoiding bound.

## Optional extension: thinning an arbitrary low-independence host

Let \(A\) be any finite host of size \(n\) with \(M(A)\le k\) for an
integer \(k\ge1\), and
thin it independently with probability \(p\). A Sidon \(t\)-set \(S\)
in \(A\) has a conflict graph with independence number at most \(k\).
By Turán's bound this graph has at least
\[
e(S)\ge\frac{t(t-k)}{2k}
\]
edges. The Sidon property makes the witness sums for those edges distinct,
so the probability that \(S\) is independent after thinning is at most
\((1-p)^{t(t-k)/(2k)}\). Union-bounding over at most \(n^t\) Sidon
sets, with \(C'_p=\max(2,8/c_p)\) and
\(t=\lceil C'_p k\log n\rceil\), shows that with probability \(1-o(1)\)
no independent Sidon \(t\)-set survives. Indeed \(t\ge2k\), so
\(e(S)\ge t^2/(4k)\), and
\(c_p e(S)\ge2t\log n\), making the union bound at most
\(n^t e^{-2t\log n}=e^{-t\log n}\). The same extraction
lemma then gives
\[
M(A_p)\le125t^3=O_p((k\log n)^3).
\tag{13}
\]
Combined with the GAP argument, this says a hypothetical large bad-host
family with \(\log n\le k^{O(1)}\) could be thinned to retain constant
fractional size, have only polynomial-in-\(k\) overhead in this upper
bound, and have no large near-full proper GAP in its original ambient
coordinates. It does not construct such a family or refute any extremal
bound.

## What this obstruction does not say

The construction is still a Ruzsa-scale host: \(\log n=\Theta(d^2)\)
and \(\log M(A_p)=2d\log2+O_p(\log d)\). The result
shows that a proof route requiring a large near-full proper GAP in the
given integer model cannot be justified by thinning alone. It does not
exclude discovering a different Freiman model of the retained host, does
not imply the thinning has smaller \(M\) than the original host, and does
not produce a counterexample to the square-root-order problem.
