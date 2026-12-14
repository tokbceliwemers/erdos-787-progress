# Depth and size for full integer-midpoint iteration

**Date:** 2026-12-05. This note treats the full iteration
\[
F_{i+1}=\left\{\frac{x+y}{2}\in\mathbb Z^d:
                 x,y\in F_i,\ x\ne y\right\},\qquad F_0\subset\mathbb Z^d
\]
with no selectively omitted midpoint. It proves a dimension-free
size-versus-depth bound for arbitrary finite, possibly sparse and
nonconvex \(F_0\). It does not apply to a guarded chain that may omit
available midpoints.

## Theorem

Suppose \(F_0\ne\varnothing\), and let \(T\) be the largest index with
\(F_T\ne\varnothing\). For each nonempty layer let \(\alpha_i\) be the
number of occupied parity classes in \(F_i\bmod 2\), and put
\[
K=\sum_{i=0}^T\alpha_i.
\]
Then, with an absolute constant,
\[
\log |F_0|=O\bigl((\log(2K))^2\bigr). \tag{1}
\]
In the guarded positive scalar realization below, \(K\) is exactly the
global sum-conflict independence number. In particular this full
midpoint process has bounded
\(\log |F_0|/(\log(2K))^2\).
Since each \(\alpha_i\le2^d\), we also have
\(K\le(T+1)2^d\); consequently
\[
\log|F_0|=O\bigl((d+\log(T+1))^2\bigr). \tag{1a}
\]

The iteration terminates: each \(F_i\) lies in the finite set
\(\operatorname{conv}(F_0)\cap\mathbb Z^d\). If \(F_{i+1}\ne\varnothing\),
no extreme point of \(\operatorname{conv}(F_i)\) can belong to
\(F_{i+1}\), since every new point is a strict midpoint of two distinct
points. Thus the convex hull strictly decreases until the process is
empty.

## A five-point depth lemma

**Lemma.** If \(F_0\) contains five distinct points
\(p,q,a,b,c\) in one coset of \(2^h\mathbb Z^d\), \(h\ge1\), then
\(F_h\) contains an arithmetic progression of length
\[
m_h=2^{h-1}+1
\]
and nonzero integer step. Consequently \(F_{h+j}\ne\varnothing\) for
every \(0\le j\le2^{h-2}\) when \(h\ge2\).

**Proof.** A row of length \(m\) and step \(\delta\ne0\) means
\(\{b+t\delta:0\le t<m\}\). Start in \(F_1\) with the three
two-point rows
\[
\left\{\frac{p+a}{2},\frac{q+a}{2}\right\},\quad
\left\{\frac{p+b}{2},\frac{q+b}{2}\right\},\quad
\left\{\frac{p+c}{2},\frac{q+c}{2}\right\}.
\]
Their bases are distinct, their common step is
\(\delta_1=(q-p)/2\ne0\), and all six row positions lie in a common
coset modulo \(2^{h-1}\).

Here is the row amplification step. Suppose three rows
\(b_j+t\delta\), \(j=1,2,3,\ 0\le t<m\), lie in one parity coset,
with distinct bases and \(\delta\ne0\). For any pair of rows, all
midpoints with index sum \(s\) equal
\[
\frac{b_j+b_k}{2}+\frac{s\delta}{2},
\qquad 0\le s\le2m-2.
\]
For an interior \(s\), there are at least two index pairs \(u+v=s\);
at most one gives identical endpoints, since
\(b_j+u\delta=b_k+v\delta\) together with \(u+v=s\) determines
\(u-v\) uniquely. At the two extreme sums the unique endpoints are
distinct because \(b_j\ne b_k\). Thus every displayed point is in the
next full midpoint layer. The three row-pair bases
\((b_1+b_2)/2,(b_1+b_3)/2,(b_2+b_3)/2\) are distinct, and the new
common step is \(\delta/2\). All outputs lie in one coset modulo half
the former modulus.

At layer \(t\) the three rows therefore have common step
\((q-p)/2^t\), length \(m_t\), and common coset modulo
\(2^{h-t}\). For \(t<h\) they have the same parity, so amplification
applies. The recurrence \(m_{t+1}=2m_t-1\), \(m_1=2\), gives
\(m_h=2^{h-1}+1\).

Finally, from any AP \(b+t\delta\) in \(F_i\), each interior point
\(b+t\delta\), \(1\le t\le m-2\), is the midpoint of the distinct
neighbors \(b+(t-1)\delta\) and \(b+(t+1)\delta\). Thus each later
layer contains the AP with one point removed from each end. Starting
from \(m_h=2^{h-1}+1\), it remains nonempty for \(2^{h-2}\) further
layers. \(\square\)

## Extracting five points in a deep common coset

At each layer, points in the same parity class have all their distinct
pair midpoints in the next layer. Fix \(h\le T\), and build nested
subsets \(X_i\subseteq F_i\) as follows. Start with \(X_0=F_0\).
At stage \(i<h\), one of the \(\alpha_i\) parity classes contains at
least \(|X_i|/\alpha_i\) points of \(X_i\). Choose an anchor \(z_i\)
in that class and send every other \(x\) in it to \((x+z_i)/2\).
These are distinct points of \(F_{i+1}\), so
\[
|X_{i+1}|\ge |X_i|/\alpha_i-1. \tag{2}
\]
Each map is an injective affine map of ratio \(1/2\). If two current
images are congruent modulo \(2\), their original preimages are
congruent modulo \(2^{i+1}\). Hence \(X_h\) has preimages in one
coset modulo \(2^h\). Iterating (2),
\[
|X_h|\ge
\frac{|F_0|}{\alpha_0\cdots\alpha_{h-1}}-h
\ge \frac{|F_0|}{K^h}-h. \tag{3}
\]

If \(T\ge6\), set \(h=\lceil\log_2(4T)\rceil+1\), so \(h\le T\) and
\(2^{h-2}\ge2T\). If \(|F_0|>(h+5)K^h\), (3) supplies five distinct
preimages in \(F_0\) in one coset modulo \(2^h\), since the
compositions are injective. The five-point lemma then forces
nonempty layers beyond \(F_T\), a contradiction. Thus
\[
|F_0|\le(h+5)K^h,\qquad h=O(\log T)=O(\log(2K)).
\tag{4}
\]
Here \(T+1\le K\), since each nonempty layer has \(\alpha_i\ge1\).
For \(1\le T\le5\), use (2) through all \(T\) transitions. Since
\(F_{T+1}=\varnothing\), every parity class of \(F_T\) is a singleton,
so \(|F_T|=\alpha_T\le K\). Therefore
\[
|F_0|\le(K+T)K^T,
\]
which gives (1) in this bounded-depth case. If \(T=0\), then
\(|F_0|=\alpha_0=K\). Taking logarithms in (4) proves (1) for all
cases.

## Exact guarded positive-integer realization

For each \(i\), form vector vertices
\[
v_{i,x}=(2^i,2^i(C+x_1),\ldots,2^i(C+x_d)),\qquad x\in F_i,
\]
where \(C>1+\max_{x\in F_0}\|x\|_\infty\). Descendants stay in
\(\operatorname{conv}(F_0)\), so all coordinates are positive.
The sum of vertices from different grades has first coordinate
\(2^i+2^j\), not a power of two, and creates no cross-grade relation.
Within grade \(i\),
\[
v_{i,x}+v_{i,y}=v_{i+1,z}
\quad\Longleftrightarrow\quad z=(x+y)/2\in F_{i+1}.
\]
Thus every pair in a common parity class is an edge, no pair from
different parity classes is an edge, and the local independence number
is exactly \(\alpha_i\). The terminal layer has only singleton parity
classes and is charged as well. The global vector-host independence
number is therefore \(K\).

To obtain a positive integer host with exactly the same graph, let
\(U=1+\max_{x\in F_0}\|x\|_\infty\), choose an integer radix
\(B>4\cdot2^T(C+U)\), and encode
\((z_0,\ldots,z_d)\) by \(\sum_{j=0}^d z_jB^{d-j}\).
Every coefficient in a relation \(v+w-z\) has absolute value \(<B\);
successive reduction modulo \(B\) shows that a scalar equation holds
if and only if the vector equation holds. The encoding is positive
and injective, so the scalar host has \(M=K\) and preserves the full
midpoint chain exactly. The normalized scalar labels are
\[
B^d+\sum_{j=1}^d(C+x_j)B^{d-j}\in[B^d,2B^d),
\]
so the guarded grades also lie in successive dyadic shells relative to
the minimum label.

## Convexly independent cube-vertex test

The exact iteration is transparent for
\(F_0=\{-1,1\}^d\), a convexly independent set. For \(i\ge1\), let
\[
Z_i=\{x\in\{-1,0,1\}^d:
              |\{j:x_j=0\}|\ge i\}.
\]
Then \(F_i=Z_i\) for \(1\le i\le d\), and \(F_{d+1}=\varnothing\).
Indeed, in an integral midpoint of two ternary vectors the zero
coordinates of the endpoints must coincide. If the endpoints are
distinct, they differ in sign on some nonzero coordinate, creating one
additional zero in the midpoint. Conversely, for a target with at
least \(i+1\) zeros, set \(i\) zero coordinates to \(0\) in both
endpoints and use opposite signs at one additional zero coordinate;
retain the target signs elsewhere. This realizes the target as a
distinct midpoint of two members of \(Z_i\). The same construction
from two cube vertices gives \(Z_1\).

The layer sizes are
\[
|F_0|=2^d,\qquad
|F_i|=\sum_{j=i}^d\binom dj\,2^{d-j}\quad(1\le i\le d).
\]
Their occupied parity counts are
\(\alpha_0=1\) and
\(\alpha_i=\sum_{j=i}^d\binom dj\) for \(1\le i\le d\). Thus
\[
T=d,\qquad
K=1+\sum_{i=1}^d\sum_{j=i}^d\binom dj
 =1+d\,2^{d-1}.
\]
The convexly independent start therefore does not peel quickly:
its first descendant is the large hollow ternary grid \(Z_1\), and
the exact depth is linear in \(d\). Its size/depth parameters are far
below the bound (1), consistent with the general theorem.

## Selective midpoint chains with quantified omissions

There is also a quantitative extension when only finitely many
available midpoint values are omitted. Let
\[
F_{i+1}\subseteq\operatorname{Mid}(F_i)
:=\left\{\frac{x+y}{2}\in\mathbb Z^d:
                x,y\in F_i,\ x\ne y\right\}
\]
for \(0\le i<T\), with \(F_0,\ldots,F_T\ne\varnothing\) and
\(F_{T+1}=\varnothing\). Let \(\alpha_i\) be the independence number
of the actual graph on \(F_i\), with an edge exactly when the midpoint
belongs to \(F_{i+1}\); set \(K=\sum_{i=0}^T\alpha_i\). Define
\[
D_i=\operatorname{Mid}(F_i)\setminus F_{i+1},\qquad
e_i=|D_i|,\qquad E=\sum_{i=0}^T e_i. \tag{15}
\]
The terminal omission set is included: \(D_T=\operatorname{Mid}(F_T)\).
Then
\[
\boxed{\ \log|F_0|
=O\!\left(\log(2K)\log(2K+E)\right).\ } \tag{16}
\]
The constants are absolute. Thus polynomially many omissions in \(K\)
are sufficient to retain the \(O((\log K)^2)\) conclusion. This is a
quantified restricted-chain result, not a uniform statement for
arbitrary positive hosts, which need not have polynomially many
omissions in this model.

### Star extraction and a deep common coset

For any \(X_i\subseteq F_i\) of size \(m_i\), the graph induced on
\(X_i\) has independence number at most \(\alpha_i\). Turán's bound
gives a vertex of degree at least \(m_i/\alpha_i-1\). Choose that
center and map each of its actual neighbors \(x\) to their midpoint
with the center. This map is injective and lands in \(F_{i+1}\), so
\[
m_{i+1}\ge m_i/\alpha_i-1. \tag{17}
\]
All neighbors have the same parity as the center. Iterating the
injective half-maps through \(h\) layers therefore produces a subset
of \(F_0\) in one coset modulo \(2^h\), of size at least
\[
R\ge |F_0|/K^h-h. \tag{18}
\]
As in the full-closure argument, the maps have the form
\(x\mapsto2^{-i}x+b_i\); a same-parity selection at stage \(i\)
forces the original preimages to agree modulo \(2^{i+1}\).

### Avoiding omissions during row amplification

From five distinct points \(p,q,a,b,c\) in that common coset, use
the three rows
\(\{(p+a)/2,(q+a)/2\}\), \(\{(p+b)/2,(q+b)/2\}\),
\(\{(p+c)/2,(q+c)/2\}\), and repeatedly apply the row-amplification
step of the five-point lemma. At layer \(t\le h\) there are three
labelled rows of length \(m_t=2^{t-1}+1\). Every row position is a
fixed affine dyadic form in the five original points, with coefficient
sum \(1\) and at least one nonzero coefficient. There are at most
\[
3\sum_{t=1}^h m_t\le C_0\,2^h \tag{19}
\]
such labelled forms. Each is the midpoint of a distinct pair of
previous row points; the diagonal-exception argument in the
five-point lemma is what guarantees a distinct pair even when rows
intersect.

Let \(P\) be the size-\(R\) preimage subset in the common coset.
For a fixed labelled form \(\lambda\) and a fixed omitted value
\(z\in D_{t-1}\), at most \(R^4\) ordered 5-tuples in \(P^5\)
satisfy \(\lambda(p,q,a,b,c)=z\): fix the other four inputs and
solve uniquely for an input with nonzero coefficient. The total
number of bad tuples is at most
\[
C_0\,2^h E R^4+10R^4, \tag{20}
\]
including the non-distinct tuples. Hence if
\(R>C_1\,2^h(E+1)\) for a sufficiently large absolute \(C_1\),
there is a distinct 5-tuple for which none of the row positions is
omitted. Induction over the labelled rows then places the entire
length-\(m_h=2^{h-1}+1\) AP in the actual selected layer \(F_h\).

### Continuing an AP through a chain with holes

Suppose a layer \(F_j\) contains all but at most \(q_j\) points of an
AP \(b+t\delta\), \(0\le t<m_j\), with \(\delta\ne0\). For every
index \(q_j+1\le t\le m_j-2-q_j\), consider the \(q_j+1\) symmetric
pairs with indices \(t-r,t+r\), \(1\le r\le q_j+1\). A source hole
can invalidate at most one of these pairs, so at least one pair is
retained. Its distinct endpoints witness the midpoint \(b+t\delta\).
Thus the central AP of length \(m_j-2(q_j+1)\) lies in
\(\operatorname{Mid}(F_j)\). The selected next layer omits at most
\(e_j\) of its values. Consequently one may take
\[
m_{j+1}=m_j-2(q_j+1),\qquad q_{j+1}\le e_j. \tag{21}
\]
Start at \(F_h\) with \(q_h=0\), since the amplified AP was chosen
hole-free. After continuing to the terminal layer,
\[
|F_T|\ge m_h-2(T-h)-2\sum_{j=h}^{T-2}e_j-e_{T-1}
\ge m_h-2(T+E). \tag{22}
\]
At the terminal layer no selected midpoint edge remains, so \(G_T\)
has no edges. Every vertex is independent, hence \(|F_T|=\alpha_T\le K\). Choosing
\(h=\lceil\log_2(16(K+E+1))\rceil\) makes
\(m_h>2(T+E)+K\), since \(T+1\le K\). Equations (22) and the
terminal budget contradict one another.

If this \(h\le T\), (18)--(20) therefore imply
\[
|F_0|\le\bigl(h+C_1\,2^h(E+1)\bigr)K^h. \tag{23}
\]
If \(h>T\), use (17) through the \(T\) transitions and
\(|F_T|=\alpha_T\le K\) to get
\[
|F_0|\le(K+T)K^T. \tag{24}
\]
Taking logarithms in either case, with
\(h=O(\log(2K+E))\) and \(T<h\) in (24), proves (16).

The terminal omission cost itself is controlled:
\[
e_T=|\operatorname{Mid}(F_T)|
\le\binom{|F_T|}{2}\le K^2/2. \tag{25}
\]
For the guarded positive scalar host, use the same first-coordinate
grading and carry-free encoding as above; then \(M=K\). Applying (16)
to every suffix gives the same bound for each layer size, because its
budgets and omissions are at most \(K\) and \(E\). There are at most
\(T+1\le K\) grades, so the entire host also satisfies
\(\log|A|=O(\log(2K)\log(2K+E))\). No bound on \(E\) for arbitrary
hosts is asserted.
