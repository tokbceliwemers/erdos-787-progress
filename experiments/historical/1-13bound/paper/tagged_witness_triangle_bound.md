# Triangle counts for separated witness layers

Let \(A\) be a finite subset of a torsion-free abelian group, \(n=|A|\),
and \(k=\max(2,M(A))\), where \(M(A)\) is the largest cardinality of
a subset with no sum of distinct elements in \(A\). There are two
refinements of the [witness escape filtration](witness_escape_filtration.md):

1. To separate the witness sets of pairs of layers, the initial loss
   for congruence tags can be polynomial in the number of layers,
   rather than exponential. The same holds for sums using at most
   any fixed number of distinct layers.
2. A layer of size \(m\ge 4k^2\) forces at least
   \(c m\log(2k)/k\) distinct witnesses for sums within it, rather
   than just order \(m/k\). This follows because three witness
   values determine the vertices of a conflict triangle. A
   matrix version also controls how cross-layer witnesses can
   be distributed.

These improvements apply to arbitrary hosts. They do not yet change
the unrestricted lower bound on \(M(A)\).

## 1. Polynomial-size tags for bounded-order sums

Use \(a=\log(2k)\), \(b=\log\log(3k)\) and the lattice chart and scalar
cap of [Section 5 of the filtration proof](witness_escape_filtration.md#5-extracting-successive-escaping-layers).
Assume \(\log n\ge C ab\) for a sufficiently large absolute \(C\),
so that the initial structured slice has at least two vertices.
For any integer depth \(T\ge1\) with \(T\le\log n\), the construction
up to the cap step is the same: properize the chart on \(2^{T+1}Q_*\),
then find a radius \(\rho\le1\) and a dual functional \(p\) for
which the cap
\[
 C=\{x\in Q\cap\Lambda:p(x)>\rho/2,\ \Psi(x)\in A\},
 \qquad Q=\rho Q_*,
\]
has cardinality at least \(n\exp(-O(ab))\). The estimates on the
number of norm bands still apply, since \(T\le\log n\); in particular,
with \(V=|Q_*\cap\Lambda|\), one has \(\log\log(2V)=O(a)\).
The chart is injective on \(2^{T+1}Q\cap\Lambda\).

Fix a positive integer \(h\) and write
\[
 \mathcal B=\left\{\sum_{i\in I}2^i:
    I\subseteq\{0,\ldots,T\},\ |I|\le h\right\}.
\]
There is an odd prime \(q\) with \(\log q=O(h\log(2+T))\) such that
distinct members of \(\mathcal B\) are distinct modulo \(q\).
Indeed \(|\mathcal B|\le(T+2)^h\) (encode each subset by its ordered
elements and padding). Each nonzero difference of two members has
absolute value less than \(2^{T+1}\), so has at most \(T+1\) distinct
prime divisors. Thus at most \(1+(T+1)(T+2)^{2h}\) primes are bad,
including \(2\). The usual bound \(\pi(x)\gg x/\log x\) gives a good
prime of the asserted size.

For nonzero \(x\in Q_*\cap\Lambda\), the largest \(\nu\) such that
\(x\in q^\nu\Lambda\) is at most \(\log_q V\), by counting the multiples
of \(x/q^\nu\) from \(-q^\nu\) to \(q^\nu\) in \(Q_*\).
Keep the most populated exact valuation in \(C\). Choose a linear
form \(\chi:\Lambda\to\mathbb F_q\) taking nonzero values on at least
a \(1-1/q\) fraction of the retained \(x/q^\nu\); uniformly choosing
its coefficients modulo \(q\) gives this on average. Then choose
the most populated nonzero value \(r\).

For \(0\le i\le T\), let \(L_i\) consist of the vertices of \(A\)
represented by coordinates \(x\) subject to
\[
 x\in 2^i Q\cap q^\nu\Lambda,\qquad
 p(x)>2^{i-1}\rho,\qquad
 \chi(x/q^\nu)=2^i r\ \text{in }\mathbb F_q.
\]
These layers are disjoint, and
\[
 |L_0|\ge n\exp\big(-O(ab+h\log(2+T))\big).
 \tag{1}
\]
All witnesses of sums of distinct elements of \(L_i\) belong to
\(L_{i+1}\) for \(i<T\). The image of a sum taking one element
from each layer indexed by \(I\) has coordinates in \(2^{T+1}Q\)
and tag \(r\sum_{i\in I}2^i\). For \(1\le|I|\le h\) the tags are
distinct, so the resulting subsets of \(A\) are pairwise disjoint.
In particular \(h=2\) separates cross-layer pairs from each other
and from the individual layers. At this fixed \(h\) the loss in (1)
is \(\exp(O(ab))\) for all \(T\le\log n\), using \(k\gg\log n\).

## 2. A triangle bound in terms of witness sizes

Take disjoint nonempty sets \(S_1,\ldots,S_t\subseteq A\), let
\(m=\sum_i |S_i|\), and write \(w_{ij}\) for the number of distinct
witnesses in \(A\) for a sum between \(S_i\) and \(S_j\), with
equal endpoints excluded if \(i=j\). Set
\[
 W=(w_{ij})_{i,j=1}^t,\qquad
 D=\max_i\sum_j w_{ij},\qquad \tau=\operatorname{tr}(W^3).
\]
Then the induced conflict graph on \(\bigcup_i S_i\) has
independence number at least
\[
 c\,\frac{m}{D+1}
   \log\!\left(2+D\min\!\left(1,\sqrt{\frac{m}{1+\tau}}\right)\right)
 \tag{2}
\]
for an absolute \(c>0\). This inequality does not require that the
witness regions be disjoint. In the tagged filtration of Section 1,
cross-region disjointness gives the additional budget
\(\sum_{i\le j}w_{ij}\le n\) when the selected layers use indices
strictly less than \(T\): the diagonal witnesses belong to distinct
next layers and no cross witness belongs to those layers.

The degree of a vertex in \(S_i\) is at most \(\sum_j w_{ij}\),
since \(x+y=z\) determines \(y\) from \(x,z\). For an ordered
triangle \((x,y,z)\) in blocks \(i,j,\ell\), the three witnesses
\(x+y,y+z,z+x\) determine the vertices: for example
\(2x=(x+y)+(z+x)-(y+z)\). Therefore the number of ordered triangles
is at most \(\sum_{i,j,\ell} w_{ij}w_{j\ell}w_{\ell i}=\tau\).

Sample every vertex with probability
\(u=\min(1,\sqrt{m/(16(1+\tau))})\). Denoting sampled vertex,
edge, and unordered triangle counts by \(V',E',R'\), one has
\[
 \mathbb E V'=um,\qquad \mathbb E E'\le u^2 mD/2,\qquad
 \mathbb E R'\le u^3\tau/6\le um/96.
\]
For \(D=0\) all vertices are independent. Otherwise the expectation
of \(V'-R'-E'/(4uD)\) is at least \(um/2\). Use a sample
attaining at least this value and delete one vertex from every
surviving triangle. The resulting graph has at least \(um/2\)
vertices and average degree at most \(8u D\): its size is at
least \(V'-R'\), which is also at least \(E'/(4uD)\).
By [Shearer's triangle-free independence bound](https://doi.org/10.1016/0012-365X(83)90273-X),
a triangle-free graph of order \(N\) and average degree \(d\)
has an independent set of size \(\gg N\log(2+d)/(1+d)\).
This expression is decreasing in \(d\) for fixed \(N\), so if
\(uD\ge1\) it gives \(\gg (m/D)\log(2+uD)\). If \(uD<1\), use
the greedy \(m/(D+1)\) bound on the original graph. In both cases
we obtain (2).

One useful simplification is
\[
 \tau\le D\sum_{ij}w_{ij}^2 .
 \tag{3}
\]
Indeed \(W\) is symmetric and all its eigenvalues have absolute
value at most \(D\), so \(\sum \lambda^3\le D\sum\lambda^2\).
For example, if \(t\) selected layers have combined mass
\(\gg n\), \(w_{ij}\ll n/t^2\) uniformly and \(n\ge t^2\), then
\(D\ll n/t\), \(\tau\ll n^3/t^3\), and (2) forces \(k\gg t\log(2+t)\).
For this application one can use the indicated upper bounds in
the sampling proof in place of the actual \(D,\tau\).
The flatness and mass assumptions in this example do not follow
from the filtration.

The same bound permits different sampling rates in different layers.
For real \(p_i\in[0,1]\), let \(m_i=|S_i|\) and define
\[
 m'=\sum_i p_i m_i>0,\qquad
 D'=\frac{\sum_{i,j}p_ip_j w_{ij}\min(m_i,m_j)}{m'},\qquad
 \tau'=\sum_{i,j,\ell}p_ip_jp_\ell w_{ij}w_{j\ell}w_{\ell i}.
\]
Then (2) still holds with \(m',D',\tau'\) in place of \(m,D,\tau\).
Sample \(S_i\) at rate \(u p_i\) in the same calculation: each
witness accounts for a matching, hence for at most
\(\min(m_i,m_j)\) ordered edges from block \(i\) to block \(j\).
This gives the same expected edge and triangle bounds with the
primed parameters. For \(uD'<1\), one can instead sample at rates
\(p_i\min(1,1/D')\) and delete a vertex per edge, giving an independent
set of size \(\gg m'/(D'+1)\) by expectation. The case \(D'=0\) needs
no edge deletions. This weighted version lets one test the witness
budget on an unbalanced family of layers.

### Edge-count-sensitive form

The same triangle-deletion argument can use the actual number of edges,
not only a maximum-degree bound.

**Lemma.** Let $F$ be a graph with $N\ge1$ vertices, $E$ edges, $T$
triangles, and average degree $d=2E/N$. If $0<u\le1$ and
$u^2T\le N/96$, then
\[
 \alpha(F)\ge c\,uN\frac{\log(2+ud)}{1+ud}                \tag{4}
\]
for an absolute constant $c>0$.

For $d=0$ this is immediate. Otherwise sample vertices independently
with probability $u$, and denote the sampled counts by $V',E',T'$.
The random variable
\[
 Z=V'-T'-\frac{E'}{4ud}
\]
has expectation at least
\[
 uN-u^3T-\frac{u^2E}{4ud}
 \ge uN\left(1-\frac1{96}-\frac18\right)>\frac{uN}{2}.
\]
Choose a sample with $Z\ge uN/2$. Delete one vertex from each sampled
triangle. The remaining graph is triangle-free, has order
$N'\ge V'-T'\ge uN/2$, and has at most $E'$ edges. Since
$V'-T'\ge E'/(4ud)$, its average degree is at most $8ud$. Shearer's
triangle-free bound and the monotonicity of $\log(2+x)/(1+x)$ give (4),
after changing the absolute constant.

**Witness-color corollary.** Suppose the edges of $F$ are colored by $q$
sum-witness values, each color class a matching, and every triangle is
determined by its three witness values in a torsion-free group. Then
$T\le q^3$. With $R=E$, set
\[
 u=\min\left(1,\sqrt{\frac{N}{96(1+q^3)}}\right),
 \qquad d=\frac{2R}{N}.
\]
It follows that
\[
 \alpha(F)\ge c\,uN
 \frac{\log(2+2uR/N)}{1+2uR/N}.                           \tag{5}
\]
This can improve the deletion bound $N-R$ when the exceptional edge set
is large but its witness palette is still small. In particular, (5)
applies to the exceptional-conflict graph left after the positive-half
selection in
[`approximate_witness_palette_rigidity.md`](approximate_witness_palette_rigidity.md).

## 3. Logarithmic improvement in contraction

For one set \(S\subseteq A\) of size \(m\ge4k^2\), write
\(w=|(S\mathbin{\hat+}S)\cap A|\). The degree bound gives
\(w\ge m/k-1\ge m/(2k)\), and in particular \(w^3\ge m\).
Take \(t=1\), \(D=w\), and \(\tau=w^3\) in (2). If \(w\le m\)
this gives \(k\gg (m/w)\log(2+m/w)\), because the argument of the
logarithm is bounded below by \(2+c\sqrt{m/w}\). Inverting the
inequality yields
\[
 |(S\mathbin{\hat+}S)\cap A|\ge c\,m\,\frac{\log(2k)}{k}.
 \tag{4}
\]
For the inversion, \(m/w\le\sqrt{k}\) is already sufficient up
to an absolute constant; otherwise \(\log(2+m/w)\ge(\log k)/2\).
If \(w>m\), (4) is immediate by adjusting the constant.

Thus, as long as the layers of Section 1 stay above \(4k^2\),
they contract by at most a factor \(Ck/\log(2k)\) per step.
Together with (1), the revised lower bound at depth \(i\) is
\[
 |L_i|\ge n\exp\big(-O(ab+h\log(2+T))\big)
                 \left(\frac{c\log(2k)}{k}\right)^i
 \tag{5}
\]
whenever the right side is at least \(4k^2\), taking the absolute
constant \(c\) small enough that the right side decreases with
\(i\). This is an improvement on the \(k^{-i}\) propagation from
vertex degrees alone, not a bound on the ultimate number of layers.

## 4. Why more clique counts alone do not improve the contraction

For a single layer with \(w\) available witnesses, the same
reconstruction shows that the number of ordered \(s\)-cliques is
at most \(w^s\) for every \(s\ge3\). Record the three witnesses of
the first triangle, then, for each additional vertex, its sum
with the first vertex. This uses exactly \(s\) witness values and
determines the ordered clique.

Even all these inequalities, together with the degree bound
\(\Delta\le w\), cannot strengthen the order of the one-layer
estimate using only abstract graph information. Indeed, take a
triangle-free graph \(H\) on \(N\) vertices with
\(\alpha(H)=O(\sqrt{N\log N})\), as in the
[triangle-free process](https://arxiv.org/abs/1302.6279).
Its maximum degree is at most \(\alpha(H)\), since each
neighborhood is independent. Replace each vertex by a clique of
size \(s_0\), joining two cliques completely if their original
vertices are adjacent. The resulting graph has \(m=N s_0\) and
independence number \(\alpha(H)\). Its maximum degree is at most
\(w=\lceil C s_0\sqrt{N\log N}\rceil\) for a large absolute \(C\).
Each clique occupies at most two original vertices, so the
number of ordered \(s\)-cliques is at most
\[
 (N+|E(H)|)(2s_0)^s\le w^s\qquad (s\ge3).
\]
The inequality uses \(N+|E(H)|=O(N^{3/2}\sqrt{\log N})\).
Yet \(\alpha(H)\ll (m/w)\log(2+m/w)\), and \(s_0\) can be made
arbitrarily large. This is an obstruction to the graph-count
relaxation, not a construction of a host with those parameters.

A stronger argument must use more of the additive structure:
for example, which witness tuples can realize triangles or
whether the matchings induced by witnesses at different layers
can simultaneously have large overlap. Modular tags distinguish
their destinations, but do not alone bound the mass concentrated
in a few of those regions.

[Pulling back geometry from a witness set](compatible_witness_pullback.md)
uses abundant triangle representations to identify compatible
source and witness pieces, rather than count triangles alone.

A complementary cross-layer statement is recorded in
[cross_layer_four_cycle_energy.md](cross_layer_four_cycle_energy.md):
an ordered $K_{2,2}$ in the bipartite conflict graph maps to an additive
quadruple in the cross-witness palette, with multiplicity at most the smaller
side size. In particular, a balanced cross graph of density at least
$2/\sqrt{m}$ forces witness energy at least $\delta^4m^3/8$. This does not
cover near-matchings, so it does not remove the sparse-palette obstruction.
