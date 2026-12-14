# Triangle transfer from the second witness layer

Work in the wrap-free rank-one index model with \(S=[s]\),
\(W_1=(S\mathbin{\hat+}S)\cap A\subseteq[2,2s]\), and
\(W_2=(W_1\mathbin{\hat+}W_1)\cap A\subseteq[4,4s]\). Put
\(k=M(A)\), \(u=|W_2|\), and assume \(W_2\ne\varnothing\).

## Triangle-transfer lemma

In the conflict graph induced on \(W_1\), call a vertex clean if it is
on no triangle. The induced graph on the clean vertices is triangle-free:
any triangle there would also be a triangle through each of its vertices
in the full graph. Its maximum degree is at most \(k\), because the
neighborhood of any vertex in a triangle-free graph is independent, and
the full graph has independence number at most \(k\). Greedy
independent-set selection therefore gives
\[
|W_{1,\mathrm{clean}}|\le k(k+1).
\tag{1}
\]

If \(x\in W_1\) lies on a triangle \(x,y,z\), its three edge labels
\[
p=x+y,\qquad q=y+z,\qquad r=z+x
\]
are all in \(W_2\). Hence \(p+r-q=2x\), so in the odd-prime cyclic
model
\[
W_1\subseteq \tfrac12(2W_2-W_2)\ \cup\ E,\qquad |E|\le k(k+1),
\tag{2}
\]
where \(E\) is the clean residual. This step uses actual triangle edges;
it is not an assumption that \(W_1\) is closed under sums.

Choose a prime \(q_0\) with \(4s<q_0<8s\). The sets \(W_1,W_2\)
embed, and the half in (2) is well-defined in \(\mathbb Z/q_0\mathbb Z\).
Take the covered witness superset
\[
W_{\rm cov}=\tfrac12(2W_2-W_2),\qquad B=\tfrac12W_2.
\]
Then \(B+B=\tfrac12(2W_2)\), and
\[
|W_{\rm cov}-(B+B)|
\le |2W_2-3W_2|_{\mathbb Z/q_0\mathbb Z}
\le |2W_2-3W_2|_{\mathbb Z}.
\tag{3}
\]
If \(W_2\) has integer doubling at most \(K\), Plünnecke--Ruzsa gives
\[
|2W_2-3W_2|_{\mathbb Z}\le K^5u.
\tag{4}
\]
The shifted-body lemma (with residual \(E\)) consequently yields
\[
M(A)\gg \min\left\{u,\frac{s}{k(k+1)+1}\right\},
\tag{5}
\]
provided \(K^5u\le s/4\). Thus this route contradicts
\(M(A)=k\) whenever \(u\gg k\), \(s\gg k^3\), and
\(K^5u\le s/4\). In particular, if
\(u\asymp s/k^{2-\delta}\), then it suffices to have
\[
K\le c\,k^{(2-\delta)/5}
\]
for a sufficiently small absolute \(c\). This improves the direct
second-layer threshold \(k^{(1-\delta)/3}\) under a global doubling
hypothesis on \(W_2\).

## The robust-cover gate remains

The transfer does not yet replace global small doubling by a structured
subset of \(W_2\). If \(U\subset W_2\) is the part covered by a
small-doubling chart, triangles with all three labels in \(U\) transfer
into \(\tfrac12(2U-U)\). But a vertex of \(W_1\) can lie on triangles
whose labels use \(W_2\setminus U\); (2) then does not put it in the
small chart. The size of \(W_2\setminus U\) alone does not bound the
number of such vertices: each outside label supplies a matching, but
one vertex can be incident to many of those matchings.

A sufficient replacement would be a near-cover statement directly at
the transferred level: all but \(O(s/k)\) elements of \(W_1\) lie in
\(\tfrac12(2U-U)\), with
\[
\left|\tfrac12(2U-U)-(B+B)\right|\le s/4
\]
for some \(B\) of size \(\gg k\). Then the shifted-body lemma again
beats \(k\). Neither the triangle argument nor the small-\(W_2\)
two-step alternative proves this near-cover or bounds the vertices
whose every triangle uses an outside label. No robust-cover implication
or unrestricted power saving is claimed here.
