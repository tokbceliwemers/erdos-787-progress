# Rigidity of single-witness layer matchings

This note isolates an additive obstruction to the abstract random-lift
graphs that defeat witness-count bounds. In a torsion-free group, a complete
single-witness matching system between equal-sized layers is forced to be
globally affine and has a large sum-avoiding subset.

## Theorem

Let \(G\) be a torsion-free abelian group, and let
\(S_1,\ldots,S_t\subset G\) be pairwise disjoint finite sets of common size
\(m\ge1\). Suppose there are elements \(c_{ij}=c_{ji}\in G\), for
\(1\le i\le j\le t\), such that:

1. \(c_{ij}-S_i=S_j\) for every \(i,j\) (for \(i=j\), this means
   \(c_{ii}-S_i=S_i\));
2. for \(x\in S_i,y\in S_j\), if \(x\ne y\) and \(x+y\in A\), then
   \(x+y=c_{ij}\), where \(A\subset G\) is any ambient host containing
   \(S_1\cup\cdots\cup S_t\).

Then
\[
                         M(A)\ge t\lfloor m/2\rfloor.
\tag{1}
\]

In particular, if \(M(A)\le k\), these hypotheses force
\(t\lfloor m/2\rfloor\le k\). Thus a system of one complete witness
matching per pair of layers cannot by itself keep the independence
number small when both the number and size of layers are large.

## Proof

Work in the rational vector space \(G\otimes_{\mathbb Z}\mathbb Q\), into
which \(G\) injects because it is torsion-free. Put \(d_i=c_{ii}/2\) and
\(T_i=S_i-d_i\). The self-matching condition gives \(T_i=-T_i\).
For \(i\ne j\), the cross-matching condition gives
\[
 T_j=(c_{ij}-d_i-d_j)+T_i,
\]
using \(-T_i=T_i\). A nonempty finite set in a torsion-free group has at
most one center of symmetry: two distinct centers would give a nonzero
translation preserving a finite set. Since both \(T_i\) and \(T_j\) are
symmetric about zero, the displayed translate must be zero. Hence all
\(T_i\) are one common symmetric set \(T\), and \(c_{ij}=d_i+d_j\).

Choose a rational linear functional \(\ell\) on the finite-dimensional
\(\mathbb Q\)-span of \(T\) that is nonzero on every nonzero element of
\(T\). Such a functional exists by avoiding finitely many proper
hyperplanes. Symmetry then gives
\[
 T^+:=\{u\in T:\ell(u)>0\},\qquad |T^+|=\lfloor m/2\rfloor.
\]
Take \(B=\bigcup_i(d_i+T^+)\). For \(x=d_i+u\) and \(y=d_j+v\) in \(B\),
\[
 x+y=c_{ij}+u+v,\qquad \ell(u+v)>0.
\]
Thus \(x+y\ne c_{ij}\). By hypothesis 2, \(x+y\notin A\) whenever
\(x\ne y\). Therefore \(B\) is sum-avoiding in \(A\), and
\(|B|=t\lfloor m/2\rfloor\). \(\square\)

## What the lemma does and does not address

For a fixed witness value \(c\), the pairs \(x+y=c\) form a matching:
each endpoint determines the other uniquely. If every pair of layers has
one such matching covering the whole layer, and each layer is also
centrally matched to itself, the theorem shows that all matchings come from
one common symmetric template. A model that assigns unrelated random
perfect matchings to layer pairs therefore cannot be realized by a single
sum value per pair in a torsion-free group.

The self-matching assumption can be dropped more broadly. On any graph of
complete cross-layer matchings, each component has one template up to sign;
the bipartite case uses complementary halves, while a non-bipartite component
forces a symmetric template. The conclusion also survives $R$ other
cross-layer conflicts with an additive loss of $R$. See
[`cross_layer_matching_rigidity.md`](cross_layer_matching_rigidity.md).

The hypotheses are substantially stronger than a small witness count.
They do not cover partial matchings, several witness values per pair, or
additional ambient sums outside the designated palettes. A quantitative
extension would need to turn near-perfect matchings from small palettes
into large approximately common symmetric pieces, while charging every
discarded vertex and every extra witness. That is the precise bridge from
the matrix formulation in
[tagged_witness_triangle_bound.md](tagged_witness_triangle_bound.md) to
additive structure; the theorem above is only the zero-error, one-color
case.
