# Approximate rigidity for near-complete witness palettes

**Status:** proved lemma under explicit hypotheses; it does not settle the
unrestricted asymptotic problem.

This note extends
[single_witness_palette_rigidity.md](single_witness_palette_rigidity.md).
It allows multiple witness values per layer pair, as long as *each*
witness's reflection map sends almost all of one layer into the other.

## Theorem

Let \(G\) be a torsion-free abelian group, \(A\subset G\) finite, and
\(S_1,\ldots,S_t\subset A\) pairwise disjoint sets of a common size \(m\).
Work in \(V=G\otimes_{\mathbb Z}\mathbb Q\), and suppose
\[
 S_i=d_i+T_i,\qquad -T_i=T_i,\qquad |T_i|=m
\]
for some \(d_i\in V\). For each \(i\le j\), let \(P_{ij}\subset V\) be a
finite palette of offsets. Assume:

* if \(i<j\), then for each \(a\in P_{ij}\),
  \[
    |T_j\mathbin{\triangle}(a+T_i)|\le\eta_{ij,a}m;
                                                        \tag{1}
  \]
* if \(i=j\), then for each \(a\in P_{ii}\),
  \[
    |T_i\mathbin{\triangle}(a+T_i)|\le\eta_{ii,a}m;
                                                        \tag{2}
  \]
* except for a set of \(R\) conflict edges in total, every conflict edge
  between \(S_i,S_j\) has sum \(d_i+d_j+a\) for some \(a\in P_{ij}\).
  For \(i=j\), conflict edges are unordered pairs of distinct vertices.

Then
\[
 \alpha(G_A[S_1\cup\cdots\cup S_t])
 \ge t\left\lfloor\frac m2\right\rfloor
       -m\sum_{i=1}^t\eta_i-R.                         \tag{3}
\]
Here \(\eta_i=0\) if all offsets incident to layer \(i\) have
nonpositive projection under the generic functional chosen below. Otherwise,
\(\eta_i\) is the error \(\eta_{ij,a}\) of one offset attaining the largest
positive projection among all offsets incident to layer \(i\). Thus the
error term depends on at most one offset per layer, not on the total number
of colors.

In particular, if all compatibility errors are at most \(\eta\), then
\[
 \alpha(G_A[S_1\cup\cdots\cup S_t])
 \ge t\left\lfloor\frac m2\right\rfloor-\eta tm-R.
\]
For \(m\ge2\), \(\eta\le1/12\), and \(R\le tm/12\), this is at least
\(tm/6\). Hence \(tm>6k\) contradicts \(\alpha(G_A)\le k\).

## Proof

Choose a rational linear functional \(\ell\) on the span of all \(T_i\)
and palette offsets, avoiding the finitely many hyperplanes on which
\(\ell(x)=0\) for a nonzero \(x\in T_i\) or a nonzero palette offset.
For each layer \(i\), define
\[
 \mathcal P(i)=P_{ii}\cup\bigcup_{j>i}P_{ij}\cup\bigcup_{j<i}P_{ji},
 \qquad
 \theta_i=\max\bigl(\{0\}\cup\{\ell(a):a\in\mathcal P(i)\}\bigr).
\]
If \(\theta_i>0\), choose an incident offset \(a_i\) attaining this
maximum and let \(\eta_i\) be its compatibility error. If
\(\theta_i=0\), put \(\eta_i=0\).

We first bound the number of points of \(T_i\) in the thin positive strip
\[
                    0<\ell(u)\le\theta_i.              \tag{4}
\]
If \(\theta_i=0\), this strip is empty. Otherwise write
\(\theta_i=\ell(a_i)>0\).

For a cross-layer offset \(a\) satisfying (1), symmetry and negation give
\[
 |T_i\mathbin{\triangle}(T_i+2a)|\le2\eta_{ij,a}m.
                                                        \tag{5}
\]
The same bound holds for \(T_j\): translating (1) by \(-a\), then
negating and using \(-T_i=T_i\), \(-T_j=T_j\), gives
\(|T_i\triangle(a+T_j)|\le\eta_{ij,a}m\), and the same argument applies.
For a self-offset satisfying (2), translating \(T_i\approx T_i+a\)
once and using the triangle inequality gives (5) directly.

Set \(P=2a_i\). Since \(P\ne0\), the directed graph on \(T_i\) with edges
\(x\to x+P\) whenever both endpoints lie in \(T_i\) is a disjoint union
of finite paths. Its number of paths is
\[
 |T_i\setminus(T_i+P)|
   =\tfrac12|T_i\mathbin{\triangle}(T_i+P)|
   \le\eta_i m.
\]
Along each path, \(\ell\) increases by \(2\theta_i\), so each path has at
most one point in the interval \((0,\theta_i]\). Therefore (4) contains
at most \(\eta_i m\) points.

Now retain
\[
 B_i=\{d_i+u:u\in T_i,\ \ell(u)>\theta_i\}.
\]
Since each \(T_i\) is symmetric and \(\ell\) is nonzero on its nonzero
elements, it has exactly \(\lfloor m/2\rfloor\) points with positive
projection. The strip bound yields
\[
 |B_i|\ge\left\lfloor\frac m2\right\rfloor-\eta_i m.
\]

No palette-designated conflict survives in \(B=\bigcup_i B_i\). Indeed,
if its offset is \(a\) and \(\ell(a)\le0\), then the sum of the two
selected centered coordinates has positive projection and cannot equal
\(a\). If \(\ell(a)>0\), then \(\theta_i,\theta_j\ge\ell(a)\), and
\[
 \ell(u+v)>\theta_i+\theta_j\ge2\ell(a)>\ell(a).
\]
The same argument applies within a single layer. Thus all conflicts in
\(B\) belong to the \(R\) exceptional edges. Deleting one endpoint per
such edge leaves an independent set of size at least (3). \(\square\)

## Reduction from approximately symmetric original layers

Suppose equal-size disjoint layers \(S_i\subset A\) have candidate centers
\(c_{ii}\) and \(c_{ij}\) satisfying
\[
 |S_i\triangle(c_{ii}-S_i)|\le\delta m,\qquad
 |S_j\triangle(c_{ij}-S_i)|\le\delta m\quad(i<j).      \tag{6}
\]
Set \(d_i=c_{ii}/2\), \(T_i=S_i-d_i\), and
\(a_{ij}=c_{ij}-d_i-d_j\). The symmetric cores
\(U_i=T_i\cap(-T_i)\) have size at least \(m-\delta m/2\), and
\[
 |U_j\triangle(a_{ij}+U_i)|\le3\delta m.
\]
Trim each \(U_i\) to a symmetric subset \(V_i\) of the same even size
\(m_0\), where \(m_0\) is the largest even integer not exceeding
\(\min_i|U_i|\). For \(\delta\) small and \(m\) sufficiently large,
\(m_0\ge2\) and \(m_0\ge(1-\delta/2)m-1\), while
\[
 |V_j\triangle(a_{ij}+V_i)|\le4\delta m+2.
\]
Apply the theorem to the trimmed layers \(d_i+V_i\), using singleton
palettes \(P_{ij}=\{a_{ij}\}\) for \(i<j\) and \(P_{ii}=\{0\}\).
The compatibility errors satisfy
\(\eta_{ij,a_{ij}}\le(4\delta m+2)/m_0\); non-center conflict edges,
including non-\(c_{ii}\) edges inside a layer, are charged to \(R\).

## Limitation and remaining bridge

The theorem handles several colors only when each color separately gives
near-complete reflection compatibility. A general conflict palette may
consist of many sparse matchings. The exact example in
[sparse_palette_local_obstruction.md](sparse_palette_local_obstruction.md)
shows that a layer can even induce a clique while every witness supports just
one pair; its witness layer, rather than the original layer, contains the
large independent set. Neither the witness-escape filtration nor the
triangle-count bound in
[tagged_witness_triangle_bound.md](tagged_witness_triangle_bound.md)
currently forces any one of them to cover nearly all of a layer.

The unresolved step toward
\(n_{\max}(k)\le\exp(O((\log k)^2))\) is to show that a small-independence
host either yields these near-complete palettes on large layers, or that the
remaining sparse-palette pattern itself contains an independent set larger
than \(k\).
