# Selective midpoint chains with bounded missing-pair degree

**Date:** 2026-12-06. This note proves a local-degree variant of the sparse
selective-chain estimate. Unlike the earlier omission-count result, the bound
does not depend on the number, location, or magnitude of omitted midpoint
labels.

## Theorem

Let \(F_0,\ldots,F_T\subset\mathbb Z^d\) be nonempty finite sets, with
\[
 F_{i+1}\subseteq \operatorname{Mid}(F_i)
 =\left\{\frac{x+y}{2}\in\mathbb Z^d:x,y\in F_i,\ x\ne y\right\}
 \quad(0\le i<T),
 \qquad F_{T+1}=\varnothing.
\]
Let \(G_i\) have vertex set \(F_i\), with an edge \(\{x,y\}\) exactly when
\[
 x\ne y,\qquad (x+y)/2\in F_{i+1}.
\]
Write \(\alpha_i=\alpha(G_i)\) and \(K=\sum_{i=0}^T\alpha_i\). The
missing-pair graph \(H_i\) has vertex set \(F_i\) and an edge for each
distinct pair \(x,y\in F_i\) with integral midpoint not in \(F_{i+1}\).
Suppose \(\Delta(H_i)\le B\) for every \(0\le i\le T\), including the
terminal layer. Then
\[
 \boxed{\log |F_0|\ll \log(2K)\,\log(2K+B).}
\]
The implicit constant is absolute and independent of \(d\) and of the total
number, location, or magnitude of omitted midpoint labels. In particular, if
\(B\le K^{O(1)}\), then \(\log|F_0|=O((\log(2K))^2)\).

At the terminal layer there are no selected edges: \(F_{T+1}=\varnothing\)
implies \(G_T\) has no edges, so \(\alpha_T=|F_T|\le K\). No claim about
singleton parity classes is needed in the selective setting.

## Proof

Let \(b=\max_i|F_i|\), attained at layer \(s\). If \(b\le 2K\), the theorem
is immediate. Assume \(b>2K\). We first find structure in \(F_s\), thin it
through actual edges to a common deep parity coset, then amplify five points
while avoiding every missing pair, and finally carry the resulting AP to the
terminal layer.

### A large layer contains a dense small-doubling subset

Since \(\alpha_s\le K\), Turán's bound gives \(|E(G_s)|\ge b^2/(4K)\).
Each edge is assigned to its midpoint in \(F_{s+1}\), and
\(|F_{s+1}|\le b\). If \(r_z\) is the number of selected edges with midpoint
\(z\), then
\[
 \sum_{z\in F_{s+1}}r_z^2
 \ge \frac{|E(G_s)|^2}{|F_{s+1}|}
 \ge \frac{b^3}{16K^2}.
\]
This is a lower bound for the ordinary additive energy of \(F_s\), since
equal-sum pairs of distinct edges are among the ordinary additive-energy
solutions. The Balog--Szemerédi--Gowers theorem therefore supplies
\(R_0\subseteq F_s\) with
\[
 r:=|R_0|\ge b/K^{c_0},\qquad |R_0+R_0|\le K^{c_0}r,
 \tag{1}
\]
for an absolute \(c_0\).

### Star thinning to a common deep coset

For any \(X\subseteq F_j\), \(\alpha(G_j[X])\le\alpha_j\). Turán's bound
gives a vertex with at least \(|X|/\alpha_j-1\) actual neighbors. Map each
such neighbor \(x\) to its midpoint with the center. The map is injective and
lands in \(F_{j+1}\), so repeated application starting from \(R_0\) gives
successive set sizes
\[
 m_{j+1}\ge m_j/K-1.
 \tag{2}
\]
The preimages in \(R_0\) of the final set \(P\subseteq R_0\) are distinct and
congruent modulo \(2^h\) after \(h\) steps: each star's source neighbors have
the center's parity, and the successive affine maps are injective half-maps.
Thus
\[
 |P|\ge r/K^h-h,
 \qquad P\text{ lies in one coset of }2^h\mathbb Z^d.
 \tag{3}
\]

### Five-point amplification while avoiding missing pairs

Choose \(h\ge2\) later. Start with distinct \(p,q,a,b,c\in P\) and the three
length-two rows
\[
 \{(p+a)/2,(q+a)/2\},\quad
 \{(p+b)/2,(q+b)/2\},\quad
 \{(p+c)/2,(q+c)/2\}.
\]
The six seed pairs \((p,a),(q,a),\ldots,(q,c)\) are included in the
candidate-pair count below. Repeated pairwise row amplification gives three
rows of length \(m_t=2^{t-1}+1\) at step \(t\). At each stage it is enough
to ensure that none of the possible cross-row endpoint pairs is a missing
edge. The total number of labelled candidate pairs, including the six seed
pairs, through step \(h\) is at most \(C4^h\).

For any one such labelled pair, its two endpoints are affine forms in the
five inputs. Their coefficient vectors are distinct: the row-base
coefficients on the three anchors \(a,b,c\) differ, whereas the common step
uses only \(p,q\). Seed endpoint forms are distinct coordinate vectors as
well. Every endpoint coefficient vector has coordinate sum \(1\), so two
distinct vectors are linearly independent over \(\mathbb Q\). This gives the
rank-two property. In a fixed-sum family of cross-row witnesses, at most
one pair has equal numeric endpoints, while every interior sum has at least
two witnesses; this is the diagonal exception in the row-amplification lemma.

For a fixed labelled pair, choose a nonsingular \(2\times2\) column minor of
its two coefficient vectors. Fix the other three inputs. After clearing the
dyadic denominator, the first endpoint ranges over
\(\lambda P+\mu P+c\), with integers \(|\lambda|,|\mu|\le2^h\). If both
coefficients vanish this range has size one. Otherwise, since \(P\subseteq
R_0\), its size is at most \(|\lambda R_0+\mu R_0|\). To apply Bukh's
Theorem 3, compress \(R_0\subset\mathbb Z^d\) into an exact finite additive
integer model: translate its coordinates into a bounded nonnegative box and
encode by a sufficiently large radix. Choose the radix larger than the
maximum absolute digit in the difference of any two encoded sums
\(\lambda x+\mu y\) under consideration. This preserves \(|R_0+R_0|\) and
all the cardinalities \(|\lambda R_0+\mu R_0|\). Bukh's theorem gives
\[
 |\lambda R_0+\mu R_0|\le r\,K^{c_1h}
 \tag{4}
\]
for an absolute \(c_1\), using (1). This is the upper-bound direction of
Bukh's theorem; see [*Sums of dilates*, Theorem 3](https://arxiv.org/abs/0711.1610).

For a fixed first-endpoint value, \(H_j\) has at most \(B\) possible second
endpoints. The rank-two minor makes the map from the two varying inputs to
the ordered endpoint pair injective. Consequently, for one labelled
candidate pair, the number of five-tuples that realize a missing edge is at
most \(|P|^3 B r K^{c_1h}\). Summing over the candidate pairs and adding at
most \(10|P|^4\) tuples with repeated inputs gives
\[
 C4^h B r K^{c_1h}|P|^3+10|P|^4.
 \tag{5}
\]
By (3), \(|P|\ge r/(2K^h)\) once \(r\) exceeds the threshold below.
Therefore (5) is less than \(|P|^5\) whenever
\[
 r>C_2(B+1)4^hK^{c_2h}
 \tag{6}
\]
for sufficiently large absolute \(C_2,c_2\). A distinct five-tuple then
exists for which no candidate pair is omitted. The row lemma places the full
AP of length \(m_h=2^{h-1}+1\) in \(F_{s+h}\).

### Carrying the AP through the tail

Suppose \(F_j\) contains all but \(q\) points of the AP
\(x_t=x_0+t\delta\), \(0\le t<m\), with \(\delta\ne0\). Trim \(2q+2\)
positions at each end. Every remaining target \(x_t\) has symmetric
candidate pairs \(\{x_{t-r},x_{t+r}\}\). In a dyadic band at distance
\(t\in[s,2s)\) from the nearer end, start at \(s=2q+2\) and double \(s\)
from band to band. There are \(s\) such disjoint pairs with endpoints in a
window of at most \(4s+O(1)\) AP positions; at most \(q\) are destroyed by
source holes. Thus at least \(s-q\ge s/2\) surviving pairs remain. If \(x_t\)
is omitted from \(F_{j+1}\), every surviving pair is an edge of \(H_j\).
The induced missing graph on the window has at most \(O(Bs)\) edges, and
distinct labels \(x_t\) consume disjoint pairs because each pair has a unique
midpoint. Hence each band contains only \(O(B)\) omitted labels. There are
\(O(\log(2m))\) bands.

It follows that one can take a central AP in the next layer with
\[
 m_{j+1}\ge m_j-4q_j-4,\qquad
 q_{j+1}\le C_3B\log(2m_j),
 \tag{7}
\]
where \(q_j\) is the number of holes in the current AP. Starting from the
full AP at layer \(s+h\), all later hole counts are at most
\(C_3B\log(2m_h)\), and each transition loses at most
\(O(1+B\log(2m_h))\) positions. There are at most \(T\le K-1\)
transitions. Choosing \(h\) so that
\[
 2^{h-1}>C_5K(1+B\log(2^{h+1}))+K
 \tag{8}
\]
for a sufficiently large absolute \(C_5\) leaves more than \(K\) actual AP
points in the terminal layer, contradicting \(|F_T|=\alpha_T\le K\).
Such \(h\) exists with \(h=O(\log(2K+B))\): take a sufficiently large
absolute multiple of \(\log_2(2K+B+2)\).

If the suffix after layer \(s\) has fewer than \(h\) transitions, (2),
started from all of \(F_s\), and \(|F_T|\le K\) give
\(b\le(K+h)K^h\). If it has at least \(h\) transitions, choose \(h\) as
above. If \(r\) exceeded (6), amplification and tail propagation would
contradict (8); hence \(r\le C_2(B+1)4^hK^{c_2h}\). By (1),
\[
 b\le K^{c_0}r\le C(B+1)4^hK^{O(h)}.
\]
Since \(F_0\) is no larger than the maximum layer \(b\), taking logarithms
and using \(h=O(\log(2K+B))\) proves the theorem. The cases \(T=0\) or
\(K=1\) are immediate from \(|F_T|=\alpha_T\).

The same estimate holds for the whole guarded host: its size is at most
\((T+1)b\le Kb\), and the guard makes \(K\) its actual independence
number.

**Orientation variant.** It suffices that each missing-pair graph
can be oriented with outdegree at most \(B\), in particular that it
is \(B\)-degenerate. In the tuple count, sum separately over the two
possible orientations of a labelled pair and condition on its tail
endpoint. The same dilate bound applies to either endpoint, changing
the estimate by at most a factor of two. In each AP band its induced
missing graph still has at most \(B\) times the number of vertices
edges, by charging each edge to its tail. All other bounds are unchanged.

## Large omission count with bounded missing degree

The theorem is genuinely different from an absolute omission-count bound.
For an explicit vector example, let
\[
 B_d(R)=\{x\in\mathbb Z^d:\|x\|_2^2\le R\},\qquad
 F_0=\{(2x,0):x\in B_d(2^d)\setminus\{0\}\}
 \cup \{(0,2x):x\in B_d(2^d)\setminus\{0\}\}\subset\mathbb Z^{2d}.
\]
All \(F_0\) points have the same parity. Among their integral midpoint
pairs, omit exactly the cross-pair \(\{(2x,0),(0,2x)\}\) for each
nonzero \(x\); keep every other midpoint at the first transition, then run
full midpoint closure. The omitted graph at the first layer is a matching,
so has maximum degree \(1\), and later layers have no omissions (the final
layer has no available midpoint pair). Its omission count is
\(|B_d(2^d)|-1=\exp(\Theta(d^2))\), since each omitted midpoint \((x,x)\)
comes from a unique cross pair.

At layer zero the retained graph is a complete graph minus a matching, so
\(\alpha_0=2\); at later full-closure layers, \(\alpha_i\le2^{2d}\) by
parity classes. Squared norm drops by at least one at each midpoint
transition, so the depth is at most \(4\cdot2^d\). Thus \(K=\exp(O(d))\),
while the absolute omission count is superpolynomial in \(K\). The usual
large-radix guarded realization embeds this finite vector chain into positive
integer labels without changing its midpoint relations.

