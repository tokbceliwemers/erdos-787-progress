# Two-step transport for sparse witness palettes

**Date:** 2026-12-05. This is a quantitative actual-witness lemma for a
large family of independent cores in one positive dyadic band. It uses no
heavy-color assumption: every distinct witness value is retained, even if
its matching consists of one edge. It is a two-step size constraint, not
an extraction of a large independent set across arbitrary layers and not
a solution of the square-root-order problem.

## The transport lemma

Let \(A\subset\mathbb Z_{>0}\) be finite and put
\(k=\max(2,M(A))\). Let \(R>0\), and let
\[
 X=S_1\sqcup\cdots\sqcup S_t\subseteq A\cap[R,2R)
\]
where each \(S_i\) is sum-avoiding relative to the **whole** host \(A\).
Write \(N=|X|\), and define the full internal witness palettes
\[
 W=\{x+y\in A:x,y\in X,\ x\ne y\},\qquad
 W_2=\{u+v\in A:u,v\in W,\ u\ne v\}.
\]
There is an absolute \(C_0\) such that, if
\[
 N\ge C_0\frac{k^3}{\log(2k)},
 \tag{1}
\]
then
\[
 |W|\ge c_0\frac{N\log(2k)}{k},
 \qquad
 |W_2|\ge c_1\frac{N\log^2(2k)}{k^2},
 \tag{2}
\]
for absolute positive constants \(c_0,c_1\). In particular,
\[
 W\subseteq A\cap[2R,4R),\qquad
 W_2\subseteq A\cap[4R,8R),
 \tag{3}
\]
so the second-generation values are actual distinct host vertices in a
strictly higher magnitude band.

### Proof

Consider the conflict graph induced by \(X\), with an edge \(xy\) when
\(x+y\in A\). Every independent set in this graph is independent in
\(A\), so its independence number is at most \(k\). Each witness value
colors a matching: for fixed \(x\) and \(w\), the other endpoint is
uniquely \(w-x\). In \(\mathbb Z\), a triangle is determined by its
three edge-witness values, since
\(2x=(x+y)+(x+z)-(y+z)\). Let \(c_0>0\) be the absolute constant in
the one-block tagged-witness contraction lemma
[tagged_witness_triangle_bound.md, §3, (4)](tagged_witness_triangle_bound.md),
and fix \(C_0\ge\max(4,4/c_0)\). Since \(\log(2k)\le k\), (1) gives
\(N\ge4k^2\). The lemma therefore applies to \(X\), without regard to
how its edges are split among the independent pieces \(S_i\), and gives
\[
 |W|\ge c_0N\log(2k)/k.
\]
By the choice of \(C_0\), this also gives \(|W|\ge4k^2\). Apply
the same one-block lemma to the actual host subset \(W\subseteq A\),
whose independence number is again at most \(k\). This yields
\[
 |W_2|\ge c_0|W|\log(2k)/k
       \ge c_0^2N\log^2(2k)/k^2,
\]
so one may take \(c_1=c_0^2\) after fixing the theorem's constant.
Finally, sums of two distinct points of \([R,2R)\) lie in
\([2R,4R)\), and sums of two distinct points of \([2R,4R)\) lie in
\([4R,8R)\). This proves (3). No formal witness is counted unless its
sum is actually in \(A\), because both applications use the restricted
sumset intersected with \(A\). \(\square\)

### Palette transport across several magnitude bands

For a positive host, use the half-open dyadic bands
\(D_j=[2^j a,2^{j+1}a)\), where \(a=\min A\). Let an arbitrary
actual witness palette \(V\subseteq A\) be supported on at most
\(\ell\) such bands, and set \(q=|V|\). If \(q\ge4\ell k^2\), one
band contains \(V_j\) of size at least \(q/\ell\ge4k^2\). Its
distinct-pair witnesses lie in the next band (D_{j+1}), so the same
one-block lemma gives
\[
 \left|\bigcup_j\{u+v\in A:u,v\in V_j,\ u\ne v\}\right|
 \ge c_0\frac{q\log(2k)}{\ell k}.
\tag{4}
\]
The next bands for distinct \(j\) are disjoint, which is why these
outputs are counted as distinct actual vertices rather than as a sum of
representation counts. This is the palette-only form of the transport
step; it pays explicitly for the number of occupied source bands. These
outputs need not be disjoint from \(V\) if \(V\) itself occupies the
target bands; only disjointness between outputs from distinct source
bands is asserted.

## Sparse-palette interpretation and exact limit

The sets \(S_i\) can be any disjoint independent cores in one band. The
full palette \(W\) then consists precisely of actual cross-core witnesses;
the lemma permits every one of their color classes to be a singleton
matching. It shows that if the union has more than order
\(k^3/\log k\) vertices, low independence cannot be paid for by this
first sparse palette alone: the palette itself must have enough vertices
to trigger a second, logarithmically quantified escape into the next band.
This is a useful transport bound for a proposed palette-or-independent-set
dichotomy, because it does not discard witness vertices after their first
use.

The lemma does **not** imply that \(W_2\) is disjoint from palettes
associated with other source families, nor that vertices of \(W_2\) can be
combined with independent cores from the lower bands. It also has a
polynomial threshold \(N\gtrsim k^3/\log k\); below that scale its second
application need not be available. Thus it does not yet close the gap
between many sparse reflection matchings and the required global
independent set. The constant-thinned Ruzsa example is not contradicted:
its sparse palettes may be transported into later shells, while the
result gives no cross-shell independent selection or upper bound on how
many such shells can occur.
