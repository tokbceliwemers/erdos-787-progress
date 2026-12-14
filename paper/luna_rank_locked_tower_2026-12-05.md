# A rank-locked Ruzsa tower with distinct-summand gadgets

## Statement and scope

For each \(d\ge3\), let \(R=2^d\) and start with the guarded
carry-free Ruzsa tower in
[`luna_thinning_sparse_chart_obstruction_2026-12-05.md`](luna_thinning_sparse_chart_obstruction_2026-12-05.md).
After adding all normalized anchors
\[
 (2^i,2^i(c+u)),\qquad 0\le i\le R,
 \quad u\in[-5,5]^d\cap\mathbb Z^d,
 \tag{1}
\]
and the distinct-summand arithmetic gadgets below, obtain a positive
integer host \(A^\sharp_d\) with
\[
 \log|A^\sharp_d|=\tfrac12(\log2)d^2+O(d\log d),
 \qquad \log M(A^\sharp_d)=\Theta(d).
 \tag{2}
\]
The added vertices number only \(\exp(O(d))\). Every injective
actual-sum-preserving vector model of the **whole** augmented host has
rank one: all images lie in the linear span of the image of \(1\).

Consequently, an exact model with no deletions cannot satisfy the
one-large-flat tame condition with \(m=O(\log M)\) lattice pieces and
polynomially many holes: on a line the preceding line-cap theorem
forces \(|A^\sharp_d|\le M(A^\sharp_d)^{O(1)}\), contradicting (2).
This is an obstruction to exact re-modeling of the full host, not a
counterexample to the square-root order. Removing gadget vertices can
remove the rank-locking relations.

## The augmented carry-free tower

Use the original balls and translation
\[
 B_s=\{u\in\mathbb Z^d:\|u\|_2^2\le s\},\qquad
 c=(4R+1,\ldots,4R+1),\qquad
 \widetilde A_i=\{(2^i,2^i(c+u)):u\in B_{R-i}\}.
 \tag{3}
\]
Add the anchors (1), even in grades where an anchor is outside the
original ball. There are at most \((R+1)11^d=\exp(O(d))\) anchors.
Every coordinate of every vector in the tower or anchor set lies in
\([1,D]\), where
\[
 D=2^R\max(5R+1,4R+6).
\]
Take \(Q=2D+1\) and use the base-\(Q\) map
\[
 \Phi_Q(g,x)=gQ^d+\sum_{j=0}^{d-1}x_jQ^j.
 \tag{4}
\]
All two-point sums of tower/anchor vectors have coordinate digits at
most \(2D<Q\), so uniqueness of base expansion makes (4) an exact
positive Freiman realization for every host triple among these
vectors.

Let \(A_{\max}\) be the largest unscaled value of (4) on this finite
vector set. Choose a prime \(P>A_{\max}+5\) with
\(\log P=O(\log A_{\max})\), available by Bertrand's postulate, and
scale every tower and anchor value by \(P\). In particular each
integer anchor has the form
\[
 a=P a_0,\qquad 1\le a_0<P.
 \tag{5}
\]
Since \(\log Q=O(R)\), every \(a_0\) and \(P\) has bitlength
\(O(dR)=\exp(O(d))\).

## A distinct-summand addition-chain gadget

For every integer \(N\ge2\) there is a list of \(O(\log N)\)
positive integers containing \(1,2,3,4,5,N\), with distinct-summand
addition equations among the listed values that force
\[
 f(j)=jv\quad (j\text{ on the list}),\qquad v=f(1),
 \tag{6}
\]
for every map preserving those actual sums. The base equations are
\[
 1+2=3,\quad 1+3=4,\quad 1+4=5,\quad 2+3=5.
 \tag{7}
\]
They force \(f(2)=2f(1)\), then the values at \(3,4,5\).

To extend a known triple \((n-1,n,n+1)\), the three distinct-summand
equations
\[
 2n-1=(n-1)+n,\quad
 2n=(n-1)+(n+1),\quad
 2n+1=n+(n+1)
 \tag{8}
\]
force the triple centered at \(2n\). For \(n\ge3\), add
\[
 2n+2=(2n-1)+3
 \tag{9}
\]
to obtain the triple centered at \(2n+1\). The sole initial case
\(n=2\) is covered by \(6=2+4\). For \(N\ge6\), start at the
center 2 or 3 according as the leading binary digits of \(N\) are
10 or 11 (both triples are already in (7)), then follow the remaining
bits: a 0 uses (8), and a 1 uses (8)–(9), with the stated \(n=2\)
exception. This uses at most four new values per bit and proves (6);
all summands in (7)–(9) are distinct.

For each anchor \(a=Pa_0\), add two chains:

1. Apply the gadget to \(a_0\). All its values are at most
   \(a_0+1<P\), hence are not divisible by \(P\). Indeed
   \(a_0\ge Q^d>5\), and the prefix construction stays at most one
   above its target.
2. Include the scaled copy of (7), giving the base
   \(a_0,2a_0,\ldots,5a_0\), and apply the same binary-prefix
   construction to multiplier \(P\). This
   forces \(f(Pa_0)=P f(a_0)=Pa_0 f(1)\). Its intermediate values
   are \(r a_0\) with \(1\le r\le P+1\); since \(P\) is prime and
   \(a_0<P\), the only one divisible by \(P\) is the final anchor
   value \(P a_0\).

Every anchor is therefore tied to the same \(v=f(1)\), using
\(O(\log a_0+\log P)=O(dR)\) additional vertices. Across all anchors
this is \(O((R+1)11^d dR)=\exp(O(d))\) vertices. All added values
are positive, and every gadget relation uses distinct summands.

The residue condition also protects a lower independence certificate.
Every original tower point and every anchor is a multiple of \(P\);
all non-anchor gadget values are not. The center chain
\[
 I=\{P\Phi_Q(2^i,2^ic):0\le i\le R\}
 \tag{10}
\]
is independent in the augmented host. Two distinct selected centers
have different grades, whose sum \(2^i+2^j\) is not a power of two;
no tower or anchor can be their sum. Their sum is divisible by \(P\),
so it cannot be a non-anchor gadget value. Thus
\[
 R+1\le M(A^\sharp_d)
 \le M(P\Phi_Q(\widetilde A))+|A^\sharp_d\setminus
       P\Phi_Q(\widetilde A)|
 \le R2^d+1+|A^\sharp_d\setminus P\Phi_Q(\widetilde A)|
 \le \exp(O(d)).
 \tag{11}
\]
The upper bound uses the original layer/parity clique cover and the
elementary fact that adding \(g\) vertices increases \(M\) by at
most \(g\). Hence \(\log M(A^\sharp_d)=\Theta(d)\). The added
vertices are \(\exp(O(d))\), negligible beside the tower size
\(\exp(\tfrac12(\log2)d^2+O(d\log d))\), proving (2).

## Rank locking by decreasing squared norm

Let \(f\) be any map on \(A^\sharp_d\) preserving every actual
relation \(x+y=z\) with distinct \(x,y\in A^\sharp_d\) and
\(z\in A^\sharp_d\). The gadgets force every anchor image to be an
integer multiple of \(v=f(1)\). For each grade \(i\), write
\[
 X_i(u)=P\Phi_Q(2^i,2^i(c+u)).
\]
We prove by induction on \(\|u\|_2^2\) that every original tower
vertex \(X_i(u)\), \(u\in B_{R-i}\), also maps into \(\mathbb Z v\).
The case \(\|u\|_\infty\le5\) is an anchor. Otherwise choose
\(j\) with \(|u_j|\ge6\), put
\[
 h=2\operatorname{sgn}(u_j)e_j,
 \qquad z_\ell\in\{0,1\},\quad z\equiv u\pmod2.
 \tag{12}
\]
Then \(z\) and \(z+h\) are anchors in grade \(i\), and
\[
 \|u-h\|_2^2=\|u\|_2^2-4|u_j|+4<\|u\|_2^2.
 \tag{13}
\]
Also \(\|z\|_2^2<\|u\|_2^2\) and
\(\|z+h\|_2^2<\|u\|_2^2\): in coordinate \(j\) the latter has
absolute value at most \(3\), while \(|u_j|\ge6\), and in all
other coordinates the parity representative has absolute value no
larger than \(u_\ell\). The pairs \((u,z)\) and
\((u-h,z+h)\) are distinct pairs; in coordinate \(j\),
\(|u_j-z_j|\ge6\) whereas \(|2h_j|=4\), so \(u-h\ne z+h\).

The parity condition makes
\(w=(u+z)/2=(u-h+z+h)/2\) integral. Strict convexity gives
\[
 \|w\|_2^2
 =\frac{\|u\|_2^2+\|z\|_2^2}{2}
   -\frac{\|u-z\|_2^2}{4}
 <\|u\|_2^2,
\]
so integrality implies \(\|w\|_2^2\le R-i-1\). In particular,
\(i<R\) and the common successor \(X_{i+1}(w)\) lies in the
original tower. The two exact actual-sum equations are
\[
 X_i(u)+X_i(z)=X_{i+1}(w)
             =X_i(u-h)+X_i(z+h).
 \tag{14}
\]
Every supporting point other than \(X_i(u)\) has smaller squared
norm or is an anchor, so induction and (14) force \(f(X_i(u))\in
\mathbb Z v\). This proves the induction. All added gadget points
also map into \(\mathbb Z v\) by their chains. If \(f\) is
injective, \(v\ne0\); consequently every injective actual-sum-
preserving vector model of \(A^\sharp_d\) lies on one linear line.

## Consequence and limitation

In any such exact model, a local tame flat containing at least two
host points must contain their line, hence contains the origin and
the entire host. If its line sections have \(m=O(\log k)\) affine-
lattice pieces with \(\eta\le k^{O(1)}\) holes, the through-origin
line cap from
[`luna_two_lattice_successor_2026-12-05.md`](luna_two_lattice_successor_2026-12-05.md)
gives \(|A^\sharp_d|\le k^{O(1)}\). This contradicts
\(\log|A^\sharp_d|=\Theta(d^2)\) and \(\log k=\Theta(d)\).

The obstruction is intentionally exact-model only. It does not
survive deleting gadget vertices: deletion may remove the addition
chains and the two-pair rank-locking equations, and hence permit a
higher-rank model. Nor does it give \(\log|A|/(\log M(A))^2\to\infty\);
(2) remains on the Ruzsa square-root scale.

## General endpoint-preserving rank-one / small-height reduction

The tower is not needed for this reduction. Let \(A\subset\mathbb R_{>0}\)
be finite, \(n=|A|\), and \(k=M(A)\). There is a positive integer set
\(B\) with the same distinct-pair addition graph as \(A\), and a positive
integer host \(A^*\supseteq P B\), such that
\[
 |B|=n,\qquad \log\max B=O(k^2),\qquad
 k\le M(A^*)\le O(k^3),\qquad
 \log\max A^*=O(k^2),\qquad |A^*\setminus PB|=O(k^3).
 \tag{15}
\]
Every additive map of \(A^*\) into a \(\mathbb Q\)-vector space sends all
of \(A^*\) into the line generated by the image of \(1\); for an injective
map this is a rank-one model. Here “additive map” means it preserves every
internal equation \(x+y=z\) with distinct \(x,y\in A^*\); it need not
preserve nonrelations. Thus the unrestricted size inequality is
equivalent, up to constants, to proving it for these endpoint-preserving,
small-height, rank-locked hosts. This is a reduction, not a bound for that
subclass.

### Bounded integer coordinates preserving every endpoint

Choose a maximum independent set \(I=\{b_1,\ldots,b_k\}\). It is maximal.
For each \(a\notin I\), repeatedly choose \(b_j\in I\) with
\(x+b_j\in A\), starting at \(x=a\), until reaching \(b_*\in I\).
Each step is a genuine distinct-summand relation, increases the positive
real value, and visits a new host point, so the path has at most \(n-1\)
steps. Fix one such path and define its coefficient vector
\[
 c_a=e_{b_*}-\sum_{s=1}^{t}e_{b_{j_s}}\in\mathbb Z^k;
 \qquad c_{b_i}=e_{b_i}.
 \tag{16}
\]
Then \(\|c_a\|_\infty\le n\), \(\|c_a\|_1\le n\), and
\(c_a\cdot(b_1,\ldots,b_k)=a\). Importantly, different chosen paths need
not give equal formal vectors: the next LP imposes all needed relation
equalities explicitly.

In variables \(z\in\mathbb R^k\), impose \(z_i\ge1\), and for every
\(a\in A\), every distinct \(a,b\in A\), and every \(c\in A\), impose
the sign of respectively
\[
 c_a\cdot z,\qquad (c_a-c_b)\cdot z,\qquad
 (c_a+c_b-c_c)\cdot z
 \tag{17}
\]
to agree with the sign of \(a\), \(a-b\), and \(a+b-c\). Encode a
nonzero sign by the corresponding signed linear form \(\ge1\), and encode
zero by equality to zero. The original anchor vector \((b_i)\), scaled by
a sufficiently large positive real, is feasible: there are finitely many
nonzero values in (17), so their minimum absolute value is positive.
Every coefficient in these integer constraints has absolute value at most
\(3n\).

The feasible polyhedron is pointed by \(z_i\ge1\). Minimizing
\(\sum_i z_i\) attains a minimum, and its minimizing face is bounded
(the coordinates are positive); choose an extreme point \(z\) of that
face. It is a vertex of the feasible polyhedron, so \(k\) independent
active rows form an integer matrix \(D_0\) with entries bounded by
\(3n\) and right-hand side in \(\{0,1\}^k\). Put
\(\Delta=|\det D_0|\). Cramer's rule gives
\[
 u_i:=\Delta z_i\in\mathbb Z_{>0},\qquad
 u_i\le k!(3n)^{k-1},
 \tag{18}
\]
since a numerator determinant has one column bounded by \(1\) and the
other \(k-1\) columns bounded by \(3n\). Define \(q(a)=c_a\cdot u\).
Then \(q(a)\) is a positive integer, and (17) preserves the exact signs
of all values, differences, and distinct-pair sum tests. Hence \(q\) is
injective and the graph on \(B=q(A)\) is exactly the graph on \(A\),
including all nonrelations. Moreover
\[
 \max B\le n\,k!(3n)^{k-1},\qquad
 \log\max B=O(k\log(nk))=O(k^2).
 \tag{19}
\]
For the last equality, the elementary greedy bound \(n\le2^k-1\)
suffices. Repeatedly select the largest remaining \(x\), keep it, and
delete it together with all remaining \(y\) for which \(x+y\in A\).
The kept set is independent. If \(r\) vertices were deleted before a
step, each newly deleted neighbor \(y\) maps injectively to its witness
\(x+y\in A\); this witness is larger than \(x\), hence was already
deleted. So the new block has at most \(r+1\) elements and the total
deleted count updates as \(r\mapsto2r+1\). After \(t\le k\) choices,
\(n\le2^t-1\le2^k-1\).

### Prime-separated anchor chains

Let \(H=\max B\), choose a prime \(H+5<P\le2(H+5)\) by
Bertrand's postulate, and take \(PB\) as the original part of \(A^*\).
Write \(\beta_i=q(b_i)\) for the compressed anchors. For each
\(\beta_i\), add the distinct-summand binary addition chain from the
preceding section for \(\beta_i\), and also its scaled copy on
\(\beta_i,2\beta_i,\ldots,5\beta_i\) followed by the same chain for
multiplier \(P\). (If \(\beta_i=1\), the first chain is trivial.) The
base equations force \(f(2)=2f(1)\) and then \(f(j)=jf(1)\)
for \(j=3,4,5\); binary-prefix steps use (8), and the bit-1 step uses
(9), except from center 2 where one uses \(6=2+4\). Thus every
actual chain equation has distinct summands and forces
\(f(P\beta_i)=P\beta_i f(1)\). Each chain uses \(O(\log(H+P))=O(k^2)\)
vertices, so at most \(O(k^3)\) new vertices are added.

Every non-anchor gadget value is not divisible by \(P\): the unscaled
chain values are at most \(\max(5,\beta_i+1)<P\); scaled-chain values are
\(r\beta_i\), \(1\le r\le P+1\), and since \(\beta_i<P\) and \(P\) is prime,
only \(r=P\) is divisible by \(P\), namely the original anchor
\(P\beta_i\). Consequently, for two original points \(Px,Py\in PB\),
their sum is divisible by \(P\) and belongs to \(A^*\) exactly when it
belongs to \(PB\). The induced graph on \(PB\) is unchanged, so
\(k\le M(A^*)\); any independent set in \(A^*\) uses at most \(k\)
original points plus all added points, giving \(M(A^*)\le k+O(k^3)\).
Also \(\max A^*\le(P+1)H=O(H^2)\), proving (15).

Finally, the ascent path (16) remains a chain of actual relations in
\(PB\), because \(q\) preserves every endpoint in (17). In any
additive map \(f\) of \(A^*\), the chains put each anchor \(P\beta_i\) on
\(\mathbb Z f(1)\); propagating backwards along the path puts every
\(Pq(a)\) there. The gadget chains themselves put all added vertices
there as well, proving the rank-one assertion.

For a signed real host, one of its positive and reflected-negative parts
has size at least \((|A|-1)/2\); its independence number is at most
\(M(A)\), since sums within one sign cannot be witnessed in the opposite
sign or at zero. Thus restricting to positive hosts loses only a factor
of two. A uniform \(\log|C|=O((\log M(C))^2)\) theorem for the outputs
\(C=A^*\) would imply the unrestricted square-root-order inequality by
(15) and \(M(A^*)=O(k^3)\); conversely the unrestricted theorem includes
this subclass. The hard size bound remains open even on these outputs.
