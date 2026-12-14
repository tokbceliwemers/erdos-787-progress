# Adaptive witness packing in progression cores

Let \(A\) be a nonempty finite subset of a torsion-free abelian group, and
let \(M(A)\) be the largest size of a subset with no sum of distinct
members in \(A\). Write \(n=|A|\), \(k=\max(2,M(A))\), and
\(K=|A+A|/n\). Put \(F=1+\log(3K)\log\log(9K)\). Then
\[
 \log n\ll F^3\log(2F)\log(2k).
 \tag{1}
\]
In particular, if \(K\le k^{C_0}\) for a fixed \(C_0\), then
\[
 \log n\ll_{C_0}
    (\log(2k))^4(\log\log(3k))^4,
 \qquad
 M(A)\ge \exp\!\left(c_{C_0}
    \frac{(\log n)^{1/4}}{\log\log n}\right)
 \quad(n\text{ sufficiently large}).
 \tag{2}
\]
This is a lower bound beyond every fixed power of \(\log n\) for
polynomial-doubling hosts, not for unrestricted hosts. The proof extends
the [packing argument for proper progressions](dense_box_model_reduction.md#4-a-dense-progression-core-can-control-external-witnesses-by-packing).
It removes the properness assumption by making each rank reduction cost
only one power of the current dilation scale.

## 1. Packing with an arbitrary coordinate map

Suppose \(S\subseteq A\cap(c+\Phi(B\cap\mathbb Z^d))\) is nonempty, where
\(B=\prod_{i=1}^d[-L_i,L_i]\) has positive integer half-widths and
\(\Phi:\mathbb Z^d\to G\) is additive, not assumed injective. Define
\[
 s=|S|,\qquad V=\prod_i(2L_i+1),\qquad H=|A+S|,\qquad
 \Delta=\log_2(4HV/s^2).
\]
Then, for \(d\ge1\),
\[
 \log s\ll
 \big((d+1)\Delta+d^3\log(2d)\big)\log(2k).
 \tag{3}
\]
Rank zero is a singleton. Here \(V\) is the number of coordinate
vectors, not the cardinality of their image; in particular \(V,H\ge s\).
The host \(A\) remains fixed throughout the argument.

Work at the current rank \(r\ge1\), writing \(s,V,H,\Delta,B,c,\Phi\)
for the current data. Set
\[
 t=4+\lceil\Delta/r\rceil,\qquad q=2^t,\qquad N_i=2L_i+1.
\]

**Wide and proper.** Assume \(N_i\ge q\) for every \(i\) and \(\Phi\)
is injective on \((q+1)B\cap\mathbb Z^r\). Partition the \(i\)th
integer interval into successive blocks of \(w_i=\lceil N_i/q\rceil\)
points, allowing the last block to be shorter. There are at most
\(q^r\) product cells, each with at most \((2/q)^r V\) coordinate
points. If \(s\ge4q^r k^t\), the cells containing more than \(2k^t\)
preimages of \(S\) contain at least \(s/2\) such preimages. There are
therefore at least \(s q^r/(2^{r+1}V)\) of these cells.

For each such cell let \(C\) be its closed coordinate box and set
\[
 A_h=A\cap\big(2^h c+\Phi(2^h C\cap\mathbb Z^r)\big),\qquad
 m_h=|A_h|.
\]
If two vertices in \(A_h\) conflict, their witness belongs to \(A_{h+1}\)
by convexity of \(C\). For a fixed vertex each witness accounts for at
most one neighbor, so greedy coloring gives \(m_h\le k(m_{h+1}+1)\).
If \(m_t=0\), this implies \(m_0\le k+\cdots+k^t\le2k^t\), contrary
to the choice of cell. Choose \(z_C\in A_t\) in each cell.

Keep a largest class of cell indices modulo three in each coordinate.
Preimages of the \(z_C\)'s, taken in their \(q\)-dilated cells, differ
by more than \(2L_i\) in some coordinate for every retained pair:
there are at least two intervening blocks in that coordinate, and
\(q w_i\ge N_i\). Thus their translates of \(B\) are disjoint.
The translates \(z_C+S\) are disjoint in \(G\) as well: a collision
would give two distinct preimages in \((q+1)B\cap\mathbb Z^r\) under
the same map \(x\mapsto(q+1)c+\Phi(x)\). Counting these translates gives
\[
 H/s\ \ge\ (s/V)(q/6)^r/2 .
\]
But \(q^r\ge16^r2^\Delta\) and \(2^\Delta=4HV/s^2\), so the right hand
side is strictly greater than \(H/s\). Consequently, in this case
\(\log_2 s< 2+t(r+\log_2 k)\).

**A short side.** If some \(N_i<q\), choose one preimage per point
of \(S\) and keep a largest slice with fixed \(i\)th coordinate.
The new subset \(S'\) has \(s'\ge s/N_i\); absorb the fixed coordinate
into \(c\). The new model has rank \(r-1\), \(V'=V/N_i\), and
\(H'\le H\). Thus \(\Delta'\le\Delta+\log_2 N_i\le\Delta+t\), and
the loss in \(\log_2 s\) is at most \(t\).

**A short relation.** In the remaining case \(\Phi\) is not injective
on \((q+1)B\cap\mathbb Z^r\). There is a nonzero primitive vector
\(v\in 2(q+1)B\cap\mathbb Z^r\) in its kernel: take a difference of
colliding points and divide its coordinates by their gcd, using
torsion-freeness. Let \(\pi\) be projection along \(\mathbb R v\).
Because \(v\) extends to a lattice basis, \(\Lambda'=\pi(\mathbb Z^r)\)
is a full lattice in dimension \(r-1\), and \(\Phi\) factors through an
additive map \(\Phi':\Lambda'\to G\).

The new body \(B'=\pi B\) still models all of \(S\). Each point
of \(B'\cap\Lambda'\) has an integral lift in \(B+[-v/2,v/2]\): start
with an integral lift and a real lift in \(B\). If their difference
is \(\lambda v\), subtract \(m v\) from the integral lift, where \(m\)
is a nearest integer to \(\lambda\).
In the norm with unit ball \(B\), \(\|v\|_B\le2(q+1)\). Cover the segment
\([-v/2,v/2]\) by \(O(q)\) translates of \(B\), for example by
subdividing it into \(O(q)\) segments of length at most \(1\) in that
norm. Thus \(B+[-v/2,v/2]\) is covered by \(O(q)\) translates of
\(2B\), each containing at most \(\prod_i(4L_i+1)\le2^r V\)
integer vectors. In particular,
\[
 |B'\cap\Lambda'|\ll q\,2^r V.
 \tag{4}
\]
By [van Hintum–Keevash's discrete John theorem, Theorem 1.1 and its
proof](https://doi.org/10.1017/S0963548324000051), the lattice points
of a symmetric convex body in dimension \(m\) are covered by a
symmetric integer-coordinate box in a lattice basis (restricting to
their span if needed), of size at most
\(\exp(O(m\log(2m)))\) times their count. Apply this inside
\(\Lambda'\), not in \(G\), then compose the resulting coordinate
map with \(\Phi'\). The new model has rank at most \(r-1\) (discard
fixed coordinates), preserves \(S,H\), and satisfies
\(\Delta'\le\Delta+t+O(r\log(2r))\) by (4).
If \(r=1\) the projected model is just a singleton.

**Iteration.** Every rank decrease \(r\mapsto r'\) consequently
satisfies
\[
 (r'+1)\Delta'
 \le r\big(\Delta+5+\Delta/r+O(r\log(2r))\big)
 \le (r+1)\Delta+O(r^2\log(2r)).
\]
Write \(\mathcal L=(d+1)\Delta_{\rm initial}+C d^3\log(2d)\)
with a sufficiently large absolute \(C\). At all stages
\((r+1)\Delta\le\mathcal L\), and at positive ranks
\(t\le5+\mathcal L/(r(r+1))\). The total loss of \(\log_2 s\) at
short-side steps is at most \(5d+\mathcal L\) by telescoping.
At termination either \(s\le1\) or the wide-and-proper case gives
\(\log_2 s<2+t(r+\log_2 k)\ll\mathcal L\log(2k)\). This proves (3).

## 2. From convex progressions to coordinate boxes

Let \(P=\Psi(D\cap\Lambda)\) come from an origin-symmetric convex
body \(D\) in dimension \(d\), a full lattice \(\Lambda\), and an
additive map \(\Psi:\Lambda\to G\). There is an integer-coordinate
box whose image contains \(P\), with rank at most \(d\) and at most
\(\exp(O(d^2))|P|\) coordinate points. The asserted size is of the
box, not just its image.

To prove this, at a stage of dimension \(r\) where the map is not
injective on \(D\cap\Lambda\), find a primitive kernel vector
\(v\in 2D\cap\Lambda\) and project along it. The same lift argument
as above shows that every point of the projected body in the
projected lattice comes from \(D+[-v/2,v/2]\subseteq2D\).
The new image contains the old one and is contained in
\(\Psi(2D\cap\Lambda)\). Moreover
\[
 |\Psi(2D\cap\Lambda)|\le4^r|\Psi(D\cap\Lambda)|.
\]
Indeed, separate the lattice points of \(2D\) into the \(4^r\)
classes modulo \(4\Lambda\). In one nonempty class fix a
representative \(u\). Any other point \(x\) of that class has
\((x-u)/4\in D\cap\Lambda\), so its image lies in
\(\Psi(u)+4\Psi(D\cap\Lambda)\), where \(4\) denotes scalar dilation.
After at most \(d\) projections the map is injective on the current
body's lattice points and those lattice points number at most
\(\exp(O(d^2))|P|\). Apply discrete John in this lattice once,
then compose with the current map. This gives the desired box.

## 3. The doubling consequence and the unrestricted obstacle

By [Raghavan's Freiman–Ruzsa theorem, Theorem 1.4](https://arxiv.org/html/2512.11217v2),
\(A\) is covered by \(\exp(O(F))\) translates of a convex coset
progression \(P\) of rank \(d=O(F)\), with
\(|P|\le n\exp(O(F))\). Its finite subgroup part is trivial here.
Take \(S\) to be the intersection of \(A\) with a translate
meeting it in the most points. Then \(s\ge n\exp(-O(F))\) and
\(H\le Kn\). Section 2 gives a model of \(S\) with
\(V\le n\exp(O(F+d^2))\). Thus \(\Delta\ll F+d^2\), and
(3), or the trivial rank-zero bound, proves (1). If \(K\le k^{C_0}\),
then \(F\ll_{C_0}\log(2k)\log\log(3k)\). Substitution gives the
first inequality in (2), and \(\log\log(3k)=O(\log\log n)\) for
large \(n\) gives the second.

Large global doubling does not imply that the sum-conflict structure
is diffuse. For any nonempty finite \(T\subset\mathbb R_{>0}\), form
the union of \(T\times\{0\}\) and \(\{0\}\times T\) in \(\mathbb R^2\).
Sums of points from different axes have no witness in the union,
so its independence number is exactly \(2M(T)\); all \(|T|^2\)
cross sums are distinct, so its doubling is at least \(|T|/2\).
The construction works in \(\mathbb R\) as well by choosing
\(\lambda>0\) outside the finite set of exceptional parameters for
the map \((x,y)\mapsto x+\lambda y\) to be injective on the union
and its sumset. Taking a small-\(M(T)\) family from
[Ruzsa's construction](https://doi.org/10.1007/s11139-005-0826-4)
then shows that polynomial doubling of \(A\) cannot be deduced
just from small \(M(A)\).

In (3) the quantity needed is the mixed sumset \(|A+S|\), rather
than small doubling of \(S\) alone. A core found using additive
energy need not have small mixed sumset with \(A\). Extending the
argument to arbitrary \(A\) requires a way to restrict the host
without losing its relevant witnesses, or another bound on the
translates of \(S\) arising specifically from those witnesses.

## 4. A quantitative target for localization

Finding a large structured core is not the missing step. If \(n\ge2k\),
Turán's theorem gives at least \(n^2/(2k)\) ordered conflict pairs.
Their sums range over at most \(n\) witnesses, so Cauchy–Schwarz
gives additive energy at least \(n^3/(4k^2)\). The polynomial
[Balog–Szemerédi–Gowers theorem](https://arxiv.org/abs/2308.10245),
and the usual sum–difference inequality, therefore give
\(U\subseteq A\) with \(|U|\ge n/k^{O(1)}\) and
\(|U+U|\le k^{O(1)}|U|\). This controls \(U+U\), not the
successive conflict witnesses used in the proof of (3).

Here is one sufficient localization target. Find \(D\subseteq A\)
such that, for fixed \(a\ge1\) and \(C\), all three quantities
\[
 \log(n/|D|),\qquad \log(2|D+D|/|D|),\qquad \log(2+L)
 \tag{5}
\]
are at most \(C(\log(2k))^a\), where \(L\) is the maximum degree of
the graph on \(D\) consisting of conflicts whose witnesses lie in
\(A\setminus D\). For any set that is sum-avoiding in \(D\), greedy
coloring the omitted-conflict graph yields a subset of at least a
\(1/(L+1)\) fraction that is sum-avoiding in \(A\).
Thus \(M(D)\le k(L+1)\). Applying (1) to \(D\) would give
\[
 \log n\ll_{a,C}(\log(2k))^{4a}(\log\log(3k))^4,
\]
an unrestricted lower bound on \(g(n)\) beyond every power of
\(\log n\). The [dyadic localization barrier](dyadic_localization_barrier.md#4-large-low-doubling-subsets-omit-many-conflicted-pairs)
rules out (5) for every fixed \(a<2\): in the Ruzsa tower,
any subset of size \(n^{1-o(1)}\) and doubling \(n^{o(1)}\)
omits \(n^{2-o(1)}\) ordered conflict pairs. The example does not
settle the target with \(a\ge2\).
The [witness escape filtration](witness_escape_filtration.md) gives a
version based on the total number of omitted conflicts rather than
their maximum degree. It also exhibits successive large escaping
witness sets in a common progression without assuming small doubling
of \(A\).
