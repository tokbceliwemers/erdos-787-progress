# Independent sets across small common-energy cuts

Let \(A\) be a finite set of positive reals, \(n=|A|\), and
\(k=\max(2,M(A))\). For sets \(U,V\), write
\[
 E(U,V)=\sum_z r_{U+V}(z)^2,\qquad
 r_{U+V}(z)=|\{(u,v)\in U\times V:u+v=z\}|.
\]
Small \(E(X,A\setminus X)\) limits not only conflicts between
the two sides, but also the damage done by witnesses outside
\(X\) to an independent set inside \(X\). The latter is the
obstacle to simply adding ordinary sum-avoidance bounds for
the parts of a partition.

## A cut bound with an explicit size threshold

Let \(X_1,\ldots,X_r\subseteq A\) be disjoint and nonempty, and put
\[
 E_*=\max_i E(X_i,A\setminus X_i),\qquad Q=128k^2 .
\]
For \(h\ge2\), there are absolute constants \(C_0,C_1\) such that
the following holds. Take an integer \(m_0\le n\) with
\[
 \log m_0\ge C_1 h^{68}(\log(2k))^{16},\qquad
 E_*\le \frac{m_0^4}{C_0 k^{12}n} .
 \tag{1}
\]
Then
\[
 k\ \ge\ h\sum_{i=1}^r
       \#\{j\ge0:m_0Q^j\le |X_i|\}.
 \tag{2}
\]
The first threshold uses [Beker's configuration theorem, Theorem 3.1](https://arxiv.org/html/2501.10203v2).
Any better configuration threshold at density \(k^{-O(1)}\)
can replace it. In particular, using the threshold in the
[conditioned-moment draft](conditioned_moment_configuration_bound.md),
for each fixed \(B>0\) and \(k\le h^B\) one may use
\(\log m_0\ge C_B h^{13}(\log(2h))^9\).

## 1. Two consequences of small common energy

A finite set of positive reals has a positive integer model
preserving order, all its two-sum equalities (including repeated
summands), and all its conflicts. To get one, take coordinates
in a rational basis of its span, approximate the evaluation
form by a rational form off the finitely many hyperplanes of
false equalities, and clear denominators. Thus all energies
and graph conditions below can be considered in the integers.

For \(X\subseteq A\) put \(Y=A\setminus X\), and let
\(e(X,Y;A)\) count ordered pairs in \(X\times Y\) with sum in
\(A\). For \(Z\subseteq X\) let \(e(Z,Z;Y)\) count ordered
distinct pairs in \(Z^2\) with sum in \(Y\). Cauchy–Schwarz gives
\[
 e(X,Y;A)\le \sqrt{n E(X,Y)},\qquad
 e(Z,Z;Y)\le \sqrt{|Z| E(Z,Y)}
            \le \sqrt{|Z| E(X,Y)}.
 \tag{3}
\]
The second inequality follows by summing \(r_{Y-Z}(z)\) over
\(z\in Z\) and using \(E(Y,-Z)=E(Y,Z)\), as is seen by counting
solutions to equal differences.

## 2. Terminals of doubling chains

The number of occupied \(2\)-adic valuations of \(A\) is at
most \(k\). Indeed, choose the largest element in each. The
sum of two representatives has the smaller of their distinct
valuations and is greater than that valuation's representative.
It cannot belong to \(A\). For any nonempty \(P\subseteq A\),
take a largest valuation slice of \(P\) and follow each of its
points along \(x,2x,4x,\ldots\) until the first step leaving
\(P\). These paths cannot collide, since their starting values
are distinct and have the same valuation. In particular,
\[
 |\{x\in P:2x\notin P\}|\ge |P|/k .
 \tag{4}
\]
For a top prefix of \(A\) this also counts points with double
absent from \(A\), by positivity. This gives a shortcut for
the usual unrestricted transfer through a large set whose
doubles are missing; a small-doubling core is not needed to
prove (4).

## 3. Keeping the doubles absent from the entire host

Fix \(X=X_i\), \(Y=A\setminus X\), and a prefix \(P\) of \(X\)
consisting of its \(m\) largest elements, with \(m\ge m_0\).
Since \(m_0\le n\), (1) implies \(E_*\le m^3/(C_0k^{12})\).
Let \(T=\{x\in P:2x\in Y\}\) and \(s=|T|\). We claim that
\[
 |T|\ll k^2+k\sqrt m\, E_*^{1/6}.
 \tag{5}
\]
Assume \(s\ge 4k^2\). In the ambient conflict graph on \(T\)
let \(d_x\) be a vertex degree. Its ordered triangle count is
at least \(\sum_x(d_x^2/k-d_x)\) by applying Turán to each
neighborhood. The average degree is at least \(s/k-1\) by
Turán on \(T\), and Jensen therefore gives \(\gg s^3/k^3\)
ordered triangles. At most \(3s^{3/2}\sqrt{E_*}\) of them have
an edge witnessed in \(Y\), by (3). Every other triangle
\((x,y,z)\) has three witnesses in \(P\) by positivity and
the prefix condition. It gives a mixed additive quadruple
\[
 (2x)+(y+z)=(x+y)+(x+z).
\]
Here \(2x\in Y\) and the other three entries lie in \(P\).
The ordered quadruple determines the ordered triangle, since
\(2x\) determines \(x\). By
Cauchy–Schwarz the number of such quadruples is at most
\(\sqrt{E(P,Y)E(P,P)}\le m^{3/2}\sqrt{E_*}\).
Together the two triangle bounds prove (5). In particular,
\(|T|\le m/(2k)\) once \(C_0\) and \(C_1\) in (1) are large
enough. No terminal in (4) can have its double in \(X\setminus
P\), so at least \(m/(2k)\) vertices of \(P\) have double
absent from \(A\).

Ban any \(m/(4k)\) vertices of \(P\), and let \(Z\) be the
remaining doubles-free set. Then \(s'=|Z|\ge m/(4k)\). It has at
least \((s')^2/(2k)\) ordered distinct conflict pairs in \(A\),
by Turán and \(s'\ge2k\).
By (3) at most \((s')^2/(4k)\) of these pairs have a witness in
\(Y\), for large enough \(C_0\). Every remaining witness belongs
to \(P\): a sum in \(X\) is larger than either positive operand.
Thus
\[
 E(Z,Z)\ge (s')^4/(16 k^2m).
\]
The polynomial [Balog–Szemerédi–Gowers theorem](https://arxiv.org/abs/2308.10245)
and the sum–difference inequality give \(U\subseteq Z\) of
size at least \(m/k^{O(1)}\) with doubling \(k^{O(1)}\).
All constants here are absolute.

The set \(U\) is modeled, after keeping at least half,
by a Freiman \(2\)-isomorphism into an odd cyclic group of
order between \(m/k^{O(1)}\) and \(m k^{O(1)}\), and with
image density \(k^{-O(1)}\). This is the
[embedding used in Beker's Proposition 4.1](https://arxiv.org/html/2501.10203v2#S4).
The configuration threshold in (1) yields \(h\) distinct
generators in that image whose pair midpoints belong to the
image. Pulling them back gives \(h\) points in \(U\) each
pair of which sums to a double of another element of \(U\).
These sums are outside \(A\), so the \(h\) points avoid the
entire host, not just \(X\).

## 4. Make the choices compatible across prefixes and cuts

For each \(i\), discard vertices of \(X_i\) for which the sum of
the following two degrees exceeds \(u=m_0/(64k^2)\):

- the number of their conflict neighbors in \(A\setminus X_i\);
- the number of their conflict neighbors in \(X_i\) whose
  witnesses are in \(A\setminus X_i\).

By (3) there are at most \(2\sqrt{n E_*}/u\le m_0/(64k)\)
such vertices in each part. Now work through the parts, and
in each part through increasing top prefixes of sizes
\(m_0,m_0Q,m_0Q^2,\ldots\), stopping if more than \(k\)
independent vertices have been chosen.

In the current prefix of size \(m\), each old vertex chosen in
a different part forbids at most \(u\) vertices. Each old
vertex chosen in the same part also forbids at most \(u\)
vertices via witnesses outside the part. All other conflicts
with old choices in this part have witnesses in its previous
prefix of size \(m/Q\), since the sum is larger than the old
vertex. For each old vertex there are at most \(m/Q\) such
neighbors. Forbidding the previous prefix itself prevents
reusing vertices. The total number banned, including the
discarded vertices, is at most
\[
 m_0/(64k)+ku+(k+1)m/Q\ \le\ m/(4k),
\]
with the last term omitted on the first prefix of each part.
Section 3 therefore supplies \(h\) new vertices at each step.
This proves (2).

## Consequence and remaining issue

For fixed \(D>0\), suppose \(k\le(\log n)^D\), every
\(|X_i|\ge n/k^D\), and \(E_*\le n^3e^{-L}\) with
\(C_D\log(2k)\le L\le\log n\). One can choose
\(\log m_0\le \log n-L/4+O(\log(2k))\), taking \(h\) of
order \((\log n)^{1/68}/(\log\log n)^{16/68}\) with a
small enough constant to make the configuration threshold at
most \(n^{1/2}\). Each part then provides \(\gg_D L/\log(2k)\)
compatible blocks. In particular
\[
 k\gg_D r L\,
   \frac{(\log n)^{1/68}}{(\log\log n)^{1+16/68}}.
\]
The corresponding estimate with exponents \(1/13\) and
\(1+9/13\) uses the sharper configuration threshold above.

Thus well-separated significant components spend their
independence budgets additively, even when they are not
witness-closed. This does not yet bound the size of a single
strongly coupled component. Nor does small \(M(A)\) alone
provide a partition with the common-energy separation in (1).
In fact the [Ruzsa tower has no cut meeting this energy threshold](dyadic_localization_barrier.md#2-large-cuts-and-the-price-of-a-separator)
with both sides of size at least \(m_0\), even though it has
doubling of order \(n\). A buffer of intermediate layers does
permit separation, but deleting it can remove conflict witnesses.
