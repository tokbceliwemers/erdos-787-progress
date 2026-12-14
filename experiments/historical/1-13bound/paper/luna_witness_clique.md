# Thinning a clique-covered host destroys near-large witnessed cliques

This gives a counterexample to any fixed-power clique conclusion of the
form “\(n\ge k^C\) implies a witnessed clique of size \(n/k^C\)” for
positive integer hosts. It uses the positive Ruzsa tower \(A_0\) and
independent vertex thinning.

## Restricted-Sidon extraction

Call \(S\subset\mathbb Z\) restricted-Sidon if all sums \(x+y\) over
unordered distinct pairs \(\{x,y\}\subset S\) are distinct. Every
\(m\)-element integer set contains a restricted-Sidon subset of size
at least \(c m^{1/3}\), for an absolute \(c>0\).

Indeed, if a current restricted-Sidon set \(S\) has size \(s\), adding
a new point \(x\) can create a repeated pair sum only if
\(x+a=b+c\) for some \(a\in S\) and some old distinct pair
\(\{b,c\}\subset S\). This forbids at most
\(s\binom{s}{2}\) values of \(x\), plus the \(s\) already chosen
points. A maximal such set therefore satisfies \(m\le s+s\binom{s}{2}
=O(s^3)\).

## General thinning lemma

Let \(A_0\subset\mathbb Z_{>0}\) have \(N\) points and be covered by
\(q\) sets \(C_1,\ldots,C_q\) such that every distinct pair in any
\(C_i\) has its sum in \(A_0\). Retain each point of \(A_0\)
independently with probability \(1/2\), obtaining \(A\).

For \(s=\lceil C\log_2N\rceil\) with a sufficiently large absolute
\(C\), with probability tending to \(1\) as \(N\to\infty\),
\[
|A|\ge N/3,\qquad
\omega(G_A)=O((\log N)^3),\qquad
M(A)=O\!\left(q(\log N)^3\right).
\tag{1}
\]

To see this, first rule out restricted-Sidon \(s\)-sets that are
cliques. There are at most \(N^s\) candidates. If all their distinct
pair sums lie in \(A_0\), the clique event requires all
\(\binom{s}{2}\) distinct target vertices to be retained, an event of
probability \(2^{-\binom{s}{2}}\). If any target lies outside \(A_0\),
the clique event is impossible. Thus the union-bound cost is at most
\(N^s2^{-\binom{s}{2}}=o(1)\).

Next, for each cover set \(C_i\), rule out restricted-Sidon \(s\)-sets
that are independent in \(A\). There are again at most \(N^s\)
candidates per \(C_i\). Since \(C_i\) is witnessed, every pair sum
lies in \(A_0\). If one of those targets is itself selected in the
candidate set, independence is impossible; otherwise independence
requires all \(\binom{s}{2}\) distinct targets to be deleted. The
probability is therefore at most \(2^{-\binom{s}{2}}\). The total
cost is at most \(qN^s2^{-\binom{s}{2}}=o(1)\) whenever
\(\log q=o((\log N)^2)\), in particular for the Ruzsa value of \(q\).

With probability \(1-e^{-\Omega(N)}\), the retained set has at least
\(N/3\) points. Hence all three properties hold simultaneously with
positive probability. If \(A\) had a clique of size \(m\), its
restricted-Sidon subset of size \(c m^{1/3}\) would also be a clique;
the first exclusion gives \(\omega(G_A)=O(s^3)\). Likewise, for any
independent set \(I\subseteq A\), each \(I\cap C_i\) is independent.
The second exclusion and restricted-Sidon extraction give
\(|I\cap C_i|=O(s^3)\), so \(|I|\le\sum_i|I\cap C_i|=O(qs^3)\).
This proves (1).

## Ruzsa-tower parameters and consequence

For the standard positive Ruzsa tower, a layer \(i\) is
\(2^i(B_{r-i}(c)\cap\Lambda)\). Partition it by the parity vector of
the unscaled lattice point. Two distinct points of the same parity
have an integer midpoint; the parallelogram identity drops its
squared radius by at least one, so their sum is in the next layer.
At the penultimate layer the midpoint is the final zero-vector
singleton. Thus layer-by-parity classes in layers \(0,\ldots,r-1\), together
with the final singleton layer \(r\), are witnessed cliques. Their
number is at most
\[
q\le r\,2^d+1.
\]
The carry-free radix embedding preserves these integer sums.

Choose \(d=2m\), \(t=2^m\), and \(r=4dt^2\). The formal tower
bounds are
\[
(3dt^2+1)(2t+1)^d\le N\le(r+1)(2r+1)^d.
\]
The lower estimate counts the first \(3dt^2+1\) layers, each
containing at least \((2t+1)^d\) vectors; the upper estimate bounds
each of the \(r+1\) layers by its radius-\(r\) cube. With these
parameters, \(\log N=\Theta(m^2)\), while
\(q\le r\,2^d+1=\exp(O(m))=\exp(O(\sqrt{\log N}))\).

Apply the thinning lemma. For some positive-integer \(A\),
\[
n=|A|\ge N/3,\qquad
M(A)\le \exp(O(\sqrt{\log N})),\qquad
\omega(G_A)=O((\log N)^3).
\tag{2}
\]

For every fixed \(C>0\), (2) has \(n\ge M(A)^C\) for all sufficiently
large \(m\), while
\[
\frac{n}{M(A)^C}
 \ge \exp\bigl(\log N-O_C(\sqrt{\log N})\bigr)
 =N^{1-o(1)}
 \gg(\log N)^3.
\]
Therefore no absolute \(C\) can make \(n\ge k^C\) force a witnessed
clique of size \(n/k^C\).

More generally, since \(\log M(A)=O(\sqrt{\log N})\), this example
also rules out a universal near-large-clique guarantee with loss
\(\exp(O((\log k)^a))\) for any fixed \(a<2\): that loss is
\(\exp(o(\log N))=N^{o(1)}\), still leaving a required clique of size
\(N^{1-o(1)}\), contrary to (2). This argument does not rule out
losses \(\exp(O((\log k)^a))\) when \(a\ge2\).

## Sparse thinning and uniform density on polynomial-size subsets

The same host gives a more quantitative obstruction to density-increment
reductions that promise a comparatively large conflict density on every
polynomial-size pair of subsets. Fix \(1/2<a<1\), put
\[
L=\log N,\qquad p=\exp(-L^a),
\]
and retain each vertex \(w\in A_0\) independently with probability \(p\).
Write \(A\) for the retained set, \(n=|A|\), and \(k=M(A)\). Then with
probability tending to one,
\[
n=(1+o(1))pN,\qquad
k\le q\,O((L/p)^3).
\tag{3}
\]
In particular \(\log k\le(3+o(1))L^a\), since
\(\log q=O(\sqrt L)=o(L^a)\).

Here is the independence estimate in (3). Take
\(s=\lceil C_0 L/p\rceil\), with a sufficiently large absolute \(C_0\).
For a restricted-Sidon \(s\)-set \(S\), its \(\binom{s}{2}\) pair sums
are distinct. At most \(s\) of these targets can lie in \(S\), so a
clique event requires at least \(\binom{s}{2}-s\) distinct *external*
targets to be retained. Its probability is at most
\(p^{\binom{s}{2}-s}\), even if we ignore the requirement that the
vertices of \(S\) themselves be retained. Thus the union bound over all
candidate \(S\subseteq A_0\) is
\[
N^s p^{\binom{s}{2}-s}=o(1).
\]
For an independent restricted-Sidon \(s\)-set lying in one witnessed
cover class \(C_i\), all pair-sum targets lie in \(A_0\). If any target
lies in \(S\), independence is impossible; otherwise all
\(\binom{s}{2}\) distinct targets must be deleted, with probability at
most \((1-p)^{\binom{s}{2}}\le e^{-p\binom{s}{2}}\). The union bound
over all \(q\) cover classes is at most
\[
qN^s e^{-p\binom{s}{2}}=o(1)
\]
when \(C_0>2\), since \(s\log N\sim C_0L^2/p\) whereas
\(p\binom{s}{2}\sim (C_0^2/2)L^2/p\).
Restricted-Sidon extraction now bounds each independent set's
intersection with a cover class by \(O(s^3)\); summing over the classes
gives \(k\le qO(s^3)\). Chernoff concentration gives the assertion for
\(n\).

There is also a simultaneous operator-norm estimate, which is stronger
than a union bound over subsets. Let \(V=A_0\), and for each \(w\in V\)
let \(M_w\) be the symmetric adjacency matrix on \(V\) of the pairs of
distinct vertices \(x,y\) with \(x+y=w\). Each \(M_w\) is a matching
matrix, so \(\|M_w\|\le1\). With independent retention bits \(\xi_w\),
the random conflict adjacency matrix on the retained vertices is the
restriction of
\[
H=\sum_{w\in V}\xi_wM_w,\qquad
\mathbb EH=pG_0,\quad G_0=\sum_{w\in V}M_w.
\]
For \(X_w=(\xi_w-p)M_w\), the matrices \(X_w\) are independent,
mean-zero, self-adjoint, \(\|X_w\|\le1\), and
\[
\left\|\sum_w\mathbb E X_w^2\right\|
=p(1-p)\left\|\sum_wM_w^2\right\|\le pN.
\]
Indeed, the sum of squares is diagonal, and a fixed vertex \(x\) has
at most one partner \(y=w-x\) for each \(y\ne x\), hence at most
\(N-1\) incident witness labels. Matrix Bernstein therefore gives,
with probability \(1-o(1)\),
\[
\|H-pG_0\|\le
\Delta:=C\bigl(\sqrt{pN L}+L\bigr)
\tag{4}
\]
for an absolute sufficiently large \(C\).

For any \(S,T\subseteq V\), (4) implies
\[
\left|1_S^{\mathsf T}(H-pG_0)1_T\right|
\le \Delta\sqrt{|S||T|}.
\]
Define ordered mixed conflict density by
\[
d_A(S,T)=\frac{1}{|S||T|}
 \#\{(x,y)\in S\times T:x\ne y,\ x+y\in A\}.
\]
Since \(1_S^{\mathsf T}G_01_T\le |S||T|\), simultaneously for every
nonempty \(S,T\subseteq A\),
\[
d_A(S,T)\le p+\frac{\Delta}{\sqrt{|S||T|}}.
\tag{5}
\]
On the events above, \(k\le K_N:=qO((L/p)^3)\) and
\(n\asymp pN\). For every fixed \(C_1>0\), if
\(|S|,|T|\ge n/k^{C_1}\), the error in (5) is at most
\[
O\!\left(\frac{\Delta K_N^{C_1}}{pN}\right)=o(p).
\]
These lower size thresholds tend to infinity, because
\(\log(n/K_N^{C_1})=L-O_{C_1}(L^a)\to\infty\).
To check the last scale, after division by \(p\) the square-root term
is \(K_N^{C_1}O(\sqrt L)/(p^{3/2}\sqrt N)\), whose logarithm is
\(-L/2+O_{C_1}(L^a)+O(\log L)\); the \(L\)-term is smaller on the
same exponential scale. Thus every such induced or mixed pair has
conflict density at most \(p+o(p)\), uniformly, even when the subsets
are chosen after seeing \(A\). Since
\[
p=\exp(-L^a)\le k^{-1/3+o(1)}
\]
by (3), this rules out a universal assertion that every host with
independence number \(k\) contains subsets of sizes at least
\(n/k^{C_1}\) with conflict density at least \(k^{-\gamma}\), for any
fixed \(C_1\) and any fixed \(0<\gamma<1/3\).

This obstruction is limited to reductions whose input is precisely a
polynomial-size pair with a guaranteed density threshold
\(k^{-\gamma}\) for some \(\gamma<1/3\) (or a larger threshold).
It does not contradict the polynomial-density regime
\(\alpha\gg k^{-724}\) used in
conditioned_moment_configuration_bound.md: the upper bound
\(p\le k^{-1/3+o(1)}\) is too weak to put the example below the much
smaller threshold \(k^{-724}\).
Nor does it rule out thresholds \(k^{-\gamma}\) with \(\gamma\ge1/3\),
other subset scales, or the claimed unrestricted lower bound. The
factor \(s^3\) from generic restricted-Sidon extraction is the present
bottleneck; no \(p^{-1}\operatorname{polylog}N\) bound for \(k\) is
established here.
