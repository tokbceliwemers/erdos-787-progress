# Linewise midpoint holes do not bootstrap long rows

**Date:** 2026-12-06. With probability tending to one, this construction
gives an actual low-independence host in which every layer has only
polynomially many omitted midpoint labels on
each lattice line, but no reachable layer contains a polynomial-length
arithmetic progression in any direction. Thus a linewise cap alone does
not start or propagate the three-row amplifier to polynomial length. This
is an obstruction to that proof step, not a counterexample to the
Erdős--Moser bound.

## Thinned guarded tower and its reachable chain

Fix $p\in(0,1)$. For dimension $d$, set $R=2^d$ and
\[
 B_s=\{u\in\mathbb Z^d:\|u\|_2^2\le s\},\qquad
 \widetilde A_i=\{(2^i,2^i(c+u)):u\in B_{R-i}\},\quad 0\le i\le R,
\]
where $c=(4R+1,\ldots,4R+1)$. Let
$\widetilde A=\bigcup_{i=0}^R\widetilde A_i$, and thin its vertices
independently with retention probability $p$, obtaining $A_p$. Use the
carry-free positive integer encoding from
[`luna_thinning_sparse_chart_obstruction_2026-12-05.md`](luna_thinning_sparse_chart_obstruction_2026-12-05.md);
it preserves every two-point sum exactly. Write $G_i\subseteq B_{R-i}$
for the retained normalized labels in grade $i$.

Define the *reachable* layers by
\[
 F_0=G_0,\qquad
 F_{i+1}=G_{i+1}\cap\operatorname{Mid}(F_i)\quad(0\le i<R),
 \operatorname{Mid}(X)=\left\{\frac{x+y}{2}\in\mathbb Z^d:
                         x,y\in X,\ x\ne y\right\}.
\]
Set $F_{R+1}=\varnothing$; since $F_R\subseteq B_0=\{0\}$,
$\operatorname{Mid}(F_R)=\varnothing$ as well.
Thus every available retained midpoint of a current pair is kept; the
only omissions are labels not retained by the thinning. If a layer is
empty, all later layers are empty. Let $\alpha_i$ be the independence
number of the graph on $F_i$ whose edges are pairs with midpoint in
$F_{i+1}$, and put $K=\sum_i\alpha_i$. For every pair in one grade,
the grade coordinate forces any host sum to lie in the next grade.
Consequently this graph is exactly the conflict graph induced by $F_i$
in $A_p$, and
\[
 \alpha_i\le M(A_p),\qquad K\le (R+1)M(A_p).
 \tag{1}
\]

The thinning theorem in the cited note gives, with probability tending to
one,
\[
 M(A_p)=\exp(2d\log 2+O_p(\log d)),\qquad
 \log |A_p|=\tfrac12(\log 2)d^2+O(d\log d).
 \tag{2}
\]
Also, with probability tending to one every parity class of $B_R$ has
a retained point. Indeed, the cube
$[-a,a]^d$, with $a=\lfloor\sqrt{R/(8d)}\rfloor$, lies in $B_R$,
and each parity class has at least
$a^d=\exp(\tfrac12(\log 2)d^2-O(d\log d))$ points there. A union
bound over $2^d$ classes proves the claim. Choosing one retained point
from each class gives an independent set in $F_0$, since different
parity classes have nonintegral midpoints. Therefore, on the same
high-probability event,
\[
 2^d\le K\le (2^d+1)M(A_p)=\exp(O_p(d)),
 \qquad \log |A_p|=\Theta((\log K)^2).
 \tag{3}
\]
The same cube bounds and a Chernoff bound give
$|F_0|=(p+o(1))|B_R|=\exp(\Theta(d^2))$ with probability tending to one.

## Polynomial linewise omission bound

For $i<R$, let
\[
 D_i=\operatorname{Mid}(F_i)\setminus F_{i+1}
\]
be the omitted midpoint labels in normalized grade coordinates, and set
$D_R=\operatorname{Mid}(F_R)=\varnothing$.
If $z=(x+y)/2$ is integral with $x\ne y$ and
$x,y\in B_{R-i}$, then $x,y$ have the same parity, so
$\|x-y\|_2^2\ge4$. The parallelogram identity yields
\[
 \|z\|_2^2=\frac{\|x\|_2^2+\|y\|_2^2}{2}
                    -\frac{\|x-y\|_2^2}{4}\le R-i-1.
\]
Hence $D_i\subseteq B_{R-i-1}\subseteq B_R$. A lattice line in
$\mathbb Z^d$ intersects $B_R$ in at most
$2\lfloor\sqrt R\rfloor+1$ points: parameterize its lattice points
by $x_0+tv$ with primitive nonzero $v$, choose a coordinate with
$|v_j|\ge1$, and use the coordinate range
$[-\sqrt R,\sqrt R]$. Thus, for every layer and every lattice line
$\ell$,
\[
 |D_i\cap\ell|\le2\sqrt R+1=O(2^{d/2})=O(K^{1/2}).
 \tag{4}
\]
The same count holds on the corresponding affine image of a grade in
the guarded realization. This is strictly a per-line statement; no
global polynomial bound on $\sum_i|D_i|$ is asserted.

## No long progression in any direction

Let $n=|\widetilde A|$, and fix
\[
 L=\left\lceil\frac{4\log n}{\log(1/p)}\right\rceil.
\]
In each original grade, a nonconstant $L$-term arithmetic progression
in normalized coordinates is determined by its ordered endpoints, so
there are at most $n^2$ candidates per grade (overcounting is harmless).
The $L$ distinct vertices of any candidate are all retained with
probability $p^L$. There are $R+1\le n$ grades, so
\[
 \Pr[\text{some retained grade contains an $L$-term AP}]
 \le (R+1)n^2p^L\le n^{-1}\longrightarrow0.
 \tag{5}
\]
Every reachable $F_i$ is a subset of the corresponding retained grade.
Thus, with probability tending to one, **no $F_i$ contains a
nonconstant AP of length $L=O_p(\log n)=O_p((\log K)^2)$, in any
direction**. In particular there is no polynomial-in-$K$-length AP in
any reachable layer, despite (4). A three-row iteration that succeeds
without holes would create such an AP; linewise $H=\operatorname{poly}(K)$
by itself cannot guarantee that clean propagation.

This only rejects a sufficiency claim based on the line cap alone. It
does not rule out an argument that uses additional structure, finds a
different seed, or tolerates a sub-polynomial progression target.

## A complementary obstruction to bounded-degeneracy pruning

The same thinning gives a stronger warning for one proposed repair:
prune a large trace until its missing-midpoint graph has bounded
degeneracy. With probability tending to one, every actual witnessed
clique in $A_p$ has size
\[
 Q=O_p((\log n)^3).
 \tag{6}
\]
For completeness, use the distinct-pair-sum Sidon extraction lemma:
every $m$-set in a torsion-free group contains a subset of size at
least $m^{1/3}/5$ whose distinct unordered pair sums are all different.
The original tower is covered by $J=R2^d+1$ grade/parity cliques.
For a Sidon $t$-set in one such cell to survive as an actual clique
after thinning, its $\binom t2$ distinct next-grade witnesses must all
be retained. There are at most $Jn^t$ candidates, and the union bound
$Jn^t p^{\binom t2}=o(1)$ holds for $t=C_p\log n$ with $C_p$ large
enough. Sidon extraction then gives (6).

More generally, take any $X\subseteq F_0$ whose actual conflict graph
has independence number at most $K$, and write $m=|X|$. Let $H_X$
be the graph on $X$ whose edges are the pairs with an integral midpoint
that is *missing* from the chosen successor. The actual conflict graph
on $X$ has a vertex with at least $m/K-1$ neighbors by Turán's theorem.
All these neighbors have the same parity as the center, hence every
pair of neighbors has an integral midpoint. If $H_X$ is $D$-degenerate,
its restriction to this neighbor set is also $D$-degenerate. A
$(D+1)$-coloring of that restriction has a color class of size at least
\[
 \frac{m/K-1}{D+1},
 \tag{7}
\]
and that class is an actual witnessed clique in $A_p$. By (6),
\[
 D+1\ge \frac{m/K-1}{Q}.
 \tag{8}
\]
Since $|F_0|=\exp(\Theta(d^2))$ and $K=\exp(O_p(d))$, any trace with
$|X|\ge |F_0|/K^C$ for a fixed $C$ forces
$D\ge\exp(\Omega(d^2))$, which is superpolynomial in $K$.
Further restricting the successor can only add edges to the missing
graph, so cannot evade this conclusion.

This degeneracy statement applies to exact guarded integer-midpoint
realizations of the retained graph, where an actual edge means an
integral midpoint witness. It does not cover approximate models that
create new conflicts. It also requires the traced conflict graph to keep
independence number at most $K$: pruning targets so aggressively that
this independence number rises above $K$, or retaining only a tiny trace,
falls outside the statement.
