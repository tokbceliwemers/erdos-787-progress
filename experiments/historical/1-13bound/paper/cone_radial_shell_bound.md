# A positive radial shell bound from a simplicial cone

The cone-adapted coordinate model leaves a negative-coordinate tail. This
alternative replaces the vector norm by the maximum of a small family of
linear projections nonnegative on the independent set. It removes negative
coordinates from the shell argument, at the cost of a new profile parameter:
the number of occupied radial shells for each mark.

## Positive radial marks

Let $A\subset\mathbb Z_{>0}$, $k=M(A)$, and let $I$ be a maximum
independent set. Let $V$ be the relation quotient and $r=\dim V\le k$.
The cone
\[
 C=\{p\in V^*:p(b)\ge0\text{ for every }b\in I\}
\]
is full-dimensional, pointed, and rational polyhedral: evaluation is an
interior point because $b>0$ for every $b\in I$. Choose a conic
Carathéodory representation of evaluation using linearly independent
extreme rays,
\[
 \ell=\sum_{i=1}^{s}c_i p_i,\qquad c_i>0,qquad s\le r.
 \tag{1}
\]
Each $p_i$ is nonnegative on $I$ and can be scaled to be integer-valued on
$A$. Define
\[
 \rho(a)=\max_{1\le i\le s}p_i(a).
\]
Equation (1) and $\ell(a)=a>0$ imply $\rho(a)>0$ for every $a\in A$.
Along any selected witness path from $a$ to its terminal $b\in I$, each
$p_i$ is nondecreasing, since every step adds an element of $I$. Hence
$\rho(a)\le\rho(b)$ and
\[
 R:=\max_{a\in A}\rho(a)=\max_{b\in I}\rho(b).
\]

Mark each $a$ by the smallest index $i$ attaining $\rho(a)$. If $x,y$ have
the same mark $i$, then $p_i(x)=\rho(x)$ and $p_j(x)\le p_i(x)$ for every
$j$, with strict inequality for $j<i$; the same holds for $y$. Thus, if
$z=x+y\in A$, then $z$ has mark $i$ and
\[
 \rho(z)=p_i(z)=p_i(x)+p_i(y)=\rho(x)+\rho(y).
 \tag{2}
\]

For $j\ge0$, let $S_{j,i}$ consist of vertices of mark $i$ with
\[
 R/2^{j+1}<\rho(a)\le R/2^j,
 \qquad m_{j,i}=|S_{j,i}|.
\]
The top shell $S_{0,i}$ is independent, since the sum of two of its radial
values exceeds $R$. For $j\ge1$, any conflict inside $S_{j,i}$ has its
witness in $S_{j-1,i}$ by (2). A fixed witness determines at most one
neighbor of any fixed vertex, so
\[
 m_{0,i}\le k,\qquad
 m_{j,i}\le k(m_{j-1,i}+1).
 \tag{3}
\]

Let $S_i$ be the total number of occupied shell indices for mark $i$.
If their consecutive runs have lengths $L_1,\ldots,L_m$, then
$L_1+\cdots+L_m=S_i$. Iterating (3) on each run gives a total of at most
$4\sum_j k^{L_j}\le4k^{S_i}$ vertices of mark $i$ (for $k\ge2$).
Consequently
\[
 \boxed{|A|\le4\sum_{i=1}^{s}k^{S_i}.}
 \tag{4}
\]
This bound does not depend on the magnitude of any negative coordinate.

## Relation to sparse projections

Each extreme ray $p_i$ has support at most $d+1$, where $d=k-r$, by the
support argument in
[`cone_adapted_relation_coordinates.md`](cone_adapted_relation_coordinates.md).
The sparse-projection path argument in
[`additive_relation_rank.md`](additive_relation_rank.md) bounds every
positive host projection by $u\cdot\eta$, where $u\in\mathbb Z^m$ has
coordinate bounds $|u_a|\le H_a$ and $m=|\operatorname{supp}p_i|$. Define
\[
 \Gamma(\boldsymbol H)=\left\lceil4\left(m\log_2(3m)+
                    \sum_{a=1}^{m}\log_2 H_a\right)\right\rceil.
\]
Among any $S_i$ occupied shells, choose at least $S_i/2$ shell indices
separated by two. Their positive $p_i$-values increase by a factor
strictly greater than two at each step, so they are superincreasing.
Consequently their subset sums are distinct as integer coefficient
vectors $u$ and lie in the box with half-widths $qH_a$, where
$q\ge S_i/2$ is the number selected. Thus
\[
 2^q\le\prod_{a=1}^m(2qH_a+1),\qquad q\le\Gamma(\boldsymbol H),
 \quad\text{and hence }S_i\le2\Gamma(\boldsymbol H).
 \tag{5}
\]
Combining (4) and (5) yields
\[
 |A|\le4\sum_{i=1}^{s}k^{2\Gamma(\boldsymbol H_i)}.
 \tag{6}
\]
For support size $m$ fixed, the step-count recurrence gives
$\log H_a=O_m((\log k)^{a-1})$, so
$\Gamma(\boldsymbol H)=O_m((\log k)^{m-1})$. Since $m\le d+1$, this
recovers $\log|A|=O_d((\log k)^{d+1})$ for fixed rank defect. For arbitrary
$d$, the profile still grows too quickly; uniformly bounding (6) by
$\exp(O((\log k)^2))$ remains open.

This is an alternative reduction, not a solution of the asymptotic
problem. Its advantage is that all shells are on a positive scalar radial
scale; its remaining obstacle is the joint coefficient-height profile of
the selected positive projections.

The exact audit
[`../code/verify_cone_radial_shell_bound.py`](../code/verify_cone_radial_shell_bound.py)
checks all 388 maximum-independent-set choices across the 255 positive
hosts in $[1,8]$. It verifies the positive-ray decomposition, mark routing,
shell recurrence, (4), and the finite subset-sum shell-count bound (5) using
the actual selected witness paths. In this range it finds at most five rays in the
evaluation decomposition, at most four occupied shells and four consecutive
shells for one mark, and eight distinct radial levels for one mark. This is
finite validation only.
