# Additive relation rank for positive hosts

Let $A\subset\mathbb R_{>0}$ be finite and nonempty, and put $k=M(A)$.
For each conflict $x+y=z$ with $x,y,z\in A$ and $x\ne y$, take the
row $e_x+e_y-e_z$ in $\mathbb Q^A$. Define
\[
V_A=\mathbb Q^A/\left\langle e_x+e_y-e_z:x+y=z,\ x\ne y\right\rangle,
\qquad r(A)=\dim V_A.
\]
This is the nullity of the **restricted sum-relation matrix**, not
the dimension of the rational span of the real numbers in $A$.

**Results.** Always $r(A)\le k$. Equality holds exactly when the
conflict graph has maximum degree at most one; in that case
$|A|\le 2k-1$, sharply. If $r(A)=k-1$, then
\[
 |A|\le k(2k+1)(k+1)^{1+\lfloor\log_2(4k)\rfloor}
       =\exp\!\left(\frac{(\log k)^2}{\log 2}+O(\log k)\right).
\]
The second bound also applies to a wider class specified below. It
extends to every fixed rank defect $d=k-r(A)$ in the form
\[
 |A|\le\exp\!\bigl(O_d((\log(2k))^{d+1})\bigr),
\]
with no assumption on the weights of the sparse projections (Section 6).
These estimates do not bound the rank defect for arbitrary extremal hosts.

## 1. Normal form from a maximal independent set

Write $w_x=[e_x]\in V_A$. Evaluation $\ell(w_x)=x$ is a well-defined
$\mathbb Q$-linear map to $\mathbb R$. In particular, the $w_x$ are
distinct. Fix a maximum independent set $B=\{b_1<\dots<b_k\}$.
From any $x\in A\setminus B$, maximality gives a neighbor $b_j\in B$.
Move from $x$ to $x+b_j\in A$. Repeat until reaching $b_s\in B$;
positivity makes the moves strictly increasing, so the process ends.
This gives a lift in the basis of $\mathbb Q^B$:
\[
 w_x=w_{b_s}-\sum_{j\ne s} n_jw_{b_j},\qquad n_j\in\mathbb Z_{\ge0}.
 \tag{1}
\]
No step uses $b_s$, because then the final value would exceed $b_s$.
The coefficients count actual steps of the path, not just a formal
representation. The same argument for any maximal independent set
shows that it spans $V_A$. This proves $r(A)\le k$.

## 2. Exact rigidity when $r(A)=k$

The $w_{b_j}$ are now a basis. In (1), the unique $+1$ coordinate
determines the root $s$, and the nonnegative deficit vector $D(x)$
is unique. Let $A_s$ be the root class. Every class is independent,
because two vectors in it would sum to $2$ at coordinate $s$, which
no host vector can do. Also, $D(x)$ is zero on indices $j\ge s$:
using any such $b_j$ would make $x$ nonpositive.

For $s>t$, let $x\in A_s$ and $y\in A_t$. Coordinate $s$ of
$w_x+w_y$ is $1$, so if $z=x+y\in A$, then $z\in A_s$, and
\[
 D(x)-D(z)=e_t-D(y). \tag{2}
\]
In particular, a neighbor of $A_s$ in $B$ must be some $b_t$ with
$t<s$, and then (2) is a unit difference of two deficit vectors in
$A_s$. For higher-index $b_t$ use the same argument with the roles
reversed: the higher root $b_t$ has deficit zero and so cannot have
the required $+1$ in a deficit difference. Define $J_s$ to be the
set of labels $t$ of these unit differences in $A_s$.

Choose one increasing move toward $B$ for every nonroot vertex, as
in (1). When started in $A_s$ the path stays in $A_s$: its coordinate
$s$ remains $1$ (using $b_s$ would make it $2$). The chosen edges
therefore form a rooted tree on $A_s$. Traversing an edge away from
the root adds one unit to its deficit vector. Every label in $J_s$
must occur in this tree, since otherwise the corresponding coordinate
would be constant on $A_s$. Conversely, every tree label belongs to
$J_s$. Because $A_s\cup(B\setminus\{b_t:t\in J_s\})$ is independent
and the intersection is $\{b_s\}$, maximal cardinality of $B$ gives
$|A_s|-1\le |J_s|$. The tree has exactly $|A_s|-1$ edges, so each
label occurs exactly once in it.

Consider a conflict as in (2). On the unique tree path from the
lowest common ancestor of $x$ and $z$ to $x$, every edge contributes
a positive coordinate to $D(x)-D(z)$, and no coordinate cancels:
the labels are distinct. The right side of (2) has just one positive
coordinate, $t$. Thus $x$ is a nonroot vertex whose incoming edge
has label $t$. Conversely, every nonroot is adjacent to the basis
element labeling its incoming edge, by the choice of its parent.

A label $t$ cannot occur on two different nonroots, even in different
trees. Otherwise all vertices with incoming label $t$, together with
$B\setminus\{b_t\}$, would be independent: an edge from one of those
vertices to a lower root class must go to class $A_t$, and incoming
label $t$ can only occur in a class $A_s$ with $s>t$. This would give
more than $k$ vertices.

Finally, if both $x$ and $y$ in (2) are nonroots, $D(y)$ contains
some label of the tree on $A_t$. Equation (2) would require that
same label on a tree edge in $A_s$, contradicting global uniqueness.
Hence every edge joins a nonroot to its unique basis neighbor, and
each basis vertex is used at most once. The largest vertex of $A$
is isolated by positivity. This proves the forward implication and
$|A|\le 2k-1$.

Conversely, if the graph is a matching with isolated vertices, its
rows are linearly independent. In a purported nonzero dependence,
the smallest endpoint of an edge with nonzero coefficient occurs
as a positive entry of just one row in the dependence. It cannot be
a negative entry because the negative entry of a row is strictly
larger than both its endpoints. Thus the rank of the matrix is the
number of edges, and its nullity equals $k$. For sharpness, take
$A=\{3^i:0\le i\le k-1\}\cup\{2\cdot3^i:0\le i\le k-2\}$.
The only edges are $\{3^i,2\cdot3^i\}$: adding terms at different
exponents leaves two nonzero ternary digits. In particular, this
sharp example already uses integers.

## 3. Projections supported on two basis elements

Let $p:V_A\to\mathbb R$ be a real-valued $\mathbb Q$-linear map with
$p(w_b)\ge0$ on $B$ and at most two nonzero values there. We claim
that its strictly positive part has size at most
\[
 T(k):=(2k+1)(k+1)^{1+\lfloor\log_2(4k)\rfloor}. \tag{3}
\]
With one nonzero value, (1) shows that it is the only positive level,
so this part is independent. Otherwise write the two weights as
$h\ge l>0$ at $b_i,b_j$ respectively. Every positive level belongs
to
\[
 \{l\}\cup\{h-ul:u\in\mathbb Z_{\ge0},\ h-ul>0\}. \tag{4}
\]
Indeed a path with positive initial projection must terminate at
one of the two supported roots, and cannot use its own root as a
step. Moreover, if a path ending at $b_i$ yields $h-ul>0$, all the
intermediate levels $h,h-l,\ldots,h-ul$ occur in $A$.

Formula (1) gives $p(w_a)\le h$ for all $a$. Thus all vertices above
$h/2$ in projection are independent. If $h>2kl$, any path ending at
$b_i$ must have $u<k$, since otherwise its top $k+1$ distinct levels
are all above $h/2$. All vertices at levels of the second type in
(4) therefore form an independent set. A conflict within the $l$
fiber must land at level $2l$, whose fiber consequently has size
at most $k$. In this case the total positive part has size at most
$k+k(k+1)$, by the fiber bound below.

If $h\le 2kl$, there are at most $2k+1$ positive levels, and at most
one of them is strictly below $l$. For a level $t>0$, write $m(t)$
for its fiber size (zero if absent). Inside that fiber each vertex
has at most $m(2t)$ neighbors, because addition by the fixed vertex
is injective. Greedy coloring and $M(A)=k$ give
\[
 m(t)\le k\bigl(m(2t)+1\bigr).
\]
If the consecutive doubling chain from $t$ has at least two occupied
levels, then $2t\ge l$: otherwise both $t$ and $2t$ would be strictly
below $l$. Its length is therefore at most
$1+\lfloor\log_2(4k)\rfloor$, since it starts at $t\ge l/2$ and ends
at or below $h\le2kl$. Iterating the fiber bound from the first
missing doubling level gives $m(t)+1\le(k+1)^{1+\lfloor\log_2(4k)\rfloor}$.
This proves (3) in both regimes.

If $h/l$ is not an integer, (4) gives a stronger bound. All its
progression levels have the same nonzero residue $\theta$ modulo $l$.
Sums of two such vertices have residue $2\theta$, so they cannot
land on another progression level. They can land at $l$ only when
$\theta=l/2$, and then both summands must be at $l/2$. The $l$ fiber
is independent, since $2l$ is not a positive level. Thus the entire
positive part has size at most $2k$ when $\theta\ne l/2$, and at
most $2k+k(k+1)$ otherwise (applying the fiber bound at $l/2$).

## 4. Codimension one and the limit of the argument

Identify $V_A$ with the quotient of $\mathbb Q^B$ under the map in
(1). If $r(A)=k-1$, the kernel is spanned by a rational vector
$\lambda$. It has both positive and negative entries, since
$\sum_i\lambda_i b_i=0$ and all $b_i>0$. To decompose the actual
evaluation $\ell$, balance the positive masses $\lambda_i b_i$ with
the negative masses $|\lambda_j|b_j$. For a shipment $c>0$ from
$i$ to $j$, take the functional with weights $c/\lambda_i$ at $i$
and $c/|\lambda_j|$ at $j$, zero elsewhere. It kills $\lambda$ and
so descends to $V_A$. A greedy transportation plan uses at most
one fewer shipment than the number of nonzero coordinates, since
each shipment exhausts at least one coordinate and the last exhausts
two. For a zero coordinate of $\lambda$ use the singleton functional
of weight $b_i$ there. This expresses $\ell$ as a sum of at most $k$
nonnegative-on-$B$ functionals, each supported on at most two basis
elements of $\mathbb Q^B$ before descending to $V_A$.

Since $\ell(w_a)=a>0$, every vertex is positive under at least one
summand. Applying (3) and summing gives $|A|\le kT(k)$. The same
conclusion holds without any rank hypothesis whenever this
two-supported decomposition exists. If the plan uses no integer
weight ratios larger than $1$, the stronger bounds above (and the
single positive level when $h=l$) give $|A|\le k^3+3k^2$.
For larger rank defects, nonnegative evaluation maps can have
extreme rays supported on three or more elements of $B$. The
single-progression argument (4) does not carry over to those rays.

## 5. A bound for comparable weights with larger support

For a nonnegative-on-$B$ functional $p$, suppose its $s$ nonzero
weights are $\eta=(\eta_1,\ldots,\eta_s)$, with ratio of largest to
smallest at most $H$, where $H\ge1$ is an integer. Each positive
level in (1) has the form $u\cdot\eta$ with
$u\in\mathbb Z^s\cap[-H,H]^s$: its total subtracted weight is less
than its root weight, so each subtraction count on the support is
at most $H$. There are therefore at most $(2H+1)^s$ levels. Unlike
the count of levels, their spacing can be arbitrarily small even
when the weights are comparable. The following argument bounds
doubling chains without using the spacing.

For a positive doubling chain, choose vectors $u_j$ in that box
with $u_j\cdot\eta=2^jt$ for $j=0,1,\ldots,J$. Reading them in chain
order, retain each vector not in the span of the ones already
retained. There are at most $s$ retained vectors. If the last
retained index up through $j$ is $i$, express $u_j$ in these retained
vectors. With $m$ retained vectors, choose an invertible $m$-column
minor in their coordinate matrix. Its determinant is a nonzero
integer; Cramer's rule and the row norm bound $\sqrt m H$ show that
all expression coefficients have absolute value at most
$(\sqrt s H)^s$. Taking dot products with $\eta$ gives
$2^{j-i}\le s(\sqrt s H)^s$. Hence the full chain has length at most
\[
 L(s,H)=s\bigl(1+\lfloor\log_2(s(\sqrt s H)^s)\rfloor\bigr).
\]
The same fiber bound as in Section 3 gives
\[
 |\{a\in A:p(w_a)>0\}|\le (2H+1)^s(k+1)^{L(s,H)}.
\]

To apply this, represent nonnegative functionals on $B$ by their
weights in $L^\perp\cap[0,\infty)^k$, where $L$ is the kernel of
$\mathbb Q^B\to V_A$ and orthogonality is over $\mathbb R$. The slice
with weights summing to $1$ is a compact polytope. For rank defect
$d=k-r(A)$, each vertex has support size at most $d+1$: a larger
support allows a nonzero perturbation preserving the $d$ equations
from $L$ and the sum of the weights, in both directions. By
Carathéodory, the actual evaluation is a positive combination of
at most $r(A)$ such vertices. If the chosen vertices of support at
least three all have weight ratio at most $k^{O(1)}$, then for fixed
$d$ this yields $|A|\le\exp(O_d((\log k)^2))$. The two-supported
vertices need no ratio hypothesis, by Section 3. Controlling
larger-support rays with widely spread weights requires an additional
argument.

## 6. Arbitrary weight spread and fixed rank defect

**Sparse projection bound.** For every $p$ nonnegative on $B$, with
$s\ge1$ nonzero weights on $B$, one has
\[
 |\{a\in A:p(w_a)>0\}|\le\exp\!\bigl(O_s((\log(2k))^s)\bigr).
 \tag{5}
\]
In particular, (5) is independent of the ratios between those weights.

### Doubling bands and bounded integer vectors

We use a counting argument that works with both unequal coordinate
bounds and whole bands. For a tuple $\boldsymbol H=(H_1,\ldots,H_m)$
of positive integers, put
\[
 F(\boldsymbol H,C)=\lceil\log_2(2C)\rceil
  \left\lceil4\left(m\log_2(3m)+\sum_{a=1}^m\log_2 H_a\right)\right\rceil.
\]
Here $m\ge1$ and $C\ge1$. Fix real weights
$\eta_1,\ldots,\eta_m$ and $t>0$. If, for each $j$ in a consecutive
interval of integer indices, there is an integer vector $u_j$ with
$|(u_j)_a|\le H_a$ and
\[
 2^jt\le u_j\cdot\eta\le C2^jt,
 \tag{6}
\]
then the interval has at most $F(\boldsymbol H,C)$ indices. To prove
this, keep every $\lceil\log_2(2C)\rceil$-th index, beginning with
the first. The retained evaluations grow by at least a factor of
two. Each evaluation thus exceeds the sum of all earlier ones, so
the retained vectors have pairwise distinct subset sums. If there
are $q$ retained vectors, their subset sums lie in the integer box
with half-widths $qH_a$. Hence
\[
 2^q\le\prod_{a=1}^m(2qH_a+1),\qquad
 q\le m\log_2(3q)+\sum_{a=1}^m\log_2 H_a.
\]
If $q\ge4m$, use $\log_2(q/m)\le q/(2m)$ and rearrange. Otherwise
$q<4m$ already. Both cases give the bound in $F$. This uses no
separation between arbitrary distinct values of $u\cdot\eta$.

For any interval $I\subset(0,\infty)$, put
$M_j=|\{a\in A:p(w_a)\in 2^j I\}|$. Each vertex in band $j$ has at
most $M_{j+1}$ neighbors in that band: the sum of two points of
$2^j I$ belongs to $2^{j+1}I$, and addition by the given vertex is
injective. Therefore
\[
 M_j+1\le(k+1)(M_{j+1}+1). \tag{7}
\]
If band $J$ is empty, (7) gives $M_0+1\le(k+1)^J$.

### Bounding step counts from the largest weight down

Order the supported labels so that $h_1\ge\cdots\ge h_s>0$ are
their weights. Use any fixed choice of one ascending path from each
vertex to $B$ as in Section 1. We consider only paths starting at
vertices with positive projection; they stay positive, and labels
of weight zero do not change the projection. We show inductively
that the number of steps using each of the first $i$ labels in any
such path is at most $H_i$, where $H_1=1$ and
\[
 \log H_i=O_i((\log(2k))^{i-1}). \tag{8}
\]
The initial bound holds since the path starts with positive
projection and ends at a weight at most $h_1$.

For the induction, let $m=i-1$, $\boldsymbol H=(H_1,\ldots,H_m)$
and $B_0=\sum_{a=1}^m H_a$. Call the first $m$ labels large, and
all remaining positive labels small. Every path contains at most
$B_0$ large steps. Write $\delta=h_i$
and let $D$ be the maximum, over the selected positive paths, of the
total weight of their small steps. If $D\le\delta$, label $i$ occurs
at most once and there is nothing to prove. Otherwise, a path
attaining $D$ has a run between consecutive large steps (or the
ends) with total projected increase $\Delta\ge D/(B_0+1)$. Zero
steps can be ignored. This run consists of jumps of size at most
$\delta$. If $v$ is its last projected level, take
\[
 I=[t,v],\qquad t=v-\Delta/2\ge \Delta/2>0,\qquad v\le2t.
\]
The part of the run in $I$ implies $\Delta\le2\delta(M_0+1)$,
because the run crosses the lower endpoint of $I$ and each jump
has length at most $\delta$.

Let $J_0=\lceil\log_2(4(B_0+1))\rceil$. In a nonempty band $2^j I$
with $j\ge J_0$, pick a vertex at level $q$. Then $q\ge2^j t\ge2D$,
so its path cannot end at a small root (those have weight at most
$\delta$). Let $D_q\in[0,D]$ be the total small-step weight in its
chosen path. The value $q+D_q$ is the root weight minus the large
steps. It is therefore $u_j\cdot(h_1,\ldots,h_m)$ with
$|(u_j)_a|\le H_a$, since the root is large and none of the path's
steps uses its own root. Also
\[
 2^jt\le q+D_q\le 2^jv+D\le3\cdot 2^jt.
\]
By (6), one of the bands with indices between $J_0$ and
$J_0+F(\boldsymbol H,3)$ must be empty. Combining (7) with the lower bound on
$\Delta$ gives
\[
 D/\delta\le2(B_0+1)(k+1)^{J_0+F(\boldsymbol H,3)}.
\]
The right-hand side thus bounds the step count for label $i$. Take
it as $H_i$ (also in the case $D\le\delta$). Put
\[
 Z_i=i\log(2i)+\sum_{a=1}^i\log H_a.
\]
The bound just proved gives $\log H_i\le C\log(2k) Z_{i-1}$ for an
absolute constant $C$: each of $\log(2(B_0+1))$, $J_0$, and
$F(\boldsymbol H,3)$ is $O(Z_{i-1})$. Thus
$Z_i\le C'\log(2k)Z_{i-1}$. Since $Z_1=\log2$, this proves (8)
with uniform control of the constants as $i$ grows.

### End of the proof and application

After reaching $i=s$, all positive levels have integer coefficient
vectors in the box of half-widths $\boldsymbol H=(H_1,\ldots,H_s)$.
Thus there are at most $\prod_a(2H_a+1)$ such levels, and any
consecutive occupied doubling chain of individual levels has
length at most $F(\boldsymbol H,1)$ by (6). Apply the single-level
version of (7) along the chain. This proves
\[
 |\{a:p(w_a)>0\}|\le \left(\prod_{a=1}^s(2H_a+1)\right)
                         (k+1)^{F(\boldsymbol H,1)}.
\]
The logarithm of this bound is at most $C\log(2k)Z_s\le
(C'\log(2k))^s$, giving (5). The proof does not assume that the
weights are rationally related. All counting bounds count original
vertices, so possible collisions in projection are included.

Finally use the evaluation decomposition of Section 5, with at most
$r(A)\le k$ summands of support at most $d+1$. Every original vertex
lies in the positive part of at least one summand. Summing (5) proves
the claimed bound for fixed $d$. The two-weight analysis in Section 3
still gives a better explicit constant for $d=1$.

The recurrence gives an estimate uniform in $d$. After increasing
the absolute constant to absorb the factor of $k$ from summing,
\[
 \log |A|\le \bigl(C\log(2k)\bigr)^{d+1}. \tag{9}
\]
For example, along any sequence of hosts of size $n\to\infty$ with
$k\le(\log n)^{C_0}$ for fixed $C_0$, (9) implies
\[
 k-r(A)\ge (1-o(1))
          \frac{\log\log n}{\log\log\log n}.
\]
Indeed, taking logarithms in (9) gives
$\log\log n\le(d+1)(\log\log\log n+O_{C_0}(1))$.
No bound on $d$ is imposed in Erdős Problem #787, so this does not in
itself improve the unrestricted asymptotic bound.
