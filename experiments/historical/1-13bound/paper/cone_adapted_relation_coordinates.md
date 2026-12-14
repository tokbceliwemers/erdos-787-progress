# Cone-adapted coordinates for the relation quotient

This gives a second full-host integer model for the peeling bound. Unlike a
dual basis to a subset of a maximum independent set, each coordinate
functional is nonnegative on the entire independent set. The result exposes
the remaining height obstruction more directly, but does not yet bound it.

## The cone and its extreme rays

Let $A\subset\mathbb Z_{>0}$ be finite, $k=M(A)$, and let $I\subseteq A$ be
a maximum independent set. Use the relation quotient
\[
 V=\mathbb Q^A/\langle e_x+e_y-e_z:x\ne y,\ x+y=z\in A\rangle,
 \qquad r=\dim_{\mathbb Q}V\le k.
\]
The classes of $I$ span $V$. Thus the map $q:\mathbb Q^I\to V$ is
surjective. Let $K=\ker q$, so $\dim K=d:=k-r$, and define the real cone
\[
 C=K_{\mathbb R}^{\perp}\cap\mathbb R_{\ge0}^{I}.
\]
Evaluation $[e_a]\mapsto a$ pulls back to the vector
$(b)_{b\in I}\in C$ with every coordinate strictly positive. Hence $C$
has full dimension $r$ in $K_{\mathbb R}^{\perp}$. It is pointed and
rational polyhedral, so it has $r$ linearly independent rational extreme
rays $p_1,\ldots,p_r$.

Every extreme ray has support size at most $d+1$. Indeed, if its support
$S$ had size at least $d+2$, then
\[
 \dim(K_{\mathbb R}^{\perp}\cap\mathbb R^S)\ge |S|-d\ge2.
\]
There would be a perturbation direction not proportional to the ray and,
since the ray is strictly positive on $S$, sufficiently small perturbations
in both signs would remain in $C$, contradicting extremality.

Each $p_i$ annihilates $K$ and therefore descends to a rational linear
functional on $V$. Scale its values on the finite host to integers and
divide by their gcd. The resulting map
\[
 \Phi:A\longrightarrow\mathbb Z^r,\qquad
 \Phi(a)=(p_1([e_a]),\ldots,p_r([e_a]))
\]
is injective and preserves all host sum relations, because the $p_i$ form a
basis of $V^*$. If $r\ge2$, then $d+1\le k-1$, so each ray has at least one
zero coordinate and at least one positive coordinate on $I$. Consequently
each coordinate interval of $\Phi(A)$ contains zero and a nonzero integer.

## Peeling consequence

For coordinate $i$, let $\sigma_i$ be the first dyadic depth at which its
integer interval's centered core has at most one point. The core is then
exactly $\{0\}$. The singleton-core peeling argument gives
\[
 \boxed{|A|\le 1+8\sum_{i=1}^r k^{\sigma_i}\qquad(r\ge2).}
 \tag{C}
\]
In addition, along every selected witness path from $a$ to its terminal
point $b\in I$, the value of each $p_i$ is nondecreasing: each step adds an
element of $I$ and $p_i\ge0$ on $I$. Thus
\[
 p_i([e_a])\le \max_{b\in I}p_i([e_b])
 \quad\text{for every }a\in A.
\]
The open height issue is now specifically the negative tail of these
monotone coordinates (and, after primitive integer scaling, its size
relative to the coordinate lattice spacing). Positive projection levels
can be controlled by the sparse-projection bounds in
[`additive_relation_rank.md`](additive_relation_rank.md); the present note
does not control the negative tail and hence does not imply the target.
In particular, a uniform bound $\max_i\sigma_i=O(\log k)$ in this basis
would imply $|A|\le\exp(O((\log k)^2))$ because $r\le k$.

## Proof-status note

The exact finite implementation is
[`../code/verify_cone_adapted_relation_coordinates.py`](../code/verify_cone_adapted_relation_coordinates.py).
It enumerates the 255 nonempty positive hosts in $[1,8]$ and checks all 355
maximum-independent-set choices with relation rank at least two. It verifies
the extreme-ray support bound, integer injectivity, conflict preservation,
zero-centered core property, and (C); the largest observed rank is $5$, the
largest core depth is $3$, and the largest ray support is $4$. These finite
checks are implementation audits, not substitutes for the proof or a height
estimate.

The argument uses the maximal-independent-set spanning lemma, the elementary
polyhedral cone argument above, and the singleton-core peeling lemma in
[`dense_box_model_reduction.md`](dense_box_model_reduction.md). This is a
structural reformulation, not a new asymptotic bound: no estimate
$\sum_i k^{\sigma_i}\le\exp(O((\log k)^2))$ is currently known here.
