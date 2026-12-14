# Matching capacity across dyadic witness layers

This lemma quantifies the sparse-palette branch of the cross-layer problem.
It converts the global independence cap into a lower bound on the number of
distinct (upper endpoint, witness) pairs needed to connect independent cores
in many lower layers to one upper layer.

Let $A$ be a finite set in a torsion-free abelian group, with
$M(A)=k$. Let $U_0,\ldots,U_t$ be pairwise disjoint subsets of $A$. For each
$i$, choose an independent set $I_i\subseteq U_i$ in the conflict graph
induced on $U_i$, and write $p_i=|I_i|$. For each $\ell$, let
$P_\ell\subseteq A$ contain every witness $x+y\in A$ with
$x\in I_i$, $y\in I_\ell$, and $i<\ell$.

## Theorem

For every such choice,
\[
 \sum_{i<j}(p_i+p_j-k)_+ \le p_j|P_j|,
 \qquad (u)_+=\max(u,0).                                   \tag{1}
\]

There is also a cumulative edge-capacity form. For
$B_j=\bigcup_{i=0}^j I_i$ and $N_j=\sum_{i=0}^j p_i$,
\[
 \frac{N_j(N_j-k)}{2k}
 \le e(G_A[B_j])
 \le \sum_{\ell=1}^j p_\ell|P_\ell|.                       \tag{2}
\]
The first inequality is Turán's bound because
$\alpha(G_A[B_j])\le k$. For the second, every edge in $G_A[B_j]$
joins two distinct layers. Orient it toward its higher-index endpoint
$y\in I_\ell$ and map it to $(y,x+y)\in I_\ell\times P_\ell$. As in
(1), this map is injective: the image recovers the lower endpoint
$x=(x+y)-y$, and hence the edge and its layer pair.

### Proof

For each $i<j$, form the bipartite conflict graph between $I_i$ and $I_j$.
Its independence number is at most $k$, since any independent set in this
induced graph is independent in the original host. By Kőnig's theorem,
the maximum matching number $\nu_{ij}$ equals the minimum vertex-cover size,
and therefore
\[
 \nu_{ij}=p_i+p_j-\alpha(G_A[I_i\cup I_j])
          \ge (p_i+p_j-k)_+.
\]
Choose a maximum matching $M_{ij}$. Map each of its edges $(x,y)$, with
$x\in I_i$ and $y\in I_j$, to $(y,x+y)\in I_j\times P_j$. This map is
injective across all $i<j$: from $(y,z)$ one recovers $x=z-y$, and the
sets $I_i$ are disjoint. Thus
\[
 \sum_{i<j}\nu_{ij}
 =\left|\bigsqcup_{i<j}M_{ij}\right|
 \le |I_j\times P_j|=p_j|P_j|.
\]
Combining the inequalities proves (1). $\square$

## Dyadic-shell consequence

For a positive host, write $m=\min A$ and partition into
$A_0=A\cap[m,2m]$ and
$A_i=A\cap(2^im,2^{i+1}m]$ for $i\ge1$. If $i<j$, positivity and the
dyadic endpoints imply that every host witness of a cross-pair from
$A_i\times A_j$ lies in $A_j\cup A_{j+1}$. Taking
$U_i=A_i$ and
$P_j=(A_j\cup A_{j+1})\cap A$ in (1) gives
\[
 \sum_{i<j}(p_i+p_j-k)_+
 \le p_j(m_j+m_{j+1}),\qquad p_i=\alpha(G_A[A_i]).
 \tag{2}
\]
Empty intermediate shells are allowed.

The cumulative edge-capacity form above yields, for every shell prefix,
\[
 \frac{N_j(N_j-k)}{2k}
 \le \sum_{\ell=1}^j p_\ell(m_\ell+m_{\ell+1}),
 \qquad N_j=\sum_{i=0}^j p_i.                               \tag{3}
\]
Here equation (2) is the pairwise matching-capacity bound and equation (3)
is the prefix bound.

For example, if $r$ earlier shells and shell $j$ all have
$p_i\ge(1/2+\varepsilon)k$, then (2) yields
\[
 m_j+m_{j+1}\ge 2\varepsilon r.
\]
So many layers whose local independent cores exceed half the global budget
force a correspondingly large upper witness region. Equivalently, if
$p_i=p_j=k$ for $r$ earlier shells, then $m_j+m_{j+1}\ge r$.

## What it does not yet prove

The estimate is active when the selected layer-independent sets have
$p_i+p_j>k$. It gives no charge in the critical regime where all such cores
have size at most $k/2$, and its linear mass lower bound alone does not
control the number of occupied scales. The remaining task is to combine
(1)--(3) with additive compatibility among the witness regions, or to
extract larger compatible cores from the sparse palettes.

The finite audit is in
[../code/verify_layer_matching_capacity.py](../code/verify_layer_matching_capacity.py).
