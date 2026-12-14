# Cross-layer reflection matching rigidity

This note treats a structured case of the unresolved cross-layer problem:
each selected pair of independent layers is almost matched by one
sum-witness value. In the exact case, centers factor on each graph component;
a bipartite component carries two opposite copies of one template, while a
non-bipartite component forces that template to be centrally symmetric. The
approximate all-pairs case yields a large independent set. The missing step
for the full asymptotic problem is to extract such a coherent one-center
subsystem from general witness patterns.

## Exact non-bipartite matching theorem

Let $G$ be a torsion-free abelian group, $A\subseteq G$ finite, and
$S_1,\ldots,S_t\subseteq A$ pairwise disjoint sets of a common size
$m\ge1$. Assume each $S_i$ is sum-avoiding relative to $A$. Let $H$ be a
connected non-bipartite graph on $[t]$. For every edge $ij\in E(H)$,
suppose there is a witness $c_{ij}\in A$ such that
\[
  c_{ij}-S_i=S_j.
\]
Assume every cross-layer conflict is one of these designated matching
edges; in particular, no conflict occurs between layers nonadjacent in
$H$.
Then
\[
  M(A)\ge t\left\lfloor\frac m2\right\rfloor.             \tag{1}
\]

### Proof

Work in $V=G\otimes_{\mathbb Z}\mathbb Q$, and choose a root $r$ on an
odd cycle of $H$. Composing the reflection maps $x\mapsto c_{ij}-x$
around that cycle gives
\[
 S_r=C-S_r
\]
for an alternating sum $C$ of the cycle's centers. Put $d_r=C/2$ and
$T=S_r-d_r$, so $T=-T$. For any vertex $i$, compose the reflection maps
along a path from $r$ to $i$. This shows that $S_i$ is a translate of
either $T$ or $-T$; since $T=-T$, there is some $d_i\in V$ with
$S_i=d_i+T$.

For each edge $ij\in E(H)$, the relation $S_j=c_{ij}-S_i$ now says that
the finite set $T$ is invariant under translation by
$c_{ij}-d_i-d_j$. A nonempty finite subset of a torsion-free group has no
nonzero translation period, so $c_{ij}=d_i+d_j$ on every edge.

Choose a rational linear functional $\ell$ on the span of $T$ that is
nonzero on every nonzero element of $T$. Symmetry gives
$T^+=\{u\in T:\ell(u)>0\}$ with $|T^+|=\lfloor m/2\rfloor$.
The set $B=\bigcup_i(d_i+T^+)$ has no internal conflicts because each
$S_i$ is independent. For $x=d_i+u$ and $y=d_j+v$ in distinct layers,
\[
 x+y=c_{ij}+u+v,\qquad \ell(u+v)>0,
\]
so $x+y\ne c_{ij}$. By hypothesis every cross-layer conflict would have
to use that witness. Thus $B$ is independent and proves (1). $\square$

The connected non-bipartite graph condition in this first formulation is
used only to force a common symmetric template. It is not needed for the
independent-set conclusion, as the next extension shows. The complete-pair
setting is the special case $H=K_t$ for $t\ge3$.

### Extension to arbitrary matching graphs

The exact independent-set conclusion does not require $H$ to be connected
or non-bipartite. More generally, suppose all but at most $R$ cross-layer
conflict edges are designated matching edges; the exceptional edges may
occur between nonadjacent layers or use other witnesses on an edge of $H$.
Then for **any** graph $H$ on the layer indices,
\[
                         M(A)\ge t\left\lfloor\frac m2\right\rfloor-R.
\tag{1'}
\]
The center-factorization statement has a bipartite version: on each
connected component there are $d_i\in G\otimes\mathbb Q$ and signs
$\varepsilon_i\in\{+1,-1\}$ such that
\[
 S_i=d_i+\varepsilon_i T,
 \qquad c_{ij}=d_i+d_j\quad(ij\in E(H)),
\tag{2'}
\]
for a finite template $T$ of size $m$. If the component is non-bipartite,
$T$ can be recentered to satisfy $T=-T$, and the signs then become
irrelevant.

**Proof.** Work in $V=G\otimes_{\mathbb Z}\mathbb Q$. Treat each connected
component separately. For a nontrivial component choose a root and a spanning
tree. Set $T=S_r$, $d_r=0$, and $\varepsilon_r=1$. Along each tree edge
$ij$, oriented from parent to child, define
\[
 d_j=c_{ij}-d_i,\qquad \varepsilon_j=-\varepsilon_i.
\]
The reflection identity gives $S_i=d_i+\varepsilon_iT$ throughout the
tree. For any other edge $ij$, put $a_{ij}=c_{ij}-d_i-d_j$. Substitution
into $S_j=c_{ij}-S_i$ gives
\[
 \varepsilon_jT=a_{ij}-\varepsilon_iT.
\]
If $\varepsilon_j=-\varepsilon_i$, this says that the finite nonempty set
$\varepsilon_jT$ is invariant under translation by $a_{ij}$, hence
$a_{ij}=0$. If $\varepsilon_j=\varepsilon_i$, it says that
$\varepsilon_iT$ is centrally symmetric, so $T$ is centrally symmetric
about some point. This proves the asserted dichotomy and center factorization:
in the latter case recenter $T$ at its symmetry center and absorb the signed
center into each $d_i$; then every layer is a translate of one symmetric
template, and the same finite-translation argument gives
$c_{ij}=d_i+d_j$ on every edge. The signs on a component with no same-sign
edge give its bipartition. Isolated vertices need no relations.

For a non-bipartite component, use the positive half of the recentered
symmetric template in every layer, as in the preceding proof. This selects
$\lfloor m/2\rfloor$ points per layer and avoids each designated center.
For a bipartite component, keep the (not necessarily symmetric) template
$T$. Choose disjoint subsets $U,V\subseteq T$ with
$|U|=|V|=\lfloor m/2\rfloor$. In the $+1$ part select
$d_i+U$; in the $-1$ part select $d_i-V$. An edge joins opposite signs,
and a selected pair sums to
\[
 d_i+d_j+(u-v),\qquad u\in U,\ v\in V,
\]
where the $+1$ endpoint uses $u$ and the $-1$ endpoint uses $v$. Since
$U\cap V=\varnothing$, this is not $c_{ij}=d_i+d_j$. There are no
designated conflicts between nonadjacent layers, and each layer is
independent. For disconnected $H$, unite the selections from its components;
there are no designated conflicts between components. A singleton component
contributes its whole independent layer. The only remaining conflicts in
the selected union are among the at most $R$ exceptional edges. Delete one
endpoint of each; this loses at most $R$ further vertices and proves the
robust bound. \(\square\)

This also clarifies the bipartite case: a connected bipartite system of
**complete one-center matchings** cannot have unrelated templates. It has
one template up to sign, and complementary halves of that template avoid all
designated cross-conflicts. The obstruction for the full problem remains the
substantially broader case of partial matchings and multiple witness values
per layer pair.

### Approximate matching on a spanning forest

The same complementary-half idea only needs one-center information on a
forest, and does not require symmetric layers. Let $F$ be any forest on
$[t]$. For each edge $e=ij$, choose an orientation from parent $i$ to child
$j$, a witness $c_e\in A$, and an error $\delta_e\ge0$ such that
\[
 |S_j\mathbin{\triangle}(c_e-S_i)|\le \delta_e m.
\tag{3'}
\]
Let $h_i$ be the sum of the $\delta_e$ along the unique path from the root
of $i$'s tree to $i$ (so root vertices have $h_i=0$). Let $R$ count all
cross-layer conflict edges other than the designated $c_e$-matching edges
on edges of $F$. Then
\[
 M(A)\ge t\left\lfloor\frac m2\right\rfloor
          -\frac m2\sum_{i=1}^t h_i-R.
\tag{4'}
\]

**Proof.** In $V=G\otimes_{\mathbb Z}\mathbb Q$, for each tree root set
$T=S_r$, $d_r=0$, $\varepsilon_r=1$. Along a parent-child edge define
$d_j=c_e-d_i$ and $\varepsilon_j=-\varepsilon_i$. Write
$f_i(u)=d_i+\varepsilon_i u$. By induction and the triangle inequality,
\[
 |S_i\mathbin{\triangle} f_i(T)|\le mh_i.
\]
Both sets have size $m$, so the coordinate domain
$D_i=\{u\in T:f_i(u)\in S_i\}$ misses at most $mh_i/2$ elements of $T$.
Choose disjoint $U,V\subseteq T$ with
$|U|=|V|=\lfloor m/2\rfloor$. In a $+1$ layer retain the points
$f_i(D_i\cap U)$; in a $-1$ layer retain $f_i(D_i\cap V)$. The retained
set in layer $i$ has size at least $\lfloor m/2\rfloor-mh_i/2$.

Across a forest edge, the signs are opposite and $d_i+d_j=c_e$. Let
$u\in U$ be the coordinate selected at its $+1$ endpoint and
$v\in V$ the coordinate selected at its $-1$ endpoint. The pair sums to
$c_e+u-v$; as $U\cap V=\varnothing$, this is not $c_e$. Thus no designated
conflict survives. Each layer is independently sum-avoiding, and all remaining
cross-layer conflicts are among the $R$ exceptional edges. Delete one
endpoint per exceptional edge and sum the layer sizes to obtain (4').
\(\square\)

This forest lemma is useful when a sparse set of pairwise near-perfect
reflection matchings controls most of the cross-conflicts: it charges only
the accumulated tree error and the number of residual edges, not all
layer-pair compatibility errors. It does not itself produce that forest or
bound $R$ for a general host.

The residual-edge loss can be sharpened when the exceptional graph has a
small witness palette. Put
\[
 N=\left\lfloor t\left\lfloor\frac m2\right\rfloor
       -\frac m2\sum_i h_i\right\rfloor,
\]
and suppose $N\ge1$. Choose any $N$ vertices from the forest selection, and
let $q$ be the number of distinct sum witnesses on its exceptional conflict
edges; there are at most $R$ such edges. The witness-color triangle bound in
[`tagged_witness_triangle_bound.md`](tagged_witness_triangle_bound.md) and
Caro--Wei give, for an absolute $c>0$ and
\[
 u=\min\left(1,\sqrt{\frac{N}{96(1+q^3)}}\right),
\]
the combined estimate
\[
 M(A)\ge\max\left\{N-R,\frac{N^2}{N+2R},
 c\,uN\frac{\log(2+2uR/N)}{1+2uR/N}\right\}.
\tag{5'}
\]
Indeed, designated tree-center edges are absent from this selected graph;
each remaining witness class is a matching and every triangle is uniquely
determined by its three edge-sum values in the torsion-free group. Thus the
residual graph has at most $R$ edges and at most $q^3$ triangles, exactly the
hypotheses of the edge-count-sensitive sampling lemma. This replaces raw
vertex deletion by a palette-sensitive bound when $R$ is large but $q$ is
small.

There is also a necessary palette-growth consequence in a host with
$M(A)=k$. Let $B$ be the $N$-vertex forest selection above. It has no
designated-center edges, so every edge in $G_A[B]$ is residual. Turan's
bound and the fact that each witness color is a matching give
\[
 R\ge e(G_A[B])\ge\frac{N(N-k)}{2k},\qquad
 q\ge\frac{N-k}{k}=\frac Nk-1\quad (N>k).
\tag{6'}
\]
Thus, if a near-perfect matching forest leaves $N\gg k$ selected vertices,
its residual witness palette must contain at least about $N/k$ distinct
values. In a dyadic filtration, when these witnesses are known to lie in
specified upper shells, this becomes a lower bound on their combined mass.
It is not yet a bound on how the witnesses can be reused at later stages.

More generally, if all residual witnesses lie in a sum-avoiding set
$W\subseteq A$ of size $w$, then $q\le w$ and (6') gives
\[
                         N\le k(w+1).
\tag{7'}
\]
In particular, for a positive host with $M(A)=k$, the top dyadic shell
$W=A\cap(\max(A)/2,\max(A)]$ is sum-avoiding, so a forest whose residual
witnesses all lie there can leave at most $k(k+1)$ selected vertices.
Consequently, any much larger forest selection must export residual
witnesses into regions with nontrivial internal conflict structure, rather
than only into the top shell.

There is a logarithmically stronger palette bound when the selected set is
large. If $N\ge4k^2$, then $B$ itself is a one-block instance of the
[tagged-witness triangle theorem](tagged_witness_triangle_bound.md): its
conflicts in $A$ have exactly the $q$ residual witnesses, and $M(A)\le k$.
The one-block contraction theorem therefore gives
\[
                         q\ge c\,\frac{N\log(2k)}{k}.
\tag{7''}
\]
Unlike the raw Turan estimate (6'), this logarithmic floor is useful even
when the residual witnesses are distributed across several structured
regions. It also defines the natural near-minimal palette scale for the
energy branch below.

### Low-palette energy branch

The same setup gives an additive-energy dichotomy. Let $E=e(G_A[B])$ and,
for each residual witness $c$, let
\[
 r(c)=|\{\{x,y\}\subset B:x\ne y,\ x+y=c\}|.
\]
Then $E=\sum_c r(c)$, with the sum over the $q$ residual colors. Since
each $r(c)$ contributes pairs of equal-sum representations to the additive
energy $E_+(B)$,
Cauchy--Schwarz and Turan give, for $N>k$,
\[
 E_+(B)\ge\sum_c r(c)^2\ge\frac{E^2}{q}
 \ge\frac{N^2(N-k)^2}{4k^2q}.
\tag{8'}
\]
In particular, for any $C\ge1$, if $N\ge2k$ and $q\le C N/k$, then
\[
                         E_+(B)\ge \frac{N^3}{16Ck}.
\tag{9'}
\]
If $N\ge4k^2$ and the palette is at most a constant factor above its
forced minimum, namely $q\le C N\log(2k)/k$, the same calculation gives
\[
                         E_+(B)\ge
                         \frac{N^3}{16Ck\log(2k)}.
\tag{9''}
\]
For $N\ge4k^2$, the polynomial Balog--Szemeredi--Gowers theorem already used in
[`witness_escape_filtration.md`](witness_escape_filtration.md) therefore
extracts $B'\subseteq B$ of size at least
$N/(Ck\log(2k))^{O(1)}$ and doubling at most
$(Ck\log(2k))^{O(1)}$ if $q\le C N\log(2k)/k$. More generally, for fixed
$D\ge1$, applying the same argument at the larger cutoff gives, whenever
$N\ge4k^2$, the dichotomy
\[
 q>N k^{D-1}\log(2k)\quad\text{or}\quad
 \exists B'\subseteq B:\ |B'|\ge N/k^{O(D+1)},\ |B'+B'|\le k^{O(D+1)}|B'|.
\tag{10'}
\]
Thus a residual palette within a polynomial factor of its forced minimum
produces a structured source piece; a larger palette exports many distinct
witness values. The remaining obstruction is to turn the structured source
piece into an independent set relative to the full ambient host, since its
sums can still land in the external witness region.

## Approximate version

There is also a robust form, obtained by converting approximate pairwise
matchings into the hypotheses of
[`approximate_witness_palette_rigidity.md`](approximate_witness_palette_rigidity.md).

Let $m\ge1000$, $t\ge3$, and $0\le\delta\le10^{-3}$. Suppose the
$S_i$ are pairwise disjoint, each has size $m$, and each is sum-avoiding
relative to $A$. For every $i<j$, assume there is $c_{ij}\in A$ with
\[
 |S_j\mathbin{\triangle}(c_{ij}-S_i)|\le\delta m.          \tag{2}
\]
Let $R$ be the total number of cross-layer conflict edges whose witness is
not the designated $c_{ij}$ for their pair of layers. Then there are
symmetric cores $d_i+V_i\subseteq S_i$ of a common even size $m_0$ such
that
\[
 m_0\ge m-5.5\delta m-1,
 \qquad
 |V_j\mathbin{\triangle}(a_{ij}+V_i)|\le23\delta m+2,
 \quad a_{ij}=c_{ij}-d_i-d_j.                              \tag{3}
\]
In particular, for the stated $m,\delta$ the compatibility errors are at
most $1/12$. Applying the approximate palette-rigidity theorem with
$P_{ii}=\varnothing$ and $P_{ij}=\{a_{ij}\}$ for $i<j$ gives
\[
 M(A)\ge t\left\lfloor\frac{m_0}{2}\right\rfloor
             -\frac{t m_0}{12}-R.
\]
Consequently, if $R\le t m_0/12$, then $M(A)\ge t m_0/3$.

### Proof of the core reduction

Use the same rational vector space and centers as in the exact proof:
\[
 2d_1=c_{12}+c_{13}-c_{23},\qquad d_i=c_{1i}-d_1\ (i\ge2),
 \qquad T_i=S_i-d_i.
\]
Distances below are symmetric-difference cardinalities, invariant under
translation and reflection. Applying (2) to the triangle of layers
$1,2,3$ and using the triangle inequality gives
\[
 |T_1\mathbin{\triangle}(-T_1)|\le3\delta m.
\]
For $i\ge2$, (2) with the pair $(1,i)$ gives
$|T_i\triangle(-T_1)|\le\delta m$, hence
$|T_i\triangle T_1|\le4\delta m$. Therefore every layer satisfies
\[
 |T_i\mathbin{\triangle}(-T_i)|\le11\delta m.
\]
Set $U_i=T_i\cap(-T_i)$. These are symmetric and
$|U_i|\ge m-5.5\delta m$. Choose a common even size $m_0$ as large as
possible below all $|U_i|$, and trim each $U_i$ symmetrically to a set
$V_i$ of size $m_0$. Then $m-m_0\le5.5\delta m+1$.

For $i<j$, (2) becomes
$|T_j\triangle(a_{ij}-T_i)|\le\delta m$. Replacing $-T_i$ by $T_i$
costs at most $11\delta m$, and trimming $T_i,T_j$ to $V_i,V_j$ costs
at most $2(m-m_0)$. This proves (3). Since
\[
 \frac{23\delta m+2}{m_0}\le\frac1{12}
 \quad(m\ge1000,\ \delta\le10^{-3}),
\]
the cited approximate rigidity theorem applies. The exceptional edges
remain at most $R$ after restricting to the cores. $\square$

## Relevance and limitation

The conclusion would settle any large family of layers for which almost
every cross-layer conflict is concentrated on one nearly complete
reflection matching per pair. The unrestricted problem does not currently
provide this hypothesis: a pair can distribute its conflicts among many
partial witness matchings, and neither the shell-capacity bounds nor the
current additive-energy estimates force one color to cover almost all
vertices. The theorem isolates a concrete stability target for that step.
