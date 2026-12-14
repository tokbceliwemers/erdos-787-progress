# Edge-sum coloring and cumulative separator loss

This note sharpens the one-cut separator bound and makes its recursive
consequence quantitative. It is still a reduction, not a proof of the
quasipolynomial extremal bound.

For the group formulation, choose an additive map λ into the reals that is
positive and injective on the finite host. This can be obtained by a
generic perturbation of any map already positive on the host: positivity
is an open condition on finitely many values, and injectivity excludes
only finitely many hyperplanes. For hosts in the positive reals, use the
identity map.

## 1. A coloring lemma for a small sum palette

Let G be a finite simple graph whose vertices have distinct real labels,
and suppose the sums of endpoint labels on its edges take at most b
distinct values. Then

    χ(G) ≤ max(1, floor((b + 3) / 2)).

For the nonempty-edge case, take a vertex-minimal r-chromatic induced
subgraph K. It has minimum degree at least r − 1. Let u and v be its
least- and greatest-labeled vertices. The r − 1 or more edges at u
give distinct sums at most u + v; the edges at v give distinct sums
at least u + v. The two collections overlap in at most u + v, so
b ≥ 2r − 3. The edgeless case has chromatic number one.

## 2. Sharpened one-cut budget

Use the additive-relation hypergraph H_A and components C_i of H_A − S as
in relation_hypergraph_separator_decomposition.md. Set

    rho(s) = max(1, floor((s + 3) / 2)).

Then

    sum_i M(C_i) ≤ rho(|S|) M(A).

Proof: choose maximum independent B_i ⊆ C_i, and put B = union_i B_i.
If x,y ∈ B have x + y = z ∈ A − S, then {x,y,z} is an edge of H_A − S,
so all three vertices lie in one component. This contradicts the
independence of that component's B_i. Thus every conflict in G_A[B] is
witnessed by an element of S, so its endpoint sums use at most |S|
distinct values. By the coloring lemma, χ(G_A[B]) ≤ rho(|S|); the largest
color class is independent in the original host. This gives the inequality.

The stronger adaptive form replaces |S| by the number of distinct witness
values actually realized by conflict edges on the chosen union B. The
previous (|S| + 1) M(A) estimate follows immediately, while this improves
its leading separator factor by roughly two.

## 3. A recursive separator-tree criterion

Consider a finite recursive decomposition to singleton leaves. At an
internal node v, the host A_v is partitioned into a separator S_v and the
components C_i of H_(A_v) − S_v. Make the children consist of those
component hosts and one singleton child {s} for each s in S_v. Recurse on
each nonsingleton component. Suppress a useless unary node with empty
separator. Thus every leaf is one vertex of A, and each vertex appears in
exactly one leaf. Put s_v = |S_v| and define

    sigma(s) = rho(s) + s,
    Q = max over leaves ℓ of product over internal v on root-to-ℓ path sigma(s_v).

Then, for k = M(A),

    |A| ≤ Qk.

Indeed, at node v the sum of the child budgets is at most

    sum_i M(C_i) + s_v ≤ rho(s_v) k_v + s_v ≤ sigma(s_v) k_v,

where k_v = M(A_v) ≥ 1. Induction up the tree bounds the sum of all
singleton-leaf budgets below v by k_v times the largest descendant path
product. At the root, every singleton leaf has budget one, so that sum is
exactly |A| and the claimed bound follows.

Consequently, if every host with M(A)=k admits such a decomposition with

    Q ≤ exp(C (log(2k))^2),

then |A| ≤ exp(O((log k)^2)), the desired scale. Polynomial Q would imply
the stronger |A| ≤ k^O(1), which is incompatible with Ruzsa's
quasipolynomial-size examples. The separator route must establish a
quasipolynomial cumulative path-loss bound; a polynomial bound is neither
necessary nor consistent with the known construction.

## 4. Budget-aware separator-tree criterion

The term `+s_v` in the old path factor treats every separator vertex as if
it multiplied the entire descendant host. The recursive budget gives a
sharper factor that depends on the independence number at that node.

At each internal node `v`, choose a maximum independent set `B_i` in each
component `C_i` of `H_(A_v)-S_v`, and put `B = union_i B_i`. Define

    q_v = min |{x+y in S_v : x,y in B, x != y}|,

where the minimum is over all such choices of maximum independent sets
`B_i`. Then the one-cut proof gives

    sum_i M(C_i) <= rho(q_v) k_v,       k_v = M(A_v).

Indeed, every conflict in `B` must have its witness in `S_v`, and the
edge-sum coloring lemma applies to the *realized* witness palette, not the
whole separator. The singleton children `{s}`, for `s in S_v`, each have
independence number one, so

    sum_{u child of v} M(A_u) <= rho(q_v) k_v + s_v.

Write `R_u = |A_u|/M(A_u)`. Since the children partition `A_v`,

    R_v <= (rho(q_v) + s_v/k_v) max_{u child of v} R_u.

Consequently, for a fixed recursive decomposition to singleton leaves, set

    beta_v = rho(q_v) + s_v/k_v,
    Q_* = max over leaves ell of product over internal v on root-to-ell path beta_v.

Induction from the singleton leaves gives the sharper bound

    |A| <= M(A) Q_*.

This refines the previous factor `rho(s_v)+s_v`: `q_v <= s_v` and
`s_v/k_v <= s_v`. It also has the correct neutral factor one when an
empty separator splits the relation hypergraph into components. The useful
research question is whether actual positive hosts admit trees for which
the products of `rho(q_v)+s_v/k_v` are quasipolynomially bounded. No such
universal decomposition estimate is known here; the criterion is not a
solution of the asymptotic problem.

## 5. Edge-count refinement for sparse core conflicts

The realized palette can be supplemented by the actual number of core
conflicts. For one choice of maximum component cores, let `B` be their
union, `K = |B| = sum_i M(C_i)`, `q` the number of distinct witnesses of
edges in the induced graph `F = G_(A_v)[B]`, and `e = |E(F)|`. Every edge of
`F` is witnessed in `S_v`, as above. Since `alpha(F) <= k_v`, three
independent estimates give

    K <= rho(q) k_v,
    K <= k_v + e,
    K <= (k_v + sqrt(k_v^2 + 8 k_v e))/2.

The second follows by deleting one endpoint per edge. For the third,
Caro--Wei and Cauchy--Schwarz give

    alpha(F) >= sum_{x in B} 1/(d_F(x)+1)
              >= K^2/(K+2e),

which combined with `alpha(F) <= k_v` yields the displayed root bound.
Minimize the resulting dimensionless factor over all choices of maximum
component cores:

    theta_v = min_B min{ rho(q), 1+e/k_v,
                         (1+sqrt(1+8e/k_v))/2 }.

Then `sum_i M(C_i) <= theta_v k_v`, and the recursive path factor improves
to `theta_v + s_v/k_v`. This can improve the palette-only factor when a
small number of realized witnesses supports only a sparse conflict graph
on the selected cores. It does not eliminate the hard case where the core
conflicts are dense enough to make all three estimates comparable.

### One realized witness: near-extremal cuts are almost reflection-invariant

Suppose a maximum-core family has exactly one realized witness `c`, and let
`F` be its conflict graph on the union `B` of the cores. Since each fixed
witness gives a matching, `F` itself is a matching. Write `K=|B|`, `e=|E(F)|`,
and `u=K-2e` for the number of unmatched vertices. As `alpha(F)<=k_v`,
`alpha(F)=K-e` gives

    e >= K-k_v,       u <= 2k_v-K.

In particular `K<=2k_v`. The reflection `r_c(x)=c-x` exchanges the endpoints
of every matched edge. Hence at least `2e` vertices of `B` belong to
`B intersect r_c(B)`, so

    |B symmetric-difference r_c(B)| <= 2u <= 4k_v-2K.

Thus whenever `K >= (2-epsilon)k_v`, the whole selected core union is within
`2 epsilon k_v` points (in symmetric-difference distance) of its reflection
about `c/2`; all but at most `epsilon k_v` core vertices lie in witness pairs.
Each pair is witnessed by the separator vertex `c`; its endpoints may lie in
the same component, because component cores are independent only relative to
their component hosts, not to the full host `A_v`. This does not by itself
bound the depth of repeated one-witness cuts, but it reduces their
near-maximal-loss case to a concrete approximate-reflection problem that can
be combined with the palette-rigidity
lemmas. If the same core union occurs at several such cuts, the separate
[reflection-center lemma](reflection_center_rigidity.md) bounds the number of
distinct centers by `1+8d` when their common defect is at most `d<=K/8`;
coherence of these core unions along a path is still missing.

## 6. Triangle refinement for the dense-core regime

The induced core graph `F` has more structure than an arbitrary graph with
`q` edge colors. Its maximum degree is at most `q`, because a fixed vertex
and a fixed witness determine at most one neighbor. Moreover, each ordered
triangle `(x,y,z)` maps injectively to its three witnesses
`(x+y,y+z,z+x)`: the witnesses recover the vertices through
`2x=(x+y)+(x+z)-(y+z)`, and the ambient group is torsion-free. Hence `F`
has at most `q^3` ordered triangles.

Apply the one-block case of the tagged witness triangle bound in
`tagged_witness_triangle_bound.md` to `F`, with `K` vertices, palette size
`q`, maximum degree at most `q`, and at most `q^3` ordered triangles. For an
absolute constant `c>0`,

    k_v >= c K/(q+1) * log(2 + q*min(1,sqrt(K/(1+q^3)))).

For `q>=1`, put `x=K/q`. Then

    q*sqrt(K/(1+q^3)) = sqrt(q^3*x/(1+q^3)) >= sqrt(x/2),

so `q*min(1,sqrt(K/(1+q^3))) >= (1/sqrt(2))*min(q,sqrt(x))`.
Together with `q/(q+1)>=1/2`, this yields

    k_v >= c' x * log(2 + min(q,sqrt(x)))

for another absolute `c'>0`. Set `L=log(2+min(q,sqrt(k_v)))`. If
`x<=sqrt(k_v)`, then `L<=log(2+sqrt(k_v))<=C sqrt(k_v)`, so
`x<=C k_v/L`. If `x>sqrt(k_v)`, then
`log(2+min(q,sqrt(x))) >= log(2+min(q,k_v^(1/4))) >= L/2`;
the last inequality follows from `2+t >= sqrt(2+t^2)`. Thus again
`x<=C k_v/L`, proving

    K <= C k_v q / log(2 + min(q,sqrt(k_v)))

with an absolute `C`. 

Combining this with the palette and edge-count estimates gives, for each
core family with `q>=1`,

    K <= k_v * min{ rho(q), 1+e/k_v,
        (1+sqrt(1+8e/k_v))/2,
        C q/log(2+min(q,sqrt(k_v))) }.

If `q=0`, then `F` is edgeless and `K<=k_v`. Minimize this factor over
maximum-core choices to obtain a further valid path criterion after adding
`s_v/k_v`. The triangle term saves a logarithm for growing palettes, but is
only a constant factor for `q=O(1)`; repeated one-witness cuts remain
uncontrolled. The triangle theorem is an established input in this
workspace, not a new proof of that theorem.

## 7. Verification status

The coloring lemma and tree estimate have short direct proofs above. The
script code/verify_separator_chromatic_sharpening.py checks the sharpened
one-cut inequality for every positive host A ⊆ {1,...,8} and every
separator S ⊆ A. Finite verification is a consistency check, not part of
the general proof.

The realized-palette budget is audited separately by
code/verify_budget_aware_separator_tree.py. It checks 255 positive hosts,
6,560 host/separator pairs, and 8,112 choices of maximum component cores
through {1,...,8}. The recursive path-product conclusion follows by the
induction above; the finite audit is not evidence for a universal bound on
those products.

The same audit also checks the edge-count and Caro--Wei inequalities with
exact integer comparisons for every maximum-core choice in that range. It
checks the maximum-degree and ordered-triangle witness counts needed for
Section 6, but does not verify the general Shearer-based triangle theorem.
