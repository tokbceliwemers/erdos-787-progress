# Research plan: prove or disprove the square-root asymptotic

**Status:** the asymptotic target remains open. This file records the target,
proved reductions, audits, and unresolved gaps; none of the reductions below
settles the unrestricted problem.

## 1. The precise question

For a finite set $A\subset\mathbb Z$, let $G_A$ have vertex set $A$, with
an edge $xy$ when $x\ne y$ and $x+y\in A$, and write
$\alpha_A=\alpha(G_A)$. The central endpoint question is whether there are
absolute constants $c,C>0$ such that
$$
  \exp(c\sqrt{\log n})\le g(n)\le \exp(C\sqrt{\log n})
$$
for every sufficiently large $n$. The upper bound is supplied by Ruzsa's
construction. The open task is the matching lower bound. The convenient
equivalent extremal target is
$$
  n_{\max}(k):=\max\{|A|:\alpha_A\le k\}
       \le \exp(C_0(\log k)^2).                 \tag{T}
$$
The inverse-profile discussion in
[asymptotic_core_lemma.md](asymptotic_core_lemma.md) explains this
equivalence without assuming $g(n)$ is monotone.

There are two distinct possible negative results:

* **Disprove square-root order:** construct $A_j$ with
  $\alpha_{A_j}=k_j\to\infty$ and
  $$
    \frac{\log |A_j|}{(\log k_j)^2}\longrightarrow\infty.
                                                        \tag{D}
  $$
  Equivalently, the extremal profile violates every bound of the form (T).
* **Disprove only Ruzsa's leading constant:** find hosts for which
  $\log\alpha_A/\sqrt{\log|A|}$ has liminf strictly below
  $\sqrt{8\log 2}$. This does not disprove square-root order.

## 2. First checkpoint: establish a clean, reliable baseline

Before building on the repository's exploratory notes:

1. Recheck the definitions, integer/Freiman reduction, distinct-endpoint
   convention, and one-sided $g$--$n_{\max}$ implications in
   [asymptotic_problem.md](../problems/asymptotic_problem.md).
2. Separate published unconditional inputs from sketches, conditional
   arguments, computational evidence, and restricted-family results. In
   particular, do not use an unverified configuration-count or local-density
   backend as an established asymptotic bound.
3. Audit the proof of (T)'s inverse-profile equivalence in
   [asymptotic_core_lemma.md](asymptotic_core_lemma.md); retain it as a
   reduction, not as progress toward (T).
4. Record Ruzsa's family as the calibration test: it forces any proposed
   universal proof to allow
   $\log n_{\max}(k)\ge(1/(8\log2)-o(1))(\log k)^2$.

**Deliverable:** a one-page ledger of unconditional lemmas and exact
dependencies. Any later theorem must identify which ledger entries it uses.

## 3. Proof program

### P1. Aim directly at the independent-set statement

Prove (T), or equivalently show that every sufficiently large $A$ contains
a sum-avoiding subset of size at least
$\exp(c\sqrt{\log |A|})$. This avoids prematurely committing to a
complete-configuration reduction. A potentially useful stronger interface is
the near-ambient $X\subseteq Y$ statement in Section 2 of
[asymptotic_core_lemma.md](asymptotic_core_lemma.md), but it is not necessary
for the first proof attempt: setting $X=Y=A$ is enough.

### P2. Convert small independence into controlled additive structure

If $\alpha_A\le k$, Turán's theorem gives, for every $U\subseteq A$,
$$
  e(G_A[U])\ge \frac{|U|(|U|-k)}{2k}.
$$
Use this as a local density condition, not just as a global energy estimate.
The work package is to find a structural alternative that retains the
ambient witness condition $x+y\in A$:

* either extract a large sum-avoiding subset directly; or
* locate a structured region together with a quantitative accounting of
  every conflict whose sum lies outside that region.

The output must be strong enough at the scale $|A|\ge e^{C(\log k)^2}$.
A large structured subset alone is not sufficient because independence is
relative to all of $A$, not only to the subset.

**Refined restricted-model checkpoint.** The multiaxis refinement in
[dense_box_model_reduction.md](dense_box_model_reduction.md#1-a-shell-bound-for-a-model-with-missing-witnesses)
replaces the old single-axis shell depth by the cumulative coordinate-radius
profile. If an injective box model of $S\subseteq A$ has $d$ long axes,
$\log(|Q|/|S|)=O(d\log k)$, and only $b$ distinct external witnesses, then
the bound gives
\[
 \log |S|=O((\log k)^2+\log(b+1))
\]
when $d=O(\log k)$, every axis remains long for the required $O(\log k)$
contraction steps, and $\log(b+1)=O((\log k)^2)$. In particular, it closes
the target for a full-host model ($b=0$) with these geometric parameters.
The general proof still needs to produce such a model while controlling $b$;
unbalanced coordinate-core profiles and large external-witness sets are not
covered by this checkpoint.

The singleton-core peeling lemma in the same note sharpens the handling of
short axes: a coordinate with core depth $t$ has at most $8k^t$ vertices
outside its central slice. An empty or nonzero singleton core bounds the
whole host by $O(k^{t+1})$; a zero singleton core is witness-closed and can
be dropped at additive cost $8k^t$. The remaining challenge is to sum these
peeling costs and control a residual box whose contraction profile is
strongly unbalanced; this reduction alone is not the global theorem.

One restricted endpoint now follows: if a full-host model has polynomial
rank and every coordinate-core depth is $O(\log k)$, coordinate peeling
gives $|A|\le\exp(O((\log k)^2))$ without a density hypothesis. A new
unconditional model removes the separate model-existence issue: quotient
$\mathbb Q^A$ by the span of the host's actual sum relations. Any maximum
independent set spans this quotient, so its rank is at most $k$; choosing a
basis from it and clearing denominators embeds the entire host injectively
in $\mathbb Z^r$ while preserving every conflict. The singleton-core
peeling estimate then gives
\[
 |A|\le 1+8\sum_{i=1}^r k^{\tau_i}\quad(r\ge2),
\]
where $\tau_i$ are the coordinate core depths in that basis; rank one has
the direct bound $|A|\le13k^{\tau_1+1}$. Thus the target follows if a basis
from a maximum independent set can be found with
$\sum_i k^{\tau_i}\le\exp(O((\log k)^2))$. The missing result is a height
bound on those canonical coordinates: they may be highly unbalanced, and
the current argument supplies no uniform control. See
[freiman_relation_height_bound.md](freiman_relation_height_bound.md); its
exact audit checks the spanning assertion for all 388 maximum independent
sets across the 255 positive hosts in $[1,8]$, then checks the coordinate
embedding and peeling bound using one maximum set per host. This is finite
evidence, not a proof of a height estimate.

A second, cone-adapted coordinate basis is now available. In the dual of
the relation quotient, intersect the annihilator of the relations among
$I$ with the nonnegative orthant. Its full-dimensional rational cone has
independent extreme rays, each supported on at most $d+1$ elements of $I$,
where $d=k-r$ is the rank defect. These rays give an injective integer
model whose coordinates are nondecreasing along every chosen witness path;
when $r\ge2$, each coordinate interval contains both zero and a positive
value, so the same peeling inequality applies. This isolates the remaining
height issue as a negative-coordinate tail in monotone projections. The
proof is in
[cone_adapted_relation_coordinates.md](cone_adapted_relation_coordinates.md).
The sparse-projection estimate in
[additive_relation_rank.md](additive_relation_rank.md) controls positive
projection levels for these rays, but the coordinate-wise height argument
does not control the negative tail. The radial reformulation below avoids
that tail parameter.

A radial reformulation removes that negative-tail parameter. Choose at most
$r$ extreme rays whose positive combination is evaluation, and set
$\rho(a)=\max_i p_i(a)>0$. Mark a vertex by its maximizing ray; conflicts
within one mark add $\rho$, so dyadic shells obey the same one-step
recurrence. If $S_i$ is the total number of occupied radial shells for mark
$i$, then $|A|\le4\sum_i k^{S_i}$. For a ray with positive path coefficient
vectors bounded by $H_1,\ldots,H_m$, a superincreasing-subset-sum count gives
$S_i\le2\lceil4(m\log_2(3m)+\sum_j\log_2 H_j)\rceil$. This recovers the
fixed-rank-defect bounds using sparse-ray support $m\le d+1$. The exact
audit checks all 388 maximum sets on positive hosts through $[1,8]$. The
unrestricted problem is still the joint coefficient-height profile for
rank defect growing with $k$; see
[cone_radial_shell_bound.md](cone_radial_shell_bound.md).

### P3. Test the witness-layer route

Use the layered/witness framework in
[witness_escape_filtration.md](witness_escape_filtration.md) and the block
matrix approach in
[tagged_witness_triangle_bound.md](tagged_witness_triangle_bound.md)
only after independently checking their hypotheses and estimates. The
concrete goals are:

1. Define a weighted witness matrix between layers and prove an extraction
   lemma that turns its degree/triangle information into a large set of
   vertices with controlled cross-layer conflicts.
2. Exploit the additive fact that a fixed witness $c$ pairs $x$ only with
   $c-x$. Extend the exact one-palette rigidity result in
   [single_witness_palette_rigidity.md](single_witness_palette_rigidity.md)
   to partial matchings, multiple witnesses per layer pair, or a quantified
   error set.
3. State every loss explicitly (discarded vertices, palette size, number of
   layers, and ambient witnesses). Check that the final retained set has
   more than $k$ vertices under the proposed $e^{C(\log k)^2}$ size
   hypothesis.

The exact rigidity lemma is a seed, not the missing theorem. The first
milestone here is a valid quantitative lemma; if arbitrary small-error
versions fail, identify a sharp counterexample and revise this route.

### P4. Avoid the known bottleneck

Do not spend the main effort merely improving the exponent in a theorem whose
last step is extracting a complete $k$-configuration. The random-Cayley
obstruction recorded in [asymptotic_core_lemma.md](asymptotic_core_lemma.md)
blocks that route from reaching (T). Any use of midpoint configurations
should be weaker than a complete configuration and should come with a proof
that it yields a large independent set in the original $G_A$.

### P5. Proof acceptance tests

A proposed proof counts only if it:

* proves an unconditional bound $n_{\max}(k)\le e^{C(\log k)^2}$ for all
  sufficiently large $k$;
* tracks the original host $A$ through every localization or quotient;
* handles repeated sums, diagonal pairs, ties/zero, and the distinct-pair
  convention exactly;
* does not infer a global independent set from independence in a proper
  subset of the host;
* reproduces the Ruzsa calibration rather than implying a smaller universal
  upper size for bad hosts.

## 4. Disproof / construction program

### D1. Search for a genuinely super-quasipolynomial bad host

The decisive target is (D), not just a better finite example or a change in a
constant. Seek constructions outside the already studied common-center
dyadic lattice-tower families; the tower obstruction notes are restricted
family results and do not rule out other constructions.

Candidate families to test include altered radix/carry systems, unequal or
non-centered layer geometries, and additive realizations of dense graph
templates. For each family, calculate both quantities independently:

* a lower bound on
  $\log |A_j|/(\log k_j)^2$ tending to infinity;
* a rigorous upper bound $\alpha(G_{A_j})\le k_j$.

The one-level graph-template shortcut is ruled out: if a linearly independent
positive base `B` is augmented only by the pair sums corresponding to edges
of an abstract graph `H`, then the witness layer is itself sum-avoiding.
Consequently, `M(A)<=k` forces both `|E(H)|<=k` and `alpha(H)<=k`, whence
`|B|<=2k` by Turan and `|A|<=3k`. See
[`sparse_palette_local_obstruction.md`](sparse_palette_local_obstruction.md).
Any useful graph-template disproof must therefore use additive dependencies
or at least two interacting witness layers.

The second item is the hard certification step. A dense abstract graph or a
large number of witness values is not enough unless it is realized by sums
inside the same host and every independent set is bounded.

### D2. Use computation as a falsification filter

For each finite parameter choice, construct the host exactly, enumerate its
sum-conflict graph, and compute or certify its independence number. Reject
families whose apparent gain disappears after accounting for cross-layer
sums, carries, or an overlooked large independent set. Small instances can
falsify a proposed invariant or expose a missing case; they cannot establish
(D).

### D3. Construction acceptance tests

A disproof must provide an explicit infinite sequence, exact host membership,
and a proof that every independent set has size at most $k_j$. Then verify
the limit in (D). If the construction only achieves
$\log |A_j|=O((\log k_j)^2)$, it may improve constants but does not refute
square-root order.

## 5. Decision tree and milestones

1. **Baseline audit passes:** freeze a short list of unconditional inputs;
   quarantine every conditional or unverified claim.
2. **First lemma:** either prove a quantitative approximate-palette/ambient
   extraction lemma, or find a counterexample to the proposed lemma and
   specify the obstruction.
3. **Branch A — proof:** insert the lemma into a complete argument for (T),
   then translate (T) to the lower bound for $g(n)$. A bound with an
   unspecified constant settles the order; the sharp constant requires the
   coefficient $1/(8\log2)$ in the $n_{\max}$ profile.
4. **Branch B — disproof:** turn a candidate construction into a rigorous
   sequence satisfying (D). Distinguish this from only beating Ruzsa's
   constant.
5. **If neither branch closes:** use the profile at other exponents
   (Section 8 of [asymptotic_core_lemma.md](asymptotic_core_lemma.md)) to
   report the strongest proved exponent and the exact remaining gap, without
   describing the problem as solved.

## 6. Immediate lemma now established; next bridge

The quantitative reflection step is now proved in
[approximate_witness_palette_rigidity.md](approximate_witness_palette_rigidity.md):
if each layer pair has one approximately compatible reflection center—or
several centers each reflecting almost all of the layers into one another—
then layer-specific projection cutoffs avoid every designated-center
conflict. Only one extremal-offset error per layer is paid, giving
\[
 \alpha(G_A[S_1\cup\cdots\cup S_t])
 \ge t\lfloor m/2\rfloor-m\sum_i\eta_i-R.
\]
This remains useful even for many palette colors, provided each individual
color is near-complete. It still excludes palettes consisting of many sparse
matchings; witness escape does not provide near-complete reflection
compatibility.

The obstacle is concrete, not just a proof gap: in
[sparse_palette_local_obstruction.md](sparse_palette_local_obstruction.md),
a symmetric \(2r\)-point layer induces \(K_{2r}\) minus a matching, yet every
actual witness color supports only one pair. Its witness layer has a large
independent set, so the proof needs a cross-layer coupling argument rather
than a local heavy-color claim.

The next task is the palette-reduction step: starting from arbitrary
multi-witness layer pairs in \(G_A\), either extract approximately
reflection-compatible sublayers with aggregate error small enough for this
lemma, or prove that the residual multi-witness graph already has an
independent set larger than \(k\). Explicitly track the selected per-layer
errors \(\eta_i\) and the exceptional edge count \(R\); the sufficient scale
is
\[
 t\lfloor m/2\rfloor\gg k,\qquad
 m\sum_i\eta_i=o(tm),\qquad R=o(tm).
\]
If a proposed palette reduction fails, seek an explicit torsion-free
additive example and use it to redirect the proof/disproof branches.

An additional unconditional reduction is now recorded in
[positive_rank_from_independence.md](positive_rank_from_independence.md):
the nested witness quotient budget gives
\(\operatorname{rank}\langle A\rangle\le 2M(A)\) for arbitrary finite
real hosts (and \(\le M(A)\) for a positive host). More precisely, for a
positive host a maximum independent set \(I\) generates the whole additive
group: every \(x\in A\) has a witness path \(x\mapsto x+b_1\mapsto
\cdots\mapsto b_*\in I\), hence \(x=b_*-\sum b_i\). This does not yet
control the path lengths or collisions of these representations, so it
does not imply (T).

The path-count reduction and its obstruction are recorded in
[short_generator_path_reduction.md](short_generator_path_reduction.md).
An \(O(\log k)\) shortest-path radius would imply
\(|A|\le\exp(O((\log k)^2))\), but the explicit family \(A_N=T\cup U\)
there disproves this path-radius lemma: every maximum independent set
has radius \(\Omega(k^{1/3})\), while \(|A_N|=\Theta(k)\). The
exponential number of paths from the bottom to the top collapses to one
endpoint by additive telescoping. The finite construction and its exact
conflict graph are checked by
[verify_path_collision_family.py](../code/verify_path_collision_family.py).

A natural high-size repair—either \(|A|\le k^{C_0}\) or some maximum
independent set has \(O(\log k)\) path radius—is also false. The
padding construction in
[disjoint_union_path_radius_obstruction.md](disjoint_union_path_radius_obstruction.md)
combines a quasipolynomial-size Ruzsa component with a subdominant
long-radius component. Bridging each of at most \(k\) relation components
even makes the full sum-relation hypergraph connected while preserving
the obstruction. This
removes path radius as a stand-alone route; any path argument must use
more than radius, even after additive components are factored out.

**Current outcome:** the workspace contains the rank reduction and an
unconditional approximate reflection-palette lemma under near-complete
matching hypotheses, but neither proves (T) nor gives a sequence
satisfying (D). The short-path route and its high-size dichotomy salvage
are now eliminated. The next proof milestone must be additive-component
invariant—e.g. a collision-sensitive endpoint bound that survives
telescoping—or must use a different route to (T). The construction branch
still requires a genuinely super-quasipolynomial bad-host family. The
asymptotic problem is not solved.

Separately, the corrected Dec. 5 internal synthesis and its referee audit
give a conventional intermediate lower bound
\(g(n)\gg(\log n)^{14/13}/(\log\log n)^{22/13}\); see
[the integrated proof](luna_1_13_integrated_audit_2026-12-05.md) and
[the separate referee audit](luna_1_13_referee_2026-12-05.md). This is not
a published or externally reviewed result, a full Lean proof, a proof of
(T), a disproof via (D), or a resolution of square-root order.
The verified top-band Hilbert-cube estimate
([missing-midpoints note](luna_hilbert_cube_missing_midpoints_2026-12-05.md))
applies to near-full common charts; it does not bound genuinely sparse
transitions or arbitrary top bands.

## 8. Prioritized execution plan

This is a work queue, not a claim that the proposed route is already a proof.

### Stage 0 — freeze the theorem ledger

Label each input as `published`, `proved in this repository`, `conditional`, or `experimental`. Record the Dec. 5 internally audited `1/13` configuration chain as an intermediate conventional result, not as a proof of the square-root-order target; its exact synthesis and referee scope are linked above. The public problem listing still records Problem #787 as open; the goal here is the square-root order, not Ruzsa's leading constant. Keep the `g`-to-`n_max` conversion one-sided at every step and state the needed implication explicitly.

**Exit test:** every lemma in the selected proof chain has a complete proof, source, precise hypotheses, and stated domain.

### Stage 1 — proof branch: establish an ambient extraction lemma

Assume `A ⊂ (0,∞)` and `M(A) ≤ k`. Use a maximum independent set `I`, maximality, and the upward witness relation `x+b ∈ A` for `b ∈ I` to expose the rank-`≤k` structure, while keeping every conflict relative to the original host `A`. Magnitude layers may organize the analysis; they do not make independence hereditary.

Target a **palette-or-independent-set lemma** for disjoint layers `S_1,…,S_t ⊂ A`: either the residual multi-witness graph already contains an independent set larger than `k`, or there are retained sublayers and approximate reflection centers whose total error is small enough for the existing palette-rigidity lemma to give more than `k` vertices. The statement must count discarded vertices, palette multiplicities, exceptional edges, and conflicts whose sums leave the chosen layers.

**Falsification tests:** the sparse-palette example in `sparse_palette_local_obstruction.md` and the relation-connected long-radius examples in `disjoint_union_path_radius_obstruction.md`. A lemma handling only one heavy color or short witness paths does not pass.

**Exit test:** from `|A| > exp(C(log k)^2)`, obtain a contradiction to `M(A) ≤ k`, with explicit losses. If the palette dichotomy fails, record the exact counterexample and change mechanisms rather than adjusting constants in a false lemma.

### Stage 2 — disproof branch: test genuinely new host families

Search outside common-center dyadic lattice towers, whose obstruction is already recorded. For each candidate (unequal-scale layers, non-centered geometry, or a new carry system), enumerate all additive relations first, then prove a uniform upper bound for every independent set. Computation is for rejecting candidates and testing invariants; it is not the infinite-family proof.

**Acceptance target:** construct `A_j ⊂ Z`, with `k_j = M(A_j) → ∞`, such that

`log|A_j|/(log k_j)^2 → ∞`.

A finite improvement or a better constant within `log|A| = O((log k)^2)` does not disprove square-root order.

### Stage 3 — close and independently audit one endpoint

For a proof, establish the unconditional bound `M(A) ≤ k ⇒ |A| ≤ exp(C(log k)^2)`, then derive `g(n) ≥ exp(c sqrt(log n))`. For a disproof, verify exact host membership, all sum relations, the maximum-independent-set bound, and the limit above. Audit signs, zero, diagonal pairs, repeated sums, and the distinct-summand convention. Only after the exponent is settled should the constant `sqrt(8 log 2)` become a separate optimization problem.

**Stop condition:** if neither endpoint closes, report the strongest proved bound and the exact missing lemma; do not count reductions, experiments, or conditional chains as a solution.

## 9. New proof route: relation-hypergraph separators

An unconditional one-cut inequality is now proved in
[relation_hypergraph_separator_decomposition.md](relation_hypergraph_separator_decomposition.md):
if a separator `S ⊆ A` is deleted from the additive-relation 3-uniform
hypergraph and its remaining components are `C_i`, then
`sum_i M(C_i) ≤ (|S| + 1) M(A)`.
The reason is that cross-component conflicts can only have witnesses in
`S`, and each fixed witness contributes a matching. The finite checker
`../code/verify_relation_separator_inequality.py` exhaustively tests this
bookkeeping for all positive hosts `A ⊆ {1,...,8}`.

This result detects bridge-padded counterexamples, but one cut does not
settle the target: recursively applying it may multiply independence budgets.
The next work should therefore be sharply staged:

1. **Normalize and audit:** work with positive hosts and the exact relation
   hypergraph; retain the proof of the one-cut inequality as a proved input.
2. **Use the proved recursive criterion:** the note
   [weighted_separator_tree_criterion.md](weighted_separator_tree_criterion.md)
   first defines `sigma(s) = rho(s) + s`, where
   `rho(s) = max(1, floor((s+3)/2))`, and proves `|A| ≤ Q k` for the
   corresponding root-to-singleton product. A sharper budget-aware version
   uses the realized separator palette `q_v` and local budget `k_v=M(A_v)`,
   with factor `beta_v = rho(q_v) + |S_v|/k_v`. A quasipolynomial bound on
   the refined path product suffices for the target. Polynomial `Q` would
   force the stronger polynomial bound, already contradicted by Ruzsa's
   family.
3. **Prove or falsify the needed decomposition bound:** show every host with
   `M(A)=k` admits a singleton separator tree with
   `Q ≤ exp(O((log k)^2))`, or construct hosts requiring larger `Q`.
   Test candidates against the bridged padding family and Ruzsa examples;
   mere connectedness is not an expansion estimate.
4. **Handle the high-connectivity remainder:** prove that if no separator
   meeting the required budget condition exists, the additive relation
   hypergraph forces an independent set larger than `k`, or show that this
   implication is false with an explicit torsion-free family. This is the
   missing bridge from the one-cut lemma to the asymptotic theorem.
5. **Keep the construction branch parallel:** search for high-connectivity
   hosts with a rigorously small independence number and test the disproof
   criterion (D). Separator arguments only rule out decomposable padding;
   they do not rule out a genuinely new construction.

**Immediate deliverable:** either prove a recursive separator estimate plus
the high-connectivity alternative, or produce a counterexample to the
proposed separator criterion and redirect to a different structural
invariant. Until one endpoint acceptance test in Section 3 or 4 passes, the
asymptotic problem remains open in this workspace.

### Sharpened one-cut result

The one-cut budget has since been sharpened to
sum_i M(C_i) <= rho(|S|) M(A), with rho(s)=max(1,floor((s+3)/2)),
using the edge-sum coloring lemma in
[weighted_separator_tree_criterion.md](weighted_separator_tree_criterion.md).
That note also proves the cumulative tree bound |A| <= Q M(A) when Q is
the maximum product of rho(|S_v|)+|S_v| along a root-to-singleton path.
The new verifier tests the sharper one-cut inequality on all positive
hosts in {1,...,8}. The remaining step is still a universal
quasipolynomial bound on such a decomposition's path loss.

The tree criterion has now been tightened again: choosing maximum
independent cores in each component and counting only the separator witness
values actually realized among their conflicts gives
`sum_i M(C_i) <= rho(q_v) M(A_v)`. Including singleton separator children
then yields `|A| <= M(A) max_path product_v (rho(q_v)+|S_v|/M(A_v))`.
The checker `../code/verify_budget_aware_separator_tree.py` audits every
maximum-core choice for every separator in all positive hosts through 8.
This is a stronger decomposition test, not a universal path-product bound;
the high-connectivity alternative remains the missing step.

There is a further edge-count refinement in the same note. If a selected
maximum-core union has `e_v` conflicts and `q_v` realized witness values,
then vertex deletion and Caro--Wei give the component-budget factor
`theta_v = min(rho(q_v), 1+e_v/k_v,
(1+sqrt(1+8e_v/k_v))/2)`, minimizing over maximum-core choices. The path
factor becomes `theta_v+|S_v|/k_v`. Its exact integer inequalities are now
included in the audit (8,112 core-family cases); this can lower the loss for
sparse core-conflict graphs, while leaving the dense case as the barrier.

The same core graph also has at most `q_v^3` ordered triangles: the three
edge sums recover the triangle vertices. Apply the one-block tagged-witness
theorem with `D=q_v` and `tau<=q_v^3`. For `q_v>=1`, setting `x=K/q_v`
and inverting its logarithmic lower bound gives
`K <= C k_v q_v/log(2+min(q_v,sqrt(k_v)))`. Combine this with the palette
and edge-count caps by taking their minimum; if `q_v=0`, then `K<=k_v`.
This improves growing-palette cuts but does not improve repeated
constant-palette cuts. The finite audit checks the maximum-degree and
triangle-count premises; the general triangle theorem remains the analytic
input.

A new exact subcase handles a node whose realized palette has size one. The
core conflict graph is a matching, so if it has `K` vertices and `e` edges,
`alpha=K-e<=k_v` implies the number `K-2e` of unmatched core vertices is at
most `2k_v-K`. Reflection `x -> c-x` swaps every matched pair, giving
`|B symmetric-difference (c-B)|<=4k_v-2K`. Therefore a near-factor-two
component-budget loss forces an almost reflection-invariant core union. This
is a structural reduction for the repeated one-witness obstruction, not yet
a bound on how often that obstruction can occur along a decomposition path;
the finite audit checks 1,861 such families.
If several nodes use the same core union, [reflection-center rigidity](reflection_center_rigidity.md) limits the number of distinct one-witness
centers with defect at most `d<=K/8` to `1+8d`. This converts a coherent
near-maximal-loss chain into a defect charging problem; producing coherent
cores across nodes remains open.
The standalone theorem audit checks 255 finite sets, 2,837 possible centers, and 419 tolerance cases through [1,8].

### Dynamic-range subcase

The new note [magnitude_shell_profile.md](magnitude_shell_profile.md)
proves that a positive host with ratio max(A)/min(A) at most k^D satisfies
|A| ≤ exp((D/log 2 + o(1))(log k)^2). Its key step is that pair sums from
one dyadic shell land only in the next shell, whose size is a small witness
palette. The verifier checks every positive integer host in {1,...,12}.
This handles polynomial dynamic range but not arbitrary hosts: powers of
two have arbitrarily many occupied scales, though their independence number
equals their size. The path-collision family has long generator paths but
only polynomial dynamic range, so it is covered by this subcase. A later
stress test shows that the tempting sufficient condition “every dense shell
run has length O(log k)” is impossible: the ordinary Ruzsa family has
Theta(4^d) consecutive shells of mass at least 2k while k <= 2^(3d); see
[ruzsa_dense_shell_obstruction.md](ruzsa_dense_shell_obstruction.md).
Thus a remaining structural goal is not merely to bound run length, but to
use profile-sensitive mass growth or cross-layer witness coupling to
separate Ruzsa-scale hosts from hypothetical counterexamples. One viable
route would isolate a large bounded-width core or extract an independent
set from sparse scales together with their cross-witnesses.

The current shell audit now retains the full cross-edge matrix $e_{ij}$,
not just the per-upper-shell totals. The weighted sampling bound (H) in
[magnitude_shell_profile.md](magnitude_shell_profile.md) permits a separate
retention parameter on each shell; its multilinear maximum reduces exactly
to a finite subset optimization (I). A stronger version (J)--(K) replaces
the next-shell mass denominator by the actual within-shell witness-palette
size and is checked against (H) on all tested hosts. Exact finite tests
check 484,320 parameter vectors for (H) and 116,736 for (J) through $[1,12]$.
These bounds improve some realized hosts but do not beat the abstract
slow-drop profile under palette-only caps. The cross-edge count also gives
the localized mixed-energy inequality (L), so any sufficiently large pair
block has nontrivial additive energy; the missing bridge is to turn the
resulting structured pieces into an independent set while controlling
witnesses outside them. Palette averaging further shows that a large
$e_{ij}$ forces one witness to reflect a large subset of $A_j$ into $A_i$.
The pair inequality (M) makes this dichotomy quantitative: if the two
within-shell color-class lower bounds sum to more than $k$, then (N) forces
a large cross-edge count and hence a heavy reflection center. The missing
step is to upgrade such matched subpairs to compatible multi-layer
structure or an independent set. The next decisive step is to constrain
$(e_{ij})$ using additive compatibility across three or more layers, rather
than optimize sampling against arbitrary edge counts.

The all-shell subset inequality (P) in `magnitude_shell_profile.md` adds a
normalized Turan condition: for any shell subcollection with
$S_T=\sum_{i\in T}m_i/c_i\ge2k$, its normalized internal edge weight
$W_T=\sum_{i<j,\ i,j\in T}e_{ij}/(c_ic_j)$ is at least $S_T^2/(4k)$. This
comes from averaging (P) over random subcollections, so it is a proved
necessary condition on the full cross-edge matrix, not a separate
independence construction. It implies a pair with cross-edge density at
least $1/(2k)$ and the corresponding localized mixed-energy lower bound
(R)--(S). More generally, (U) forces normalized mass at least $S_T^2/(8k)$
on pairs whose density is at least $1/(4k)$ whenever $S_T\ge2k$.

There is also a weighted independence cap: the graph of pairs at density
$\ge\lambda/k$ has weighted independence number below
$c_\lambda k$, where $c_\lambda=2/(1+\sqrt{1-2\lambda})$ for
$0<\lambda<1/2$. This cap alone does not imply a lower bound on total
weighted edge mass when some normalized shell weights $m_i/c_i$ are tiny.
The valid all-mass lower bounds come directly from splitting $W_T$ into
pairs above and below the density threshold: (U$_\lambda$-a) for every
$S_T$, and (U$_\lambda$-b) for $S_T\ge2k$. At
$\lambda=1/(2\log(2k))$, almost the full Turan-scale mass is forced onto
pairs of density only $1/(2k\log(2k))$. A stronger Caro--Wei consequence
is available after restricting to shells with $m_i/c_i\ge1$; it does not
apply to arbitrary shell weights.

The exact finite audit checks these direct bounds and the restricted
Caro--Wei bound for $\lambda\in\{1/8,1/4\}$ on all 79,680 subset corners
through $[1,12]$; only four sampled subsets meet $S_T\ge2k$. The next
useful step is to combine this aggregate density with the additive
restrictions on three-layer compatibility, not to optimize the same
subset inequality further.

One such local compatibility transfer is now proved in
[cross_layer_four_cycle_energy.md](cross_layer_four_cycle_energy.md):
ordered 4-cycles between two layers force additive energy in their common
cross-witness palette, with an exact multiplicity bound and an explicit
balanced-density corollary. The finite audit checks 52,670 actual host/layer
instances through [1,8] and separate dense realizable examples. Its scope is
deliberately limited: a matching or near-matching cross graph has too few
4-cycles, even though such a graph can be enough to keep the union of layer
independent sets at size $k$. The next step is to charge these sparse
palettes through their later witness layers; without that charge, this new
energy transfer does not imply a bound on $S=\sum_i m_i/c_i$.

The complementary sparse-palette estimate is now proved in
[layer_matching_capacity.md](layer_matching_capacity.md). For independent
cores $I_i,I_j$ of sizes $p_i,p_j$, König's theorem forces a cross-matching
of size at least $(p_i+p_j-k)_+$. Mapping a matched edge $(x,y)$ to
$(y,x+y)$ is injective across lower layers, giving
$\sum_{i<j}(p_i+p_j-k)_+\le p_j(m_j+m_{j+1})$ in the dyadic setting.
Counting all edges in a prefix of these cores and applying Turán also gives
$N_j(N_j-k)/(2k)\le\sum_{\ell=1}^j p_\ell(m_\ell+m_{\ell+1})$.
The exact verifier checks all 255 positive hosts in [1,8], 5,360 families
of layer-independent cores, 12,180 pair cases, and 13,970 prefix cases.
These constraints charge repeated cores larger than $k/2$ but remain silent when the
per-layer independent cores are at most $k/2$; the latter is still the
critical range for the target.

A complementary scalar reduction now bounds the host size by its total
normalized palette mass $S=\sum_i m_i/c_i$:
\[
 |A|\le(k+1)e^S\left(2S+(2S+1)\frac{S+\log(k+1)}{\log2}\right).
\]
The proof uses $1+m_i\le(1+a_i)(1+m_{i+1})$ and the fact that every
occupied shell with $a_i<1/2$ forces the next shell to be at least twice
as large. This makes $S\gtrsim\log|A|$ necessary for very large hosts,
and a universal bound $S=O(\log^2 k)$ would suffice for the desired
quasipolynomial host bound. It does not close the problem: at the target
scale this only forces $S\asymp\log^2 k$, still below the $2k$ threshold
where the quadratic subset-energy condition activates. The current
bottleneck is therefore to extract cross-layer compatibility already in
this intermediate-mass regime.

### Large-shell triangle refinement

For shells of size at least \(4k^2\),
[magnitude_shell_profile.md](magnitude_shell_profile.md) now combines the
one-block witness-triangle bound with Turan's theorem to obtain
\(m_{i+1}\ge c m_i\log(2k)/k\). This sharpens the local palette recurrence
and improves the second-order term in the bounded-dynamic-range estimate.
It does not constrain a long Ruzsa-like dense run: the run can have many
shells with nearly unchanged mass. The next useful target is a cross-layer
independence estimate, not another run-length-only bound.

The same proof gives a local-budget refinement: writing
$\kappa_i=\alpha(G_A[A_i])$, whenever $m_i\ge4k^2$,
\[
 |(A_i\mathbin{\hat+}A_i)\cap A_{i+1}|
   \ge c m_i\frac{\log(2\kappa_i)}{\kappa_i},
 \qquad
 m_i\le C\frac{\kappa_i}{\log(2\kappa_i)}m_{i+1}.
\]
This improves the global-$k$ recurrence on shells with small local
independence number. It still does not control a long moderate-drop chain:
the cross-layer capacity bound charges the interactions of the local
maximum independent sets against the full shell masses, not just the
$\kappa_i$ budgets. Details are in the local-independence refinement of
[`magnitude_shell_profile.md`](magnitude_shell_profile.md).
The profile audit in
[`shell_profile_relaxation_barrier.md`](shell_profile_relaxation_barrier.md)
now shows that even this refined recurrence, both layer-matching capacity
inequalities, and the scalar shell constraints admit an abstract
moderate-drop profile with $\log |A|=\Theta(k)$. Thus the missing ingredient
must constrain realized additive witness patterns, not just local budgets
and their palette capacities.

### Consecutive-block shell inequality and its limitation

For every consecutive shell interval $[a,b]$, all conflict witnesses whose
endpoints lie in $A_a\cup\cdots\cup A_b$ lie in
$A_{a+1}\cup\cdots\cup A_{b+1}$. Applying the edge-sum coloring lemma to
the entire block gives
\[
 \sum_{i=a}^b m_i\le k\rho\!\left(\sum_{i=a+1}^{b+1}m_i\right).
\]
This is stronger than imposing the one-shell recurrence alone. The
fast geometric relaxation in
[shell_profile_relaxation_barrier.md](shell_profile_relaxation_barrier.md)
satisfies every consecutive-block inequality as well as the refined
large-shell recurrence and the degeneracy budget. The cross-layer theorem
below rejects that particular profile, so the block inequality is too weak
but not the last word.

### Monotone-shell cross-layer bound

The new estimate (C) in
[magnitude_shell_profile.md](magnitude_shell_profile.md) samples uniform
color classes from successive shells and counts all lower-to-upper cross
edges together, using that each witness and upper endpoint determine at most
one lower endpoint. If the shell masses are nonincreasing along a consecutive
run, it proves $M(A)\ge\frac18\sum_i(m_i/m_{i+1})$. Thus a run with common
ratio $q$ has length at most $8k/q$, ruling out the earlier fast geometric
profile. If a maximum shell begins a nonempty run to the top with every
ratio at least $k/\log(2k)$, this combines with $m_i\le2k m_{i+1}$ to prove
the quasipolynomial target for that host. It still permits a $q_i=8$ profile of length
$\lfloor k/2\rfloor$, whose logarithmic total mass is $\Theta(k)$ and whose
cross-layer lower bound is only $k/2$. The profile is not a host; it marks
the remaining gap in this route: control the long moderate-drop regime by
the actual overlap/reuse of witness matchings, not only their counts.

### Caro--Wei refinement of shell sampling

The latest shell bound (CW) in `magnitude_shell_profile.md` applies
Caro--Wei to the random union of within-shell color classes. For cross-shell
degrees $d_{ij}(x)$ and marginal probabilities $p_i\le1/c_i$, it gives
\[
 M(A)\ge\sum_i p_i\sum_{x\in A_i}
       \frac1{1+\sum_{j\ne i}p_jd_{ij}(x)}.
\]
Unlike (P), this reciprocal-degree bound does not charge every selected
edge as a separate deletion. Exact audits through $[1,12]$ verify it for
350,208 rational thinning vectors; at full palette sampling it improves
the all-shell endpoint-deletion bound on 3,330 tested multi-shell hosts.
The decisive next step is to combine this degree-profile estimate with
additive constraints on the *joint* matrices $d_{ij}(x)$ (or the associated
reflection matchings); optimizing it using only separate palette caps is
not yet shown to force $S=O(\log^2 k)$.

An edge-mass corollary is also available: for every shell subset $T$,
$k\ge S_T^2/(S_T+2W_T)$, hence
$W_T\ge(S_T^2/k-S_T)/2$. For $S_T>2k$ this strengthens the earlier
normalized Turan lower bound and forces a pair density at least
$1/k-1/S_T$. It remains inactive at the critical intermediate scale
$S_T\asymp\log^2 k$.

### Pairwise reflection-match rigidity

The new note [`cross_layer_matching_rigidity.md`](cross_layer_matching_rigidity.md)
now proves the stronger exact statement for an arbitrary graph of
complete one-center matchings: each component has a single template up to
sign, and a complementary-half selection yields an independent subset of
size $t\lfloor m/2\rfloor$. The non-bipartite case forces central symmetry;
the bipartite case does not need it. If there are $R$ other cross-layer
conflicts, the bound degrades only to $t\lfloor m/2\rfloor-R$. Its
new spanning-forest form needs only near-perfect one-center reflection
matchings along a forest: the loss is at most
$(m/2)\sum_i h_i+R$, where $h_i$ is the accumulated edge error on the root
path to layer $i$ and $R$ counts all other cross-conflict edges. If the
residual graph has only $q$ witness colors, the edge-count-sensitive
triangle-sampling lemma replaces the $R$ deletion loss by a bound of order
$uN\log(2+2uR/N)/(1+2uR/N)$, with $u\asymp\min(1,\sqrt{N/(1+q^3)})$.
If $M(A)=k$ and $N>k$, Turan also forces $q\ge N/k-1$, a quantitative
outgoing-palette budget for the next witness layer.
When $N\ge4k^2$, the one-block tagged-witness triangle theorem strengthens
this to $q\ge cN\log(2k)/k$. Consequently a palette at the minimum scale
$q\le C N\log(2k)/k$ gives $E_+(B)\ge N^3/(16Ck\log(2k))$ and a
polynomial-BSG structured source subset; more generally, a palette at most
$N k^{D-1}\log(2k)$ gives a subset of size $N/k^{O(D+1)}$. The old
$CN/k$ cutoff was weaker by a factor of $\log k$.
If those residual witnesses all lie in a sum-avoiding region of size $w$,
then necessarily $N\le k(w+1)$; in particular a top dyadic shell alone
cannot absorb a forest selection larger than $k(k+1)$.
There is also a palette dichotomy: with $E=e(G_A[B])$ and $q$ residual
colors, $E_+(B)\ge E^2/q\ge N^2(N-k)^2/(4k^2q)$. For $N\ge4k^2$,
the palette at the forced-minimum scale gives the strengthened energy
estimate above; larger $q$ means more witnesses must be charged in upper layers.
The BSG subset still has ambient conflicts, so it does not close the step.
The separate approximate complete-pair form starts from near-perfect one-center matchings,
constructs symmetric cores with compatibility error at most $1/12$, and
invokes the existing near-complete-palette theorem. This covers a further
structured regime, but the unrestricted obstruction remains that a
layer-pair's conflicts may be spread across many partial witness matchings;
the key unresolved extraction is now explicitly to find a forest of
near-perfect colors with accumulated error and residual edge count small
enough for (4').

### Segment-complete affine lattices and the grade-shadow reduction

[The affine-lattice fiber bound](affine_lattice_fiber_bound.md) proves
\(\log |A|\le C\log(2k)\log(2k+\eta)\) for a host with at most
\(\eta\) lattice holes on any segment between two of its points. This
removes central symmetry and fixed-radius hypotheses in a different
model. For arbitrary positive additive grades \(H\) with such fibers,
it instead gives \(\log|A|\le\log|H|+C\log(2k)\log(2k+\eta)\) with
\(M(H)\le M(A)\). Cross-grade conflicts do not have to vanish.
The proof caps the length of exact doubling chains by the valuation
budget, treats general affine mesh phases on actual witness lines,
then combines modulo-lattice packing with polynomial BSG and weak
Freiman–Ruzsa. The finite audit covers 151,515 line cases and 256
graded hosts.

This removes bounded-hole fibers as the source of a super-quasipolynomial
construction: any counterexample with polynomial hole budget already
projects to a counterexample on its grade set. It does not close the
unrestricted route. The same note shows that the forced dyadic center
chain in a carry-free Ruzsa host produces superpolynomially many
missing lattice points on one line in **every** relation-preserving
affine model. Thus global bounded-hole modeling cannot prove the
unrestricted result. The useful bridge to try next is to control gaps
locally on true doubled witness lines of a large structured core after
grading, without mistaking a small-doubling subset for a filled slice
of the host. The local version needs only the full intersection with
one affine flat holding at least a \(k^{-O(1)}\) fraction of the host,
and its actual doubled successors. The energy/BSG/weak-Freiman–Ruzsa
step already supplies a flat of that relative size and logarithmic
dimension; the missing input is the gap control in those intersections,
not another application of BSG.

### Ruzsa calibration barriers on relation-height, cone-shell, and separator routes

Two calibration obstruction theorems now eliminate four active structural upper-envelope approaches as routes to $|A|\le\exp(O((\log k)^2))$:

1. **Relation-height and cone-radial routes ruled out on Ruzsa:** [ruzsa_relation_quotient_calibration.md](ruzsa_relation_quotient_calibration.md) proves the 11-point / 8-relation parallelogram scaling lemma (`parallelogram_double_scaling`) and applies it within carry-free $\mathbb{Z}^d$ and $D_d$ Ruzsa ball towers (`ruzsa_center_scales_all`, `ruzsa_axis0_scales_all` in [RelationCalibrationStandalone.lean](../proofs/RelationCalibrationStandalone.lean)). Any relation-preserving basis of $V_A^*$ or spanning cone-ray family must contain at least $d$ functionals attaining a dyadic chain $2^0 a,\dots,2^{r-7} a$ ($a\ne 0$), forcing Freiman `core_depth` $\tau_m\ge r-7$ (`core_depth_barrier_of_dyadic_chain`) and radial-shell count $S_m\ge r-6$. Consequently, [freiman_relation_height_bound.md](freiman_relation_height_bound.md), [cone_adapted_relation_coordinates.md](cone_adapted_relation_coordinates.md), and [cone_radial_shell_bound.md](cone_radial_shell_bound.md) evaluate to $\exp(\Omega(\sqrt{k}\log k))$ on optimal Ruzsa hosts ($r\asymp\sqrt{k}$) and $\exp(\Omega(k^{2/3}\log k))$ on `ruzsaIntSet` ($r=4^d$).
2. **Relation-hypergraph separator trees ruled out on Ruzsa:** [ruzsa_separator_tree_calibration.md](ruzsa_separator_tree_calibration.md) proves the greedy palette lower bound $|S|\ge |P|\ge M(C)/k - 1$ (`separator_palette_greedy_bound` in [RelationCalibrationStandalone.lean](../proofs/RelationCalibrationStandalone.lean)), forcing root palette $q_{\text{root}}\ge\exp(\Omega((\log k)^2))$ for median-layer cuts on separated Ruzsa hosts, and proves via discretized parity-preserving segment routing ($5^d$ endpoint recovery) and layer-to-layer parity injection that **every** $2/3$-balanced vertex separator $S$ of $\mathcal{H}(A)$ satisfies $|S|\ge \exp(\Omega((\log k)^2))$. Thus the multiplicative criterion in [weighted_separator_tree_criterion.md](weighted_separator_tree_criterion.md) blows up to $\exp(\Omega((\log k)^2))$ at depth 1 and $\exp(\Omega((\log k)^4))$ across $\Omega(d^2)$ balanced levels.

Both Lean 4 proofs and exact finite checks on $\mathbb{Z}^d$ and $D_d$ Ruzsa hosts (`SepRuzsa(d=2,r=8)` Freiman/cone depths, layer-cut palettes, and $\mathbb{Z}^2$ segment routing) are verified by [verify_ruzsa_calibration.py](../code/verify_ruzsa_calibration.py).

**2026-12-05 — chart and witness-transport limits.** [Constant thinning](luna_thinning_sparse_chart_obstruction_2026-12-05.md) excludes large near-full proper GAPs in the fixed Ruzsa model; [dense-chart rigidity](luna_dense_chart_freiman_rigidity_2026-12-05.md) converts near-full Freiman charts, or two dense actual source/successor charts, into such GAPs above the stated volume cutoff. [Sparse-witness transport](luna_sparse_witness_transport_2026-12-05.md) forces a second-generation palette but no cross-shell independent set. The realized moderate-drop constraint in [luna_moderate_drop_realization_2026-12-05.md](luna_moderate_drop_realization_2026-12-05.md) yields polynomially structured successor pieces; its cross-shell translation estimate still needs independent-core mass exceeding $k$. It gives neither coherent reflection matchings nor a run-length bound. None handles arbitrary re-modelings or closes the unrestricted square-root-order goal.

**2026-12-05 — dependent palettes and graded-product pinning.** [Common-center two-generation extraction](luna_dependent_palette_extraction_2026-12-05.md) gives a large first star and an actual structured second palette; when \(m_i\ge16k^3\), its cross-center reindexing produces two reflection matchings on disjoint successor triples from a center set of size \(\gg m_i/k^6\), and forces at least \(m_i/(640k^7)\) residual second-successor witnesses when \(m_i\ge640k^7\). It still does not establish independent layers, because residual witnesses may carry the remaining conflicts. [Graded-template product pinning](luna_graded_template_products_2026-12-05.md) bounds an inherited full product box under exact doubling and bounded product-cover/residual hypotheses, but does not cover arbitrary witness sets or incompatible coordinate charts. These are local restrictions; neither controls arbitrary cross-center reuse or closes the unrestricted square-root-order goal.

**2026-12-05 — lattice mixtures and cross-copy reuse.** [Union-of-lattice successor transfer](luna_two_lattice_successor_2026-12-05.md) gives the square-root-order bound for an ungraded signed host covered by \(O(\log k)\) affine-lattice pieces with polynomially many holes per line. It also suffices to have this structure only on one large affine slice and its true doubled successors. [Cross-copy reuse obstruction](luna_multireflection_residual_2026-12-05.md) shows that disjoint reflected copies under moderate shell drops can have a single actual cross-copy witness; its example has source mass only \(\Theta(k)\), and leaves a high-mass charge open.

**2026-12-05 — exact tame-flat modeling is not universal.** [Rank locking](luna_rank_locked_tower_2026-12-05.md) forces every exact full-host model of an augmented Ruzsa-scale host onto one line; there a tame flat would imply polynomial size, a contradiction. The same note compresses arbitrary positive hosts to \(O(k^2)\)-bit integers and forces rank one by adding \(O(k^3)\) vertices without altering the original induced conflict graph. This preserves the unrestricted target up to constants, not a bound for the reduced class.

[The carry-enabled obstruction](luna_carry_rank_robustness_2026-12-05.md) strengthens this against removing any fixed power of \(k\) vertices: above its norm cutoff, every remaining vertex is still forced onto one line, and the remaining tail is smaller than \(n/k^C\) for every fixed \(C\). A polynomial-fraction flat would therefore inherit a superpolynomial locked line, in conflict with the joint line cap if it were tame. Neither construction disproves square-root order.

A possible replacement for exact modeling is controlled loss of conflicts. For an injection \(f:A\to B\), let \(D\) be the graph of original conflicts absent between the images in \(G_B\). An independent set of \(G_B[f(A)]\) pulls back to a set whose only original conflicts are in \(D\), so \(\alpha(G_B[f(A)])\le \chi(D) M(A)\). In particular, for a bijective model, polynomial \(\chi(D)\) would suffice if the resulting actual host satisfies the local union-of-lattices criterion with all parameters polynomial or logarithmic in \(k\) as required. Finding such a comparison for arbitrary hosts is open; bounding only the number of lost witness values is not necessary for this comparison.

The carry-enabled example has an explicit comparison of this kind: unwrap each \(2^i(G+\phi(u))\) into \((2^i,2^i u)\) and color by normalized coordinate parity and grade. Every conflict inside one color has its actual midpoint witness in both models (or in neither if that witness was deleted). Thus the lost-conflict graph uses at most \((R+1)2^d=k^{O(1)}\) colors, and the vector fibers are convex lattice sections with at most the number of deleted vertices as line holes. This only tests the comparison on that example, not arbitrary hosts.

**2026-12-05 — equivalent scalar midpoint chains; modular limit.** [Guarded midpoint comparison](luna_modular_midpoint_comparison_2026-12-05.md) reduces the full target to scalar fibers in a common interval: retain a largest dyadic bin and iterate its actual distinct-pair witnesses in the next bin. The initial size loses only a factor \(k^3\), and the guarded tower has total local independence at most \(k^4\). No cross-bin compatibility is required for this order reduction. The hulls nest strictly, but arbitrary interior holes remain. Common prime hashing can encode every bin injectively in \(O(\log n/\log k)\) residue coordinates of polynomial width; actual midpoints survive on each parity class, while the global parity cost is not controlled by the two classes on a single line. [The tiny-prime test and the modular-energy barrier](luna_modular_energy_line_barrier_2026-12-05.md) separately show a superpolynomial lost-conflict clique on actual lifted hosts and maximal modular energy with short lines but small ordinary energy in a finite-field relaxation. The next test is an actual midpoint transfer across many witness-generated slices with arbitrary holes, or a comparison that charges fewer than one independent parity choice per residue coordinate.

**2026-12-05 — actual long tapers and the limit of terminal-mesh pruning.** [The witness-generated ball taper](luna_realized_witness_chain_taper_2026-12-05.md) realizes \(\Theta(\log K\log\log K)\) consecutive factor-\([2,3]\) drops above \(K^2\) bulk mass with every successor generated, where \(K\) is the sum of the local independence numbers. The same order is an upper bound for full concentric balls, not for arbitrary holey chains. In particular an \(O(\log K)\) cap on all moderate runs is false. [The generated-chain mesh trace](luna_generated_chain_mesh_2026-12-05.md) filters all full-successor layers by one odd-modulus interval at a single factor-two independence cost, but one odd mesh jump can leave a superpolynomial initial branch outside the terminal coset. The remaining target is to control the cumulative size loss in genuine irregular chains, including branches that die before the terminal mesh; these results do not establish or disprove square-root order.

**2026-12-05 — full midpoint closure reaches the target scale.** [Full integer-midpoint iteration](luna_sparse_full_midpoint_depth_2026-12-05.md) has \(\log |A|=O(\log^2(2K))\) even for arbitrary sparse or nonconvex starting fibers in arbitrary dimension. Extracting five points in a deep common \(2\)-adic coset lets three overlapping arithmetic rows double in length; the resulting progression forces a long surviving tail. This proof uses the presence of every available integral midpoint, unlike the endpoint-equivalent arbitrary witness chain. Separately, [binary-search mesh traces](luna_chain_mesh_binary_search_2026-12-05.md) keep at least \(|S_0|/(2L)\) starting vertices and total budget \(\le 2LK\), where \(L\) is the initial number of grades, while aligning to the original terminal-or-later odd mesh. The filter pays for transient branch extinction but does not bound arbitrary interior holes or new gcd factors. A remaining approach is to make the progression amplification survive selectively missing midpoint labels.

**2026-12-06 — selective midpoint robustness and its obstruction.** [The absolute-omission extension](luna_sparse_full_midpoint_depth_2026-12-05.md#selective-midpoint-chains-with-quantified-omissions) proves \(\log|A|\ll\log(2K)\log(2K+E)\) with \(E\) the total number of omitted integral midpoint labels. [Bounded missing-pair degree](luna_midpoint_missing_degree_2026-12-06.md) instead uses a per-layer bound \(B\) on the missing integral pair degree (or orientable outdegree), giving \(\log|A|\ll\log(2K)\log(2K+B)\) even if \(E\) is superpolynomial. The proof couples BSG/sums of dilates for the seed tuples to dyadic strip counts for the progression tail. [The thinned-tower test](luna_midpoint_line_omissions_2026-12-06.md) shows that a polynomial linewise omission bound does not force a clean polynomial-length progression: some actual chains have only polylogarithmic clean APs, and large low-independence traces cannot have polynomial missing degeneracy in an exact guarded integer model. Do not assume either near-complete rows or bounded missing degree universally. The next proof gate is persistence or size control with substantial distributed omissions, possibly using a comparison that creates additional conflicts at controlled cost. The unrestricted target remains open.

**2026-12-06 — sparse scalar rigidity and one-step span transport.** [Sparse affine rigidity](luna_sparse_affine_rigidity_2026-12-06.md) shows that the retained initial fibre of an exponentially thinned scalar tower is forced affine in every injective model preserving its actual sum equations. The rigidity witnesses survive full-successor pruning. Even after such a re-modeling, no progression of length at least \(K^\varepsilon\) has a constant fraction of retained initial-fibre points. This does not exclude polynomial-density charts or refute square-root order. [The energy dichotomy](luna_sparse_progression_persistence_2026-12-06.md) gives a density reset at low energy and an actual small-doubling successor span when mass falls by more than half. Its one-step savings do not improve the total size bound. The next gate is an exact span transport or loss bound across many arbitrary-omission transitions, rather than extraction of a constant-density scalar progression.

**2026-12-06 — full completion versus coarse-block persistence.** [The completion-rank bound](luna_midpoint_completion_rank_barrier_2026-12-06.md) gives \(K_{\rm comp}\gg |F_0|^{1/r}\) in affine rank \(r\). Hence completing all integer midpoints in the sparse rank-one tower blows up its original budget even if a vanishing fraction of vertices are adversarially deleted before exact witness-preserving modeling. The same note gives a time-weighted absolute-omission bound; in rank one \(|F_0|\ll (K+E+2)^2(E+1)\). [Coarse-box transport](luna_joint_span_transport_2026-12-06.md) instead propagates a single inner box at constant volume loss through the exact chain when fixed coarse grid blocks inside each hull retain the required mass, allowing arbitrary holes within those blocks. With logarithmic rank and polynomial mesh/density/box parameters, this yields the target size bound under those hypotheses. Neither exact completion with near-all points nor a shortcut from initial average density controls unrestricted omissions. Next, test whether underfilled coarse blocks force a loss of geometric scale or a quantifiable independent-set budget, without assuming uniform occupancy.

**2026-12-06 — quantify coarse defects; a comparably budgeted quotient.** [Additive corner erosion](luna_coarse_defect_erosion_2026-12-06.md) bounds total loss of inner-box radius by \(16[bK+bK^{1-1/r}J^{1/r}+\delta^{-1/r}K]\), with fixed block side \(b\), occupancy threshold \(\delta\), and total underfilled cell count \(J\). This yields square-root order if \(J\le K^{O(r)}\) and the earlier rank/scale assumptions hold, but the actual reachable sparse scalar tower forces superpolynomial \(J\) on every polynomial fixed mesh, even with good initial density and doubling. [Block rounding](luna_block_rounding_transfer_2026-12-06.md) permits extra coarse conflicts and retains actual witnesses between distinct same-parity blocks; its guarded total budget is at most \(2^rK\), without a loss compounded across layers. The heavy-block comparison also controls budget when target thresholds fall sufficiently. A useful next gate is a changing or higher-rank chart that keeps the global witness-loss cost polynomial while reducing diameter/defects, rather than trying to prove the disproved fixed-mesh bound.

**2026-12-06 — adaptive charts: approximate transport and exact phase cost.** [Adaptive-grid erosion](luna_adaptive_grid_error_erosion_2026-12-06.md) lifts independent sets from a changing floor-grid *comparison graph* with budget at most \(K\), since every retained true witness misses its rounded midpoint by at most the larger adjacent cell width. The errors add to support erosion; arbitrary origins and polynomially varying widths still leave superpolynomial total defects in the reachable sparse scalar example. The same note proves approximate affine rigidity on that example: preserving the true equations within uniform error \(\varepsilon\) confines the full initial image to an \(O(\varepsilon)\)-tube about a line, forcing polynomial error for injective compression to polynomial diameter and logarithmic integer rank. [Exact phase concentration](luna_adaptive_grid_phase_barrier_2026-12-06.md) instead bounds the mass outside the \(s\) represented successor phases by \((s+1)\alpha\). A single-phase physical coarsening of nearly all fine anchors in that example cannot keep polynomial budget; no conclusion follows for all smaller subcharts. Common-mesh phase polytopes with few holes give additive mass transport, but that assumption is extra. A next gate is a comparison that selectively loses or alters witnesses while controlling independence on all large subsets, not an exact or subpolynomial-error full-population recoding.
