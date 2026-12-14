# Conditioned graph-pair mixed moment and finite Hölder

**Status:** targeted `lake env lean Erdos787Analytic/ConditionedGraphPair.lean`
passes in the pinned Lean 4.36 environment. The module checks (i) the exact
mixed-moment source/sink resampling identity, (ii) generalized finite
multi-factor Hölder for any finite index type, including zero-moment and
signed factors, and (iii) the two-centered/shared-factor profile and moment-cap
aggregation. It also checks factorization and root-cap transfer for actual
heterogeneous shared-source kernels and derives those caps from the stated
U2/G test bounds. It remains a conditional analytic interface: it does not
prove the graph-theoretic test dichotomy, split-count argument, or global
1/13 theorem.

## Checked resampling identity

For finite source types `X`, `X'`, sink type `Y`, and shared environment `Z`,
let
\[
 T(x,x',z)=\mathbb E_{y\in Y}J(x,y)K(x',y)U(z,y).
\]
`conditionedPair_mixed_moment_identity` proves
\[
 \mathbb E_z[(\mathbb E_{x,x'}T(x,x',z)^P)^k]
 =\mathbb E_{z,\,x_1,x'_1,\ldots,x_k,x'_k,\,y_{b,a}}
   \prod_{b=1}^k\prod_{a=1}^P
    J(x_b,y_{b,a})K(x'_b,y_{b,a})U(z,y_{b,a}).
\]
All source pairs and sink slots are resampled independently; the same `z` is
shared across every block. The two centered sources may have distinct domains.
This matches a summand of (3), with `U` the product of all old uncentred
`D_h`/`F_h` factors. Each old variable in `Z` is integrated once against its
product across all `kP` sink slots, not resampled per block.

## Checked finite multi-factor Hölder

`finite_probability_holder_many` proves for a finite probability mass `μ`, a
finite index type `ι`, nonnegative factors `f_i`, positive exponents `p_i`,
and \(\sum_i1/p_i\le1\),
\[
 \mathbb E_\mu\prod_i f_i\le
 \prod_i(\mathbb E_\mu f_i^{p_i})^{1/p_i}.
\]
The proof normalizes every positive moment to one and applies Mathlib's
weighted AM–GM pointwise after adding a dummy unit factor with the leftover
weight. If any moment is zero, the corresponding factor vanishes on every
positive-mass point, so both sides are exactly zero. The signed theorem
`finite_probability_holder_many_signed` follows by absolute values and the
finite triangle inequality.

`conditionedPair_two_centered_shared_holder` instantiates the exponents on
`Fin 2 ⊕ Fin m`: two factors use exponent `s`, and the `m` shared-source
factors use `R`; `2/s + m/R ≤ 1` suffices. Its RHS explicitly displays the
two centered moment norms and every shared-factor moment norm. The companion
`conditionedPair_two_centered_shared_holder_of_caps` takes individual caps
`C` and `G` for those norms and returns the product bound `C^2 G^m`.
For §1.3, taking `m=ell−2`, `s=2+1/log(2k)`, and
`R=2⌈5k log(2k)⌉` meets the reciprocal-exponent budget.

## Actual factorization and checked root transfer

On the full $kP$-sink array $\mathbf y=(y_{b,a})$, define
\[
 u_h(y_1,\ldots,y_P)=\mathbb E_{x_h}\prod_{a=1}^P J_h(x_h,y_a),\qquad
 V_h(\mathbf y)=\begin{cases}
 \prod_b u_h(y_{b,1},\ldots,y_{b,P}),&h=i,j',\
 \mathbb E_{x_h}\prod_{b,a}K_h(x_h,y_{b,a}),&h\ne i,j',
 \end{cases}
\]
where $K_h$ is an uncentred factor such as $D_h$ or $F_h$. In Lean, the
heterogeneous shared domains are encoded by `Z : Fin m → Type*`, with each
`K i : Z i → Y → ℝ`. The actual factors are `conditionedPairActualV`;
`conditionedPairActualV_prod` proves their product is the two centered array
factors times the product of all shared array factors.

`conditionedPair_mixed_moment_factorized` proves that the resampled mixed
moment equals the expectation of this factor product. Its proof swaps the
finite source/sink sums, factors the independent left/right source arrays, and
factors the shared heterogeneous sources using `conditionedSharedSources_factor`.
The sink word is flattened by `conditionedSinkFlattenEquiv`, which gives the
actual $kP$-slot grid and preserves uniform measure. Source domains need not
agree with each other or with any shared-source domain.

The centered array moment identity is `conditionedCenteredArrayFactor_moment_power`;
its root form is `conditionedCenteredArrayFactor_root_identity`:
\[
 (\mathbb E_{\mathbf y}|V_h|^s)^{1/(s kP)}
   = (\mathbb E_{y_1,\ldots,y_P}|u_h|^s)^{1/(sP)}
 \quad(h=i,j').
\]
This follows from independence of the $k$ sink blocks. For a nonnegative
shared kernel, `conditionedSharedArrayFactor_moment_eq_grid` identifies its
natural moment with `uniformGridRawMoment`; `conditionedSharedArrayFactor_root_identity`
identifies the root with `uniformGridRawNormReal`:
\[
 (\mathbb E_{\mathbf y}|V_h|^R)^{1/(R kP)}
   =\|K_h\|_{U(R,kP)}.
\]
Here the same source $z_i$ is used across every sink slot, rather than
independently resampled sources. Nonnegativity of each `K i` is used in the
absolute-moment/root identification.

`conditionedPair_actual_mixed_root_bound_of_grid_caps` instantiates the
checked multi-factor Hölder on these actual factors and proves
\[
 \left|\mathbb E_z
   \left(\mathbb E_{x,x'}T(x,x',z)^P\right)^k\right|^{1/(kP)}
   \le C^2G^m.
\]
The explicit assumptions are: (a) the two one-block centered moment roots
$(\mathbb E_{\mathbf y_P}|u_h|^s)^{1/(sP)}\le C$, (b) for every shared
kernel, `uniformGridRawNormReal (Nat.ceil R) (k*P) (K i) ≤ G`, (c) nonnegative
shared kernels, and (d) the exact exponent equality
`(Nat.ceil R : ℝ) = R`. Together with $2/s+m/R\le1$, these imply the stated
root bound. The array conversion raises the caps to $C^{kP}$ and $G^{kP}$
before Hölder; the final $1/(kP)$ root restores $C^2G^m$.

## Checked cap composition from the actual U2/G tests

`conditionedPair_actual_mixed_root_bound_from_tests` discharges the supplied
caps in the preceding mixed-root theorem. Its finite source types are
heterogeneous. For each shared source `i`, a boolean selects either the
nonnegative kernel `F i` or its degree function, represented as the kernel
constant in the sink variable `uniformRowMean (F i)`. The left and right
centered kernels are exactly `FLeft - rowMean FLeft` and
`FRight - rowMean FRight`.

The theorem assumes abstract admissible parameters `k,P,r,s` with `k,P>0`,
`Even P`, `4≤r`, `Even r`, `2<s<4`, and `2/s+m/r≤1`. It takes the actual
C-failure inputs
\[
 \|F_{L}-D_L\|_{U(2,P)}^2\le\delta,
 \qquad \|F_{R}-D_R\|_{U(2,P)}^2\le\delta,
\]
and the G-failure inputs `uniformGridRawNormReal r (k*P) F ≤ G` for the two
centered-edge source kernels and for every shared kernel. Kernels are
nonnegative; the finite source spaces are nonempty. The conclusion is the
actual mixed summand bound
\[
 \left|\mathbb E_z
   \left(\mathbb E_{x,x'}T(x,x',z)^P\right)^k\right|^{1/(kP)}
 \le G^m(2G)^{2(1-w)}\delta^w,
 \qquad w=4/s-1.
\]
Thus no centered-moment cap or shared degree cap is assumed by this composed
theorem.

For centered factors, `uniform_centered_kernel_u4_le_twice_grid` first gives
`U4Norm (F-rowMean F) ≤ 2G`; then
`uniform_centered_block_lq_root_le_of_u2_u4_weight` interpolates this with the
U2-square threshold to give the one-block cap
\[
 \delta^{w/2}(2G)^{1-w}.
\]
For degree factors, the new identity
`uniformGridRawNormReal_const_sink_eq_lq` evaluates the grid norm of a
sink-constant kernel as the source `L^(kP)` norm of its value. Applying
`uniformRowMean_lq_norm_le_larger_grid` with `p=P=kP` bounds this by the
original `F` grid norm. Ordinary uncentred `F` factors use their G cap
directly. The resulting centered cap is squared by the mixed-root theorem,
producing the displayed `G^m(2G)^{2(1-w)}δ^w`.

The theorem abstracts the finite parameter constraints instead of deriving
the paper's logarithmic choices and integer parity/ceiling setup. It proves
the cap transfer for every term with the stated C/G tests, but does not prove
the tests themselves, the split-count and C/G dichotomy, or the integration of
these estimates into the global 1/13 conclusion.

## Actual weighted signed summand (checked Lean composition)

`conditionedPair_actual_weighted_signed_term_bound_from_tests` now composes
the tested mixed-root bound with
`finite_conditioned_signed_pair_term_bound_p0`. For even `P`, it first
identifies the NNReal absolute moment with the real `P`-moment, using
`|T|^P=T^P`, and sets `P₀=kP`; the outer exponent `P₀/P` is exactly the
natural power `k`. The conversion handles a nonempty uniform product source
space and heterogeneous finite shared-source types.

For `T` equal to the actual two-centered conditioned pair summand, the proved
bound is
\[
\left|\sum_z \nu(z)q_0(z)\sum_x\mu(x)q_1(x,z)T(x,z)\right|
\le
\underbrace{B^{1/P}
  (A_0B^{1-1/P})^{1/P_0}
  (C^{1/P}Q)^{1-1/P_0}}_{\text{finite tilt prefactor}}
\;G^m(2G)^{2(1-w)}\delta^w,
\qquad P_0=kP,\quad w=4/s-1.
\]
The Lean theorem states this with the uniform NNReal weights coerced to `\mathbb R`.
Its explicit hypotheses include `q₁ xx z ≤ B`, `q₀ z ≤ A₀`, the deleted-mass
bound `∑z ν(z)q₀(z) ≤ C Q`, and the exact count normalization
`∑z ν(z)q₀(z) (∑x μ(x)q₁(x,z)) = Q`. It also retains the prior actual
U2-square failures, G-grid tests, nonnegativity, finite nonempty spaces, and
the admissible moment/rank budget. Thus neither the mixed moment nor the
finite tilt estimate is assumed in this weighted-summand conclusion.

### Remaining graph-count gate

This closes the weighted summand inequality, not the graph-count induction.
To invoke `finite_kernel_sink_count_step_of_pair_terms`, the graph argument
still has to establish the row-split hypotheses (bad-row mass and `k·δ≤1/4`)
and the uniform numerical budget `k² ε≤1/4`. It must prove, from the actual
parameter choices and graph-side bounds on `B,A₀,C,Q`, that the displayed tilt
prefactor times `G^m(2G)^{2(1-w)}δ^w` is at most `ε`. The later applied
source-term bridge proves the factorization and exact Q count normalization;
the actual deleted-count ratio `hdeleted` and failed-C/failed-G dichotomy
remain separate obligations. No full 1/13 graph induction or theorem is
claimed here.
## Sink-error bridge audit (verified partial)

The tracked `GraphCount.lean` now has `sourceDeltaAt` and `sourcePairAt`, indexed
versions of the existing recursive `sourceDeltaTerms` and `sourcePairTerms`.
The checked lemma `sourcePairAt_mem` proves that every listed source-pair term
is represented by some indices `i<j`. The recursive definition records the
requested pattern: before `j`, factors are row means except for the first
centered position `i`; position `j` is the second centered factor; factors
after `j` remain raw. Equal functions in the list can have more than one such
index pair, so the lemma asserts existence for each membership, not uniqueness
of the function's indices.

The checked lemma
`weightedSourcePairTerm_eq_uniform_Q0_Q1_summand` proves the exact sum
rearrangement for a kernel already factored as
`J x y * K x' y * U z y` on `((X × X') × Z)`, when the old-vertex weight
factors as `q₀ z * q₁ (x,x') z`. It yields precisely the Q0/Q1-weighted
conditioned summand used by
`conditionedPair_actual_weighted_signed_term_bound_from_tests`. Targeted
`lake env lean` checks passed for both `GraphCount.lean` and
`ConditionedGraphPair.lean`.

### Earlier partial status (superseded below)

At this checkpoint only the generic weighted rearrangement and tuple
reindexing had been verified. The actual source-coordinate and old-edge
factorizations described below have since been added and checked. The graph
induction budgets remain open.

## Tuple split for the actual source coordinates (verified component)

Added `sourceTuplePairSplit`, `sourceTuplePairJoin`, and the equivalence
`sourceTuplePairEquiv` for a homogeneous old vertex tuple `Fin n → X`. For
any distinct `i,j`, it reindexes the tuple as
`(X × X) × ({a : Fin n // a ≠ i ∧ a ≠ j} → X)`, exactly separating the two
selected source coordinates from the rest. The equivalence and the prior
`sourcePairAt_mem` index lemma both pass the targeted Lean check.

This establishes the tuple-reindexing component; the subsequent section
records the now-verified source and old-edge pointwise factorizations.

## Indexed actual factorization and old-edge Q0/Q1 split (verified)

The previously listed pointwise-factorization gap is now closed at the finite
kernel level. In `GraphCount.lean`, `sourcePairAt_mem` gives indices `i<j`
for each actual recursive list term. In `ConditionedGraphPair.lean`, the
checked `sourcePairAt_split_factorization` identifies the term after
`sourceTuplePairJoin` with

`J_i(x_i,y) * J_j(x_j,y) * ∏_{a≠i,j} K_a(z_a,y)`,

where both selected factors are centered by their row means, each remaining
coordinate `a<j` contributes its row mean, and each `a>j` contributes its
original kernel. `sourcePairTerms_local_split_factorization` packages this for
any membership in the actual `sourcePairTerms` list; it asserts existence of
an index pair, not uniqueness when duplicate functions occur.

The old-edge part is also now an exact pointwise identity for an arbitrary
finite directed endpoint set `E` and arbitrary `NNReal` edge kernels `K`.
`sourcePairEdgeAvoids` partitions edges according to whether both endpoints
avoid `i,j`; `sourcePairQ0` is the product over avoiding edges on the shared
coordinates, while `sourcePairQ1` is the product over the complementary,
incident-edge set. The checked theorem
`sourceTupleOldEdgeProduct_eq_sourcePairQ0_mul_Q1` proves that evaluating the
full old-edge product on the joined tuple equals `Q0(z) * Q1((x_i,x_j),z)`.
It uses the actual endpoint filters and does not assume a prior pointwise
factorization. The theorem is valid without a graph-specific restriction on
`E` or the edge kernels (and hence applies to zero-one edge kernels too).

Targeted checks succeeded with pinned Lean:
`lake build Erdos787Analytic.GraphCount` and
`lake env lean Erdos787Analytic/ConditionedGraphPair.lean` (the latter reports
only existing/nonfatal unused-simp-argument lints). These results supply the
actual kernel and old-weight factorizations needed by the generic checked
`weightedSourcePairTerm_eq_uniform_Q0_Q1_summand` interface.

### Earlier exact remaining gate (superseded below)

At this checkpoint the final weighted source-sum transport and exact old-count
normalization had not yet been packaged. They are proved in the next section.
The graph induction bounds and row budget remain open.

## Applied weighted source term and exact old-count Q

`weightedSourcePairTerm_actual_Q0_Q1` now applies the generic checked
`weightedSourcePairTerm_eq_uniform_Q0_Q1_summand` to an actual member of the
recursive `sourcePairAt` list with the old-source weight given by a product of
old-edge kernels. It uses `sourceTuplePairEquiv` to reindex the uniform
`Fin n → X` tuple, substitutes `sourcePairAt_split_factorization` for the
actual pair kernel and `sourceTupleOldEdgeProduct_eq_sourcePairQ0_mul_Q1` for
the old-edge weight, and returns the precise nested conditioned sum with
`q0=sourcePairQ0` and `q1=sourcePairQ1`.

The exact count normalization is no longer an independent hypothesis for this
model. `sourceTupleOldEdgeCount` is the actual old-graph count under a uniform
old tuple, and `sourceTupleOldEdgeCount_eq_Q0_Q1` proves
\[
  Q=\sum_{\omega:\mathrm{Fin}(n)\to X}u(\omega)W(\omega)
   =\sum_z u(z)q_0(z)\sum_{xx:X\times X}u(xx)q_1(xx,z),
\]
where `u` denotes the corresponding uniform NNReal weight, `W` is the full
old-edge product, and `q0,q1` are its avoiding/incident edge factors. Thus
taking `Q := sourceTupleOldEdgeCount E oldK` gives exactly the `hcount`
normalization required by the finite tilt theorem.

Two checked edgewise cap lemmas give genuine graph-side upper bounds without
pretending the factors are constant: `sourcePairQ0_le_edge_caps` and
`sourcePairQ1_le_edge_caps` bound the products by respectively
\[
 \prod_{e\in E:\,e\text{ avoids }i,j} c_e,
 \qquad
 \prod_{e\in E:\,e\text{ is incident to }i\text{ or }j} c_e,
\]
provided each old-edge kernel is pointwise at most its cap `c_e`. For
zero-one adjacency kernels one can set every `c_e=1`, yielding the usual
`q0,q1≤1` bounds; the more general product formulas retain the actual edge
caps and counts.

Targeted pinned-Lean checking of `ConditionedGraphPair.lean` passes with only
nonfatal simp-argument warnings. The actual *deleted-count ratio* needed for
`hdeleted`, the row bad-mass bound, the numerical `k² ε≤1/4` budget, and the
failed-C/failed-G parameter integration remain open. No full graph-count
induction or 1/13 theorem is claimed.

## Bound for every actual `sourcePairTerms` member (checked)

The applied bridge is now composed all the way to
`conditionedPair_actual_weighted_signed_term_bound_from_tests`.
`weightedSourcePairTerm_actual_bound_of_tests` gives the explicit tilt bound
for a fixed indexed pair `i<j`; `sourcePairTerms_actual_bound_of_tests` then
uses membership in the actual recursive list to select the pair and gives the
same bound for every member. The shared coordinates are reindexed from the
complementary subtype to `Fin (card rest)`, with each component having the
same finite source type `X`. The shared kernel at a component is the original
`F_a`; it is a degree factor exactly when `a<j` and otherwise a raw factor.
This verifies the actual pointwise factors against the exact assumptions of
the checked mixed-root/weighted-signed theorem, rather than assuming a
factorization of the source term.

The theorem's explicit inputs are: uniform sink measure
`μ = uniformWeight`; the pairwise budget
`2/s + card(rest)/r ≤ 1`; nonnegative `F_a`; the two selected U2-square
failures; the G-grid bound for each original `F_a`; pointwise Q0/Q1 caps; and
the deleted-count estimate
`∑z uniformNNWeight(z)·Q0(z) ≤ C·sourceTupleOldEdgeCount(E,oldK)`.
The required `hcount` is derived internally from
`sourceTupleOldEdgeCount_eq_Q0_Q1`; it is not an extra assumption. The
per-edge cap lemmas above supply Q0/Q1 caps whenever each old-edge kernel has
a pointwise cap, in particular the unit caps for zero-one graph kernels.

Thus the formal remaining graph-side inputs are sharply isolated: establish
the deleted-count ratio `hdeleted` for the chosen old graph, the graph-side
row bad-mass estimate, and the numerical `k² ε≤1/4` budget; then verify the
paper's chosen C/G dichotomy and logarithmic parameter choices. The direct
weighted-source application itself now passes the targeted Lean check. This
still does not prove the global 1/13 induction or theorem.


