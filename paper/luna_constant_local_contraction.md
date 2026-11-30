# Local midpoint independence: edge-sum coloring and reflection rigidity

Let `S,T` be finite subsets of `R`, with `|S|=n`, and form the simple graph `G` on `S` by joining distinct `x,y` when `(x+y)/2` belongs to `T`. Suppose `alpha(G) <= 3`. Then

    liminf_{n -> infinity} |T|/n >= 2/3.

In particular, a midpoint palette occupying only about one third of the
vertices is impossible. This does not establish `|T| >= (1-o(1))n`, nor rule
out other constant-factor contractions.

## Short proof by edge-sum coloring

Discard inactive labels and let `T0` be the set of midpoints that label at
least one edge; write `m=|T0|`. Every edge sum is in the palette `2T0`, also
of size `m`. The edge-sum coloring lemma from
[`weighted_separator_tree_criterion.md`](weighted_separator_tree_criterion.md)
gives

    chi(G) <= max(1, floor((m+3)/2)).

Since `alpha(G)<=3`, the `chi(G)` color classes cover `S` and each has at
most three elements. Thus

    n <= 3 chi(G) <= 3 floor((m+3)/2),

so `m>=2 ceil(n/3)-3 >= 2n/3-3`. As `m<=|T|`, this proves the
stated asymptotic bound.

## Weaker reflection-based proof

The following independent argument gives only `47/138`; it is retained for
the approximate-reflection mechanism, which is relevant to the separator
analysis below. It is not needed for the `2/3` bound.

Discard inactive labels of `T`: let `T0` consist of the midpoints that label at least one edge, and write `m=|T0|`. Edges with a fixed midpoint `tau` form a matching, so their number `e_tau` is at most `n/2`, and `e(G)=sum_{tau in T0} e_tau`. Since `alpha(G)<=3`, the complement is `K4`-free. Turan's theorem gives

    e(G) >= binom(n,2) - n^2/3 = n^2/6 - n/2.

It follows from `e(G)<=mn/2` that `m>=n/3-1`.

Set `theta=1/48`. Call `tau in T0` good if `e_tau >= n/2-theta*n`. The total deficiency satisfies

    sum_{tau in T0}(n/2-e_tau) = mn/2-e(G) <= (m/2-n/6)n+n/2.

Every bad label contributes more than `theta*n`, hence the number of bad labels is at most `24m-8n+24`. Thus the good-label set `T'` has size `r` satisfying

    r >= 8n-23m-24.                                      (1)

For each good `tau`, let `rho_tau(x)=2*tau-x`. Every edge of midpoint `tau` is a two-cycle of this reflection on `S`, so

    |S symmetric-difference rho_tau(S)| <= 2(n-2e_tau) <= 4*theta*n.

For good `tau,sigma`, the composition `rho_sigma rho_tau` is translation by `2(sigma-tau)`. The symmetric-difference triangle inequality gives

    |S symmetric-difference (S+2(sigma-tau))| <= 8*theta*n.     (2)

Put `D=2(T'-T')`. Each `delta in 6D` is a sum of six shifts of the form in (2). Translation invariance and the triangle inequality imply

    |S symmetric-difference (S+delta)| <= 48*theta*n = n,

so `|S intersect (S+delta)| >= n/2`. For a finite real set `S`,

    sum_{delta != 0} |S intersect (S+delta)| = n(n-1),

because the summands count ordered pairs of distinct elements by their difference. Consequently at most `2(n-1)` nonzero `delta`'s can belong to `6D`.

In the ordered group `R`, `|X+Y|>=|X|+|Y|-1` for nonempty finite sets. Also `|T'-T'|>=2r-1`. Therefore

    |6D| >= 6|D|-5 >= 12r-11,

and its nonzero elements number at least `12r-12`. Comparing with the previous upper bound yields `r<=n/6+5/6`. Combining with (1),

    m >= (47/138)n - 149/138.

Since `m<=|T|`, this also proves a valid but weaker local bound.

The argument uses only the midpoint graph and the local hypothesis `alpha(G)<=3`; it makes no coverage-by-cliques assumption. Its limitation is quantitative: the approximate-reflection argument only controls a fixed six-fold difference sum, and the resulting bound remains a constant strictly below `1`.

## Size-controlled targets: a configuration transfer

Here is a useful strengthening when the target set is not much larger than
its source. Let `S,T` be finite subsets of `R`, let `G` join distinct
`x,y in S` when `(x+y)/2 in T`, and suppose `alpha(G)<=a`, with integer
`a>=1`. Put `B=S\T`, `n=|S|`, and `b=|B|`. If `|T|<=C n` for a fixed
constant `C>=1` (replace any smaller `C` by 1), then for every fixed
`eta in (0,1/2)` there is a finite threshold
`N=N(a,eta,C)` such that

    n >= N  ==>  |B| < eta n.

Thus `|S\T|=o(|S|)` along any sequence with fixed `a,C`. In particular,
this applies when `T` is a subset of `S`. The target-size assumption is
essential; the powers-of-two example below shows that the assertion is
false with unrestricted `T`.

### Proof and quantitative dependencies

Assume `b>=eta n` and `b>=2a`. Turan in the graph induced on `B`
gives at least `b^2/(4a)` edges. Each such edge has a midpoint in `T`,
and a fixed midpoint labels a matching. If `r_w` is the number of
ordered representations `x+y=w` with `x,y in B`, Cauchy over active
target sums gives

    E_+(B) = sum_w r_w^2 >= b^4/(4 a^2 |T|)
                            >= b^3 * eta/(4 a^2 C).

Set `K=max(1,4a^2 C/eta)`. Polynomial Balog--Szemeredi--Gowers gives a
subset `U subset B` with `|U|>=b/K^{O(1)}` and
`|U+U|<=K^{O(1)}|U|`. Plünnecke--Ruzsa then gives
`|2U-2U|<=K^{O(1)}|U|`. After embedding the finite real set into the
integers while preserving its 2-sum relations, [Ruzsa's embedding lemma (Beker, Lemma 4.3)](https://arxiv.org/html/2501.10203v2) gives a subset `U' subset U` of size at least `|U|/2`
that is Freiman-2-isomorphic to a subset of an odd cyclic group
`Z/qZ`, with `q<=K^{O(1)}|U|` and hence density at least `K^{-O(1)}`.
The model preserves every relation `x+y=2z` among its points in both
directions. This is a polynomial-density model; no Freiman theorem
container of density `exp(-K^{O(1)})` is needed.

The set `B` has no non-degenerate `(a+1)`-configuration: if its
generators and all pairwise midpoints belonged to `B`, those generators
would be an independent `(a+1)`-set in `G`, since `B` is disjoint from
`T`. The same holds for `U'`. [Beker's Theorem 3.1](https://arxiv.org/html/2501.10203v2)
therefore gives

    q <= exp(C_2 (a+1)^68 log(2/beta)^16),

for `beta=|U'|/q`. Since `beta>=K^{-O(1)}` and `q>=|U'|>=b/K^{O(1)}`,
we obtain

    b <= K^{O(1)} * exp(C_3 (a+1)^68 log(2K)^16).

Thus if `b>=eta n`, necessarily

    log n <= C_4 (a+1)^68 log(2+Ca/eta)^16,

with absolute constants (absorbing `log(K/eta)` into the displayed
term). For each fixed `a,eta,C`, this is a finite threshold, so
`|S\T|=o(|S|)` when `|T|<=C|S|`. The input from Beker is polynomial in
`log(2/beta)` (power 16); the polynomial-density Ruzsa model is what
keeps the resulting threshold at `log n=O((a+1)^68 log^{16}(2+Ca/eta))`.


### Why unrestricted target cardinality fails

Take `S={2^j:1<=j<=n}` and let `T` consist of all pairwise averages
`(x+y)/2` with distinct `x,y in S`. No such average is a power of two,
so `S\T=S`; every pair in `S` is an edge, and `alpha(G)=1`. But `|T|`
can be quadratic in `n`. Thus a bounded target/source ratio is necessary
for the BSG--Ruzsa-model--Beker transfer; local independence alone does not
force `|S\T|=o(|S|)` for arbitrary `T`.

## Application to the top primitive band only

Let `A` be a finite positive-integer host, `k=M(A)`, and let `U` be its
largest odd primitive part. In the top band
`P_0=(U/2,U] intersect (2Z+1)`, write `A_i` for the odd parts `u` such
that `2^i u in A`, and `n_i=|A_i|`. In each occupied valuation choose a
larger mod-4 phase `C_i subset A_i`, write `s_i=|C_i|>=n_i/2`, and let
`a_i` be the independence number of the actual conflict graph on
`2^i C_i`. Different top-band valuations have no cross-conflicts, so

    sum_i a_i <= k,       number of occupied i <= k.

The midpoint target for this phase is `T_i=2^i A_{i+1}` (equivalently,
the actual sum witnesses are `2^{i+1}A_{i+1}`). Since the phase is fixed
modulo 4, every same-phase sum has valuation exactly `i+1` and odd
primitive part still in `P_0`; thus the graph on `2^i C_i` is exactly the
midpoint graph with target `T_i`. Write `t_i=|T_i|=n_{i+1}`. A
configuration in `(2^i C_i)\T_i` would be an independent set in `A`,
so the size-controlled-target lemma applies to
`S_i=2^i C_i`, `T_i`, whenever `t_i<=C s_i`.

Fix an integer cutoff `h>=1` and `eta in (0,1/2)`. The transfer lemma
provides a finite `N=N(h,eta,2)`. If `a_i<=h`, then for every occupied
level

    s_i <= (1-eta)^(-1) s_{i+1} + N,

where `s_{i+1}` is the larger phase size in the next valuation (zero if
that level is empty). Indeed, if `t_i>2s_i`, then `s_{i+1}>=t_i/2>s_i`;
otherwise `|T_i|<=2s_i`, and for `s_i>=N` all but fewer than `eta s_i`
source points belong to `T_i`, hence occur in the next layer's same
primitive-part phase. For `s_i<N` the displayed inequality is automatic.
This is a near-noncontraction statement for low-independence phases; it
is qualitative in `eta`, with `N` depending on `h,eta`.

For a high level `a_i>h`, each target midpoint gives at most one neighbor,
so greedy independence gives `s_i<=a_i(t_i+1)<=a_i(2s_{i+1}+1)`. If
`r` is the number of high levels, then `r<=k/(h+1)`. Iterating these
recurrences over each consecutive occupied run (there are at most `k`
such levels total), and putting `C_* = max(1,N(1-eta)/eta)`, yields

    sum_i n_i <= 2 k^2 C_* (1-eta)^(-k) [3(h+1)]^(k/(h+1)).

For the high-level product, we used `prod_{a_i>h}(2a_i+1) <=
[3(h+1)]^(k/(h+1))`, from `sum_i a_i<=k`; the low-level additive term
is absorbed by the shift `C_*` in the recurrence. Hence for every fixed
`h,eta`, the exponential rate is at most

    -log(1-eta) + log(3(h+1))/(h+1).

Letting first `eta` be arbitrarily small and then `h` arbitrarily large
proves the top-band-only conclusion

    log( sum_i n_i ) = o(k)   as k -> infinity.

This does not bound elements in lower primitive bands and is not an
unrestricted bound on `|A|`. Its inputs are precisely the actual
same-phase witness target at the next valuation, the top-band
cross-valuation exclusion, and the local independence budget; it makes
no claim about cross-phase independence within a valuation.



### Quantitative top-band tradeoff from the polynomial-density model

The transfer threshold above can be made explicit enough to optimize the
cutoff. If the local independence is at most `h`, the target/source ratio
at most `C`, and the removed fraction is `eta`, then

    log N(h,eta,C) <= C_5 (h+1)^68 log(2+C h^2/eta)^16

for an absolute `C_5` (enlarge it to absorb `log(1/eta)` and the
polynomial BSG/model losses). This is the point where Beker's polynomial
log-density dependence and the `K^{-O(1)}` odd-cyclic model matter.
Using only a general Freiman-container estimate of density `exp(-K^{O(1)})`,
this threshold would instead have a power of `K` inside the logarithmic
exponent.

For the top band take `eta=1/k`, a cutoff `h` with `1<=h<k`, and
`C=2`. The low-level factor is `(1-1/k)^(-k)=O(1)`, while the high-level
product costs at most `[3(h+1)]^(k/(h+1))`. Hence, with
`L=log(2+N_top)`,

    L <= C_6 (h+1)^68 log(2+kh)^16
         + (k/(h+1)) log(3(h+1)) + O(log k).

Choose `h` of order `k^(1/69) (log(2k))^(-15/69)`. Then

    log(2+N_top) <= C_7 k^(68/69) (log(2k))^(28/23),

and inversion gives the top-band-only consequence

    k >= c (log N_top)^(69/68) / (log log N_top)^(21/17)

for sufficiently large `N_top`, with absolute `c>0`.

This exponent `1+1/68` is weaker than the strongest whole-host bound
recorded in the workspace (the [conditioned-moment iteration](conditioned_moment_configuration_bound.md) claims
`g(n) >> (log n)^(1+1/13)/(loglog n)^(22/13)`; even the prior orbit
iteration records `1+1/29`). Since `N_top<=|A|`, those unrestricted bounds
already imply a stronger estimate for `N_top`. The new content here is
the top-band-specific near-noncontraction/rare-high-level recurrence
and its explicit route from the polynomial-density model; it does not
improve the unrestricted asymptotic lower bound.








