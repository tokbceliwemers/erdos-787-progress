# Magnitude-bin occupancy and a cellwise transfer

Let `A` be a finite set of positive integers and `k=M(A)`. Use absolute
dyadic bins `[2^j,2^{j+1})` for magnitudes and `[2^q,2^{q+1})` for odd
primitive parts. This note verifies a polynomial occupancy bound, then
combines it with the size-controlled midpoint transfer from
[luna_constant_local_contraction.md](luna_constant_local_contraction.md).
The combination applies to the full host, but its numerical bound is far
weaker than the workspace's existing unrestricted bounds.

## 1. At most `k^4` occupied (valuation, primitive-bin) cells

For each occupied magnitude bin `j`, define

    v_j = max{v_2(x): x in A intersect [2^j,2^{j+1})}.

Call `j` good when bin `j+1` is empty or `v_{j+1}<=v_j`.

First, the number `V` of distinct 2-adic valuations occupied by `A` is
at most `k`. For each occupied valuation `v`, choose the largest
`x_v in A` with `v_2(x_v)=v`. If `v<w`, then `x_v+x_w` has valuation
`v` and is larger than `x_v`, so it is not in `A`. Thus the `x_v` form
an independent set.

Fix a valuation value `v`. From every good bin `j` with `v_j=v`, choose
one point `x_j` of valuation `v`. If `j<=j'`, then `x_j+x_{j'}` has
valuation greater than `v`; its magnitude lies in bin `j'` or `j'+1`
(and in `j+1` when `j=j'`). Bin `j'` has maximum valuation `v`, and
goodness says bin `j'+1` is empty or has maximum valuation at most `v`.
Therefore the sum is not in `A`. These representatives are independent,
so at most `k` good bins have any particular value of `v_j`. There are at
most `V<=k` such values, hence at most `k^2` good bins.

Every bad occupied bin has an occupied successor with strictly larger
`v_j`. A consecutive run of `r` bad bins is followed by a good bin, and
the `r+1` consecutive `v_j` values through that good bin are strictly
increasing; hence `r+1<=V<=k`. Each bad run is therefore charged to its
following good bin with at most `k-1` bad bins. The number of occupied
magnitude bins is at most `k` times the number of good bins, hence at
most `k^3`.

If `x=2^i u` is in magnitude bin `j`, then `u` lies in primitive bin
`q=j-i`. For each magnitude bin there are at most `V<=k` possible
valuations, and each pair `(i,q)` determines the magnitude bin `j=i+q`.
Thus the number of occupied valuation/primitive-bin cells is at most
`k*k^3=k^4`.

## 2. Applying the midpoint transfer in every primitive bin

For each `q`, put

    A_{i,q} = {u odd in [2^q,2^{q+1}): 2^i u in A}.

At each occupied cell choose its larger mod-4 phase `C_{i,q}`; set
`s_{i,q}=|C_{i,q}|`, so `|A_{i,q}|<=2s_{i,q}`. Let `alpha_{i,q}` be
the independence number of the actual conflict graph on `2^i C_{i,q}`.
Individually `alpha_{i,q}<=k`; no summability across cells is assumed.

For a fixed cell, all pairwise midpoints from its chosen phase are odd
and remain in primitive bin `q`. Its exact midpoint target is

    T_{i,q} = 2^i A_{i+1,q},

since the corresponding actual sum is twice the midpoint. If a
non-degenerate `(k+1)`-configuration lay in
`(2^i C_{i,q})\T_{i,q}`, its generators would be independent in `A`.
Thus the cell satisfies the size-controlled transfer with local
independence at most `k`.

Let `s_{i+1,q}` be the larger mod-4 phase size in the next valuation
cell, or zero if that cell is empty. If `|T_{i,q}|>2s_{i,q}`, then
`s_{i+1,q}>=|T_{i,q}|/2>s_{i,q}`. Otherwise the transfer lemma applies
with target/source ratio `2`. For any `eta in (0,1/2)`, once
`s_{i,q}>=N(k,eta,2)`, all but fewer than `eta s_{i,q}` source points
belong to `T_{i,q}`, and so occur in the same phase at the next
valuation. Including small cells gives the recurrence

    s_{i,q} <= (1-eta)^(-1) s_{i+1,q} + N(k,eta,2).

At the terminal valuation of a consecutive occupied run for fixed `q`,
`A_{i+1,q}` is empty. The graph on its chosen phase has no edges, so its
size is at most `k`. The number of occupied valuations in any run is at
most `V<=k`. Iterating the recurrence bounds every `s_{i,q}` by

    (1-eta)^(-k) * (k + k N(k,eta,2)).

Summing over at most `k^4` cells and both phases gives

    |A| <= 2 k^5 (1-eta)^(-k) (1+N(k,eta,2)).

Use `eta=1/k` for `k>=3`. The polynomial-density odd-cyclic model and
Beker's configuration theorem give

    log N(k,1/k,2) <= C k^68 log(2+k)^16,

with an absolute constant `C`; see the quantitative threshold in the
linked transfer note and [Beker, Theorem 3.1 and Lemma 4.3](https://arxiv.org/html/2501.10203v2).
Since `(1-1/k)^(-k)=O(1)`, this yields the valid but weak full-host
bound

    log |A| <= C' k^68 log(2+k)^16,

or `k >= c (log |A|)^(1/68)/(loglog |A|)^(4/17)` for large `|A|`.
This does not improve even the standard logarithmic lower bound for
`M(A)`, much less the stronger unrestricted bounds already in the
workspace. It is a robust all-band application of the transfer, not a
new useful asymptotic estimate.

## 3. Why the top-band independence budget does not sum over bands

The local numbers `alpha_{i,q}` above cannot simply be summed over
primitive bins: a cross-valuation sum from one bin can be witnessed in
a higher primitive bin. For example, start with
`X={2^i:0<=i<r}` and include all distinct pair sums `x+y` in `A`,
choosing no other values. The `r` source vertices lie in the same odd
primitive bin (`u=1`) at distinct valuations, and every pair is an edge
witnessed by a sum whose odd primitive part is greater than `1`. Thus
these singleton source cells each have local independence `1`, but their
union has independence `1`, not `r`. This is exactly the upward-band
traffic excluded in the top primitive band, not a failure of the
cellwise transfer.

The cell count `k^4` controls how many separate transfers are needed,
but does not turn their local independence numbers into a shared budget.
A sharper all-band bound would need to charge this higher-band witness
traffic or recover a summability statement; neither follows from
occupancy alone.
