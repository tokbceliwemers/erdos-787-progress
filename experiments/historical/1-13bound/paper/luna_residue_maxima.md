# Residue maxima, interval budgets, and the multiplicity gate

Let `A` be a finite positive-integer host and `k=M(A)`. For each
valuation `i` and modulus exponent `b>=2`, let `R_i(b)` be the number of
odd primitive residues modulo `2^b` occupied by elements of `A` with
2-adic valuation `i`.

## 1. The residue-maxima lemma

For every occupied residue `r mod 2^b` at valuation `i`, choose the
largest actual element `x=2^i u` in that residue. Split these maxima
by their odd residue modulo `4` and keep the larger phase; it contains
at least `R_i(b)/2` vertices. A fixed midpoint witness at valuation
`i+1`, with odd primitive part `w`, determines the partner residue
uniquely:

    u+v = 2w,       v = 2w-u (mod 2^b).

The residue of `w mod 2^(b-1)` determines `v mod 2^b`. As there is at
most one chosen maximum in each partner residue, the graph on the
chosen phase has maximum degree at most `R_{i+1}(b-1)`. Thus its
independence number `alpha_i(b)` satisfies

    alpha_i(b) >= R_i(b) / (2(R_{i+1}(b-1)+1)),
    R_i(b) <= 2 alpha_i(b)(R_{i+1}(b-1)+1).

For `i<i'` with `i'-i>=b`, a chosen maximum `x=2^i u` and any chosen
maximum `y=2^{i'}v` have sum of valuation `i`, primitive part
`u+2^(i'-i)v`, and this part is congruent to `u mod 2^b` and larger
than `u`. It cannot be in `A`, by maximality of `x` in that residue.
Therefore independent sets from valuation indices whose half-open
intervals `[i,i+b)` are pairwise disjoint combine into an independent
set in `A`. For variable exponents `b_i`, the same statement holds
whenever `[i,i+b_i)` are disjoint, equivalently when sorted indices
satisfy `i_{r+1}>=i_r+b_{i_r}`.

Coloring the interval-overlap graph gives the flexible budget

    sum_i alpha_i(b_i) <= k Delta,
    Delta = max_t #{i : t in [i,i+b_i)} <= min(k, max_i b_i),

where the final `k` uses the fact that there are at most `k` occupied
2-adic valuations. In particular, constant `b` gives
`sum_i alpha_i(b)<=bk`; for arbitrary exponents the always-valid bound
is `k^2`.

## 2. One rigorous all-host combination, and its size

The bound `k^2` on the total local independence budget is enough to
control the number of residue classes at any fixed precision. Since
`R_{i+1}(b-1)<=R_{i+1}(b)`, the recurrence implies

    R_i(b)+1 <= (2 alpha_i(b)+1)(R_{i+1}(b)+1).

Along a consecutive run of occupied valuations (length `r<=k`),
`sum alpha_i(b)<=k^2`. If `r>0`, then

    product_i (2 alpha_i(b)+1)
      <= 3^r (k^2/r)^r
      <= (3k)^k,

because `r log(3k^2/r)` is increasing for `r<=k`. At the terminal
valuation, `R_{i+1}(b)=0`. Iterating therefore gives

    R_i(b) <= (3k)^k

for every `i,b`.

Now use the actual primitive-bin occupancy from
[luna_magnitude_profile.md](luna_magnitude_profile.md): there are at
most `k^4` occupied cells `(i,q)`, where the primitive part lies in
`[2^q,2^{q+1})`. Distinct odd parts in this interval have distinct
residues modulo `2^(q+1)`, so

    |A_{i,q}| <= R_i(q+1) <= (3k)^k.

Summing the cells yields the rigorous full-host estimate

    |A| <= k^4 (3k)^k,
    log |A| <= k log(3k)+4 log k.

This is weaker than the standard `k>=c log |A|` bound and does not
improve any unrestricted workspace lower bound. It is a correct
combination of residue maxima with actual magnitude/primitive cells,
not an abstract profile construction.

## 3. What prevents a stronger conclusion here

The precision needed to count an actual primitive-bin cell is
`b=q+1`: only then is reduction modulo `2^b` injective on the bin
`[2^q,2^{q+1})`. The interval budget at that precision can have depth
`min(k,q+1)`, so when `q` is large it gives only the `k^2` aggregate
budget and the product above can be `(3k)^k`. Taking smaller `b` shortens
the interval budget but merges up to `2^(q-b)` actual values in a
single residue class. Round35's `k^4` cell count does not control that
within-cell multiplicity.

This is a limitation of this residue-count argument, not a counterexample
host: it does not show that such residue profiles with near-maximal
multiplicity and tiny `M(A)` are realizable. To improve the full-host
bound, one would need an additional mechanism tying repeated values in
a residue class to actual same-phase midpoint witnesses, or a stronger
weighted interval budget than `k Delta`.
