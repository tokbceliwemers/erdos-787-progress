# Proof of the 1/13 lower bound

This folder contains everything needed for the formally verified proof that

    g(n) >= (1/204800) * (log n)^(14/13) * (log log n)^(-(22/13))

for all sufficiently large `n` (explicitly `n >= ceil(exp (exp 4000))`),
where `g(n)` is the maximum cardinality of a sum-free subset of `[1, n]`
under the formalization's `SumFreeWrt` predicate
(`forall a in S, forall b in S, a != b -> a + b notin [1, n]`).

## Final theorem

`proofs/analytic/Erdos787Analytic/Sub201FinalG.lean`:

- `final_lower_bound201_explicit` — the bound for `n >= N0201`
- `final_lower_bound201` — the `exists N0, forall n >= N0` form
- `exists_large_sumFree201_explicit` — attainment: an explicit large sum-free `S`

## How to verify

From this folder's root:

    cd proofs/analytic
    lake build Erdos787Analytic.Sub201FinalG

and the full audit (all Lean modules + axiom probes + C++/SAT pipelines):

    python verify_all.py

The Lean proof depends only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no extra axioms.

## Caveats

- Sum-free is the distinct-pair notion above, used uniformly in the tree.
- The threshold `ceil(exp(exp(4000)))` and constant `1/204800` are crude;
  the exponents `14/13` and `-22/13` are the audited ones.

## Contents

- `proofs/analytic/` — all Lean sources (`.lake` build artifacts excluded;
  first build fetches/builds the Mathlib cache per `lakefile`/`lean-toolchain`)
- `verify_all.py`, `README.md` — verification harness
- `code/`, `data/`, `paper/`, `docs/`, `figures/`, `problems/` — supporting
  material referenced by the harness and the audit trail
