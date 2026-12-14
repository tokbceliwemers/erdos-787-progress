# Conditioned summand: numerical budget check

This is the arithmetic-only part of the conditioned centred-summand estimate
in `conditioned_moment_configuration_bound.md` §1.3. The Lean file
`proofs/analytic/Erdos787Analytic/ConditionedGraphBudget.lean` imports only
Mathlib and checks the following implication for `k ≥ 3`, `m ≤ k`, `P ≥ 1`,
`P₀ = kP`, and `w = 4/(2 + 1/log(2k)) - 1`:

* If `1 ≤ B ≤ exp(P/4)`, `0 ≤ A₀`, `A₀B ≤ exp(P₀/4)`,
  `1 ≤ C ≤ exp(P/4)`, and `exp(-P₀/4) ≤ Q`, then the tilt prefactor is at most
  `exp(1) Q`. The proof splits the powers into four `exp(1/4)` factors,
  including `Q^(−1/P₀) ≤ exp(1/4)`.
* It proves `1/3 ≤ w ≤ 1` and `k^(2−2w) ≤ exp(2)`, then uses the exact
  bounds `G^m ≤ exp(1)` and `(2G)^(2(1−w)) ≤ 9`, where
  `G = 1 + 1/(100k)`.
* For `δ = c k^(−2)` and `0 ≤ c ≤ (1/(36 exp(4)))^3`, it proves
  `c^w ≤ 1/(36 exp(4))` and hence the full prefactor-weighted summand is at
  most `Q/(4k²)`.

Verification: from `proofs/analytic/`,
`lake env lean Erdos787Analytic/ConditionedGraphBudget.lean` exits 0. Lean emits
some tactic-style linter warnings; there are no proof errors.

**Scope limitation:** this file assumes the graph-derived caps on `B`, `A₀B`,
`C`, and the lower bound on `Q`; it does not establish those caps from the
graph-counting argument. The actual graph caps and their connection to the
conditioned configuration sum remain to be supplied. This check alone does
not establish the global moment/configuration bound.
