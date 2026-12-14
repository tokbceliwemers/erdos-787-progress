# Overnight status — Erdős #787, 15 December 2026

Tracks: `phase1-lemmaM/` (Lemma M counterexample), `phase2-capacity/`
(W1–W3 + calibration), `phase4-fourier/` (Bohr/Fourier propagation),
`phase5-constructions/` (adversarial families), coordinator notes in
`RETENTION-NOTES.md`. All numerical work is Python (NumPy/SciPy/OR-Tools);
**no new Lean theorems were formalized tonight** (by design: mathematics
first). Frozen 1/13 releases untouched; nothing published.

## 1. Strongest new rigorously established theorem

**Lemma M is false as formulated** (Phase 1, paper proof, `phase1-lemmaM/REFUTATION.md`).
For every fixed `(C, c, θ)` there are arbitrarily large `N` and steps
`i ∈ [i*, h-1]` of the hybrid family (two concentric shrinking blocks +
shared Bernoulli(q) backbone, q=λ^{-1/2}, λ=log(2N)) satisfying every
premise of Lemma M (ratios in [1/4,1/2], a_i ≤ 1400λ³, hence ≤ Cλ³ after
the recorded parameter adjustment for given C<1400) while **both**
alternatives (i) and (ii) fail for **every** decomposition into
≤A²-blocks + remainder. Quantifier handling: choose i* with
θ^{i*} < c²/128 and 3^{i*+1} > 6C; steps are Θ(log log N) in number.

Runners-up (also paper-proved tonight): W1 with constant exactly 1/A,
W2 as proposed, W3 variational certificate incl. endpoints (Phase 2);
Bohr recurrence `n_i(Q) ≤ 2^d A(1+n_{i+1}(Q))` via η-branching
(Phase 4); backbone-floor tension bound T ≤ 3log₂λ+O(1) for hybrid-type
families (Phase 5, modulo quoted §B–C lemmas).

## 2. Lemma M: refuted

Yes — as formulated in audit STATUS §H.4, for prefixes. Items A–F all
verified independently (see REFUTATION.md): the suspected fatal flaw in
(C) is not one (concentric shrinking ⇒ deterministic margins ≥
N/(2·3^{i+1})−2 ≫ B for block points; backbone points covered by disjoint
pairs with failure ≤ (1−q²)^B ≤ (2N)^{-10}); (D) needed one correction
(hit probability is backbone density q, not average density p_{i+1} —
with that correction a_i ≤ 1400λ³, and backbone reuse across layers is
legitimate because the bad event is contained in a union over
deterministic tuples). **Limits:** only Θ(log log N) steps (h≈(log λ)/(4log 3));
does not refute AUD-08, does not complete a chain, does not improve g.

## 3. Capacity lemmas proved

- **W1** (paper proof): Σ_x p(x)² + Σ_{y∈Y}(p*p)(2y) ≥ 1/A via
  Motzkin–Straus mass transfer; diagonal accounted explicitly.
  (Convention flag: formula is the midpoint convention; literal-sum form
  Σ_{s∈Y}(p*p)(s) ≥ 1/A, same constant.)
- **W2**: W(X) ≤ A²(1+√|Y|)² ≤ 4A²|Y| (Y≠∅); |X| ≤ W(X) ≤ |X+X|.
  Σ_x p(x)² ≤ √E(p) verified with constant 1.
- **W3**: ψ=(p*p*p̃)/E(p) satisfies ψ≥1 on F, ψ=1 on supp(p), ψ≥0,
  via elementary one-sided perturbation (no KKT gap); ∂E/∂p_t=4(p*p*p̃)(t).
  **Correction C2:** Σψ = W(F) is over the ambient group, not F
  (Σ_F ψ ≤ W). Dual sufficiency corollary E(q) ≥ c⁴E(p) if min_F ψ_p ≥ c.

## 4. Capacity retention: conditionally proved (low-D), untested in general

- **Proved (conditional):** low-D* case. If D* ≤ D₀, dense hull
  (log g₀ = O(log λ)), and general-measure Chang dimension bound holds,
  then W(F_t) ≥ 5N/16 at t_R = ⌈4log₂(2A)⌉ — retention (R) with losses
  log Λ = O((log log N)²) ≪ log N (Phase 4).
- **Refuted as a proof method:** plain (2^dA)/step backward propagation
  (log-loss ≈0.684(lnλ)² already at i=h vs O(lnλ) slack; Phase 2 §6).
- **Neither proved nor refuted in general:** hybrid family has
  D ≈ (3/2)√λ (intermediate, outside low-D* case) and reaches only
  h/t_R → 0.013 of the required steps — retention holds trivially there
  (slack ~λ^{23/4}) but the family is too short to test (R) at t_R.
  Phase 5: no tested family defeats retention (see §6).

## 5. Exact quantitative Fourier/Bohr losses

- Per-step factor: 2^d·A. Empty terminal box: n₀(Q) ≤ Σ_{k=1}^t (2^dA)^k ≤ 2(2^dA)^t.
- Total subtractive loss: Λ = |𝒬|·S_t, S_t = Σ_{k≤t}(2^dA)^k;
  retention constant c₀ = 5/8 (oscillation ≤1/4 tail + ≤1/8 main).
- Fourier tail: |ψ_{S^c}| ≤ τD in unnormalized normalization, so τ=1/(8D)
  giving ≤1/8 is **exactly correct** (M cancels; unitary normalization
  needs τ/√M). "Below threshold" means |p̂(γ)| < τ, not small |γ|.
- Dissociated boxes: maximal dissociated Λ₀ spans S_τ with {−1,0,1}
  coefficients [proved]; L ≥ 16πDd gives oscillation ≤1/8.
  All-S_τ boxes: K ≤ 64D²MP2 unconditional. Arbitrary span-basis boxes
  insufficient (ℤ_M span dim collapses; AP counterexample).
- Chang dimension d ≤ C_Ch·ρ^{-2}·log(2+MP2) for general densities:
  **quoted, unverified** — flagged as the load-bearing gap.
- Low-D losses: log Λ = O((log log N)²); high-D/intermediate-D* (≈A³
  with R_t ≈ n_t/A³) defeats both trivial bounds and propagation — open.

## 6. Newly discovered counterexamples

- **Lemma M dichotomy** — refuted by hybrid family (Phase 1; above).
- **"Minimizer concentrates on dense block"** — refuted numerically
  (equal blocks split 50/50; backbone dominates literal hybrid regime;
  W tracks |F+F|, ratio ∈ [0.618, 0.990] over 39 calibration cases).
- **Plain (2^dA) backward propagation as proof method** — refuted
  quantitatively (Phase 2 §6).
- Phase 5 families failing (proved obstructions): interval/AP collapsing
  (slab/residue α bounds; CP-SAT exact α=108,109 at N=320), whole-block
  (gap), periodic (odd-modulus), product (slice bound α≥n/K_j; parity),
  popular-top (slab; exact α=168 at N=500). Greedy capacity descent:
  ≤7% W gain, uncertified ordering — numerical only.

## 7. Unrestricted bound on g(n): unchanged

No improvement claimed. The 1/13 bound remains the strongest verified
result (frozen releases). Tonight's work is restricted-chain mathematics:
it refutes a proposed structural lemma and isolates why capacity
retention is hard, but proves no new unrestricted bound and constructs
no completed cheap chain (terminal cost unpaid in every family).

## 8. Smallest genuinely unresolved mathematical inputs

1. **General-measure Chang dimension bound** for p-weighted large spectrum
   with explicit constants (Phase 4 quotes `d ≤ C_Ch ρ^{-2} log(2+MP2)`;
   a `log(1/min-atom)` version is useless for minimizers). This is now
   the single quoted-but-unproved input in the low-D retention theorem.
2. **Intermediate-D* realizability:** can genuine chains have
   D* ≈ A³ with R_t ≈ n_t/A³ under the cheap-transition hypotheses?
   Equivalent form: extending hybrid-type families from h ≈ 0.23·log λ
   steps to t_R ≈ 17·ln λ steps while keeping α_i ≤ A — backbone floor
   forces T ≤ 3log₂λ+O(1) for that mechanism (Phase 5 tension theorem,
   modulo quoted lemmas), i.e. T/t_R ≤ 1/4 even optimized. A new mechanism
   must break the backbone-density tension, not just adjust parameters.
3. Lemma M's successor: a multiscale spread-or-block statement with
   block-size cap growing like A^{Ω(i)} or trim parameter growing per step
   (audit §H.4 discussion) — unformulated, let alone proved.

## 9. Recommended next research direction

- Verify/prove the general-measure Chang bound with explicit constants
  (self-contained harmonic analysis; unblocks low-D retention → unconditional
  restricted-chain O(log log N) for low-D* dense-hull chains).
- Attack intermediate-D* realizability directly: either a chain family with
  D* ≍ A³ defeating retention (would refute (R) and redirect the program),
  or a decomposition (high-D forces spread) closing the gap.
- Do not pursue: more constants in the 1/13 proof; naive energy decay
  (refuted); plain box-counting backward propagation (refuted quantitatively).

## 10. Evidence, commands, verification status

- Phase 1: `phase1-lemmaM/REFUTATION.md`, `sim_toy.py`, `sim_toy_output.json`
  (toy numerics labelled heuristic; literal h≥1 needs N≳e^81).
- Phase 2: `phase2-capacity/CAPACITY.md`, `EXPERIMENT.md`, scripts+results
  (rerun-identical numbers, Python 3.11.9/NumPy 2.4.6/SciPy 1.16.3).
- Phase 4: `phase4-fourier/FOURIER.md`, `EXPERIMENT.md`, `scripts/`, `results/`
  (branch/recurrence spot-checks: 2498 branch pairs 0 violations; MILP α checks).
- Phase 5: `phase5-constructions/CONSTRUCTIONS.md`, `scripts/`, `results/`,
  `records/` (3 experiment records), `SHA256SUMS.txt` per track.
- Coordinator: `RETENTION-NOTES.md` (with Phase-2 corrections C2/loss algebra).
- Verification status: **paper proofs + labelled numerics only; no new Lean
  theorems.** Original checkpoint evidence preserved byte-for-byte in T;
  migrated copies with portable-path script fixes under `experiments/`
  (originals of the six scripts in `construction/original-scripts/`).
- Registry: `experiments/INDEX.md` overnight section updated by coordinator.
