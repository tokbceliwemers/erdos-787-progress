# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-track4-lowD-close-01 /
  2026-12-15 / Track 4 of 5 (subagent) /
  `experiments/next-2026-12-15/track4-lowD-close/`.
- **Exact claim, quantifiers and hypotheses:**
  *Claim.* Let `F_0,…,F_t ⊆ ℤ` be finite nonempty layers, `F_{i+1}` midpoints
  of distinct pairs in `F_i`, `α(G_i)≤A` (`A≥1`) for `i<t`, `n_i=|F_i|`,
  `N=n_0`, `n_t≥N/4^t`. Let `F=F_t`, `D_low(F)=min{D(p): p minimises E(p) on F}`,
  `D(p)=P2(p)/E(p)`, and assume `D_low(F_t)≤D0` (`D0≥1` fixed).
  Let `M ≤ 3R_0+1` be the transfer modulus (`M>R_0+2R_t`), `g_0=R_0/N`,
  `Δ_A=log(2+(3g_0+1)D0·4^t)`, `d≤128·D0²·Δ_A` the maximal-dissociated
  dimension at `τ=1/(8D*)`, `L=⌈16πD0d⌉+1`, `Λ=L^d·Σ_{k≤t}(2^dA)^k`.
  *Then* `W(F_t) ≥ (5/8)(N−Λ)_+`; under the explicit sufficient condition
  `d·logL+logt+t(d·log2+logA) ≤ log(N/2)` (⋆), `W(F_t)≥5N/16>N/(8A²)`.
  At `t_R=⌈4log₂(2A)⌉` with `A=Cλ³` (`C,D0` fixed) and quantified hull
  `Δ=o(λ/logλ)` (implied by `log g_0=O(logλ)`), (⋆) holds for large `N`.
  *Scope:* restricted chains only; low-D* + quantified-hull regime only;
  partial chains (no terminal cost claim); arbitrary integer hosts within
  the chain model (no interval restriction). Intermediate-D* and sparse
  hulls beyond (⋆) are open and untouched.
  *Inputs:* W1–W3 (`CAPACITY.md`, proved on paper there);
  Theorem A general-measure Chang (`../track1-chang/CHANG.md` §2,
  `C_Ch=2`, proved on paper; independently re-derived in
  `LOWD-CLOSE.md` §3); Fourier/Bohr lemmas (`FOURIER.md` §§1–4, proved there).
  *Lean:* frozen theorems read verbatim (inventory `LOWD-CLOSE.md` §2);
  **no Lean run, no new Lean theorem**.
- **Method and reason for testing:** Inventory the frozen Chang-type
  theorems (`BernsteinChang`, `ChangDissociated`, `RelativeMeasure`,
  `RelativeChang`, `SandersAssembly`, `ChangEntropyIncrement`) against
  Phase 4's need (dissociated dimension of the `p*`-weighted spectrum
  `S_{1/(8D*)}`); test whether (a) uniform Chang + transfer, or
  (b) the weighted `c0` bound, suffices; re-derive the low-D theorem
  tracking every constant. Finding: neither (a) nor (b) as stated, but
  the Bernstein proof itself, with weighted Jensen and an `L²`-density
  Cauchy–Schwarz step, proves the general bound with `C_Ch=2`
  (Track 1 Theorem A; §3 here). Numerics stress-test that inequality
  and the atom/tiny-atom failure modes of the alternative routes.
- **Reproduce:** working directory
  `experiments/next-2026-12-15/track4-lowD-close/`; Python 3.11.9,
  NumPy 2.4.6; command `python scripts/general_chang_stress.py`
  (deterministic seeds; writes `results/results.json`, prints summary
  also saved in `results/run_log.txt`). Runtime a few seconds.
  No Lean build was run (per instructions; canonical `verify_all`
  had just finished elsewhere). Light python only.
- **Verdict:** **proved on paper modulo named paper inputs** —
  i.e. closed unconditionally modulo W1–W3 (paper) + Theorem A
  (paper), in the low-D* + quantified-hull regime. Not Lean-checked.
  Numerics: sanity checks only (worst ratio `0.7213≤1`; Bernstein
  chain inequalities all verified on the test case; tiny-atom `c0`
  blow-up exhibited). Cross-check: Track 1 (`CHANG.md`) independently
  proved the same bound with the same constant; §5.3 of
  `LOWD-CLOSE.md` reports both forms (`log(MP2)` sum form and
  `log(2+MP2)` quoted form; differ by `≤128D0²log3` in `d`).
- **Evidence:** proof + inventory + constants: `LOWD-CLOSE.md`
  (Theorem G/A §3, transfer counterexample §4, Theorem R §5,
  roadmap §7). Script: `scripts/general_chang_stress.py`.
  Results: `results/results.json`, `results/run_log.txt`.
  SHA-256 (at record creation; see also `SHA256SUMS.txt`):
  - `LOWD-CLOSE.md` `9a5b462e9a171dff8169491a93600f772b067fb664034cab19a19ab2fd392626`
  - `scripts/general_chang_stress.py` `2a2e5f87486343d9599885d01078c108a631b8678d8011e30851582e667e63b6`
  - `results/results.json` `2955df31cd489457ca8ab58f63b71ca4094d272b4b7d4447ff7ca730e46bef66`
  - `results/run_log.txt` `6ce30ec3ee9c1a3c8169344bf3585f7b89fce58148c1600a4c1ff325293f575a`
  Independent check: Track 1's independent paper proof
  (`../track1-chang/CHANG.md` §2) and numerics (worst ratio likewise
  `1/(2ln2)≈0.72`); frozen Bernstein ingredient
  `BernsteinChang.lean:349` read verbatim (not re-run here).
- **What failed, and why:** (1) The frozen weighted bound
  `RelativeMeasure.lean:126` (`2log((c0|X|)⁻¹)+2K`, uniform-`X`
  coefficients) fails for `p*`: wrong spectrum and `c0=min p*`
  blow-up (numerically `2log(1/(ε·257))`: `2.7→44.2` as
  `ε=10⁻³→10⁻¹²`, while `2log(MP2)→1.39`). (2) The `μ_F`-spectrum
  transfer route fails for arbitrary `p` (explicit counterexample,
  `LOWD-CLOSE.md` §4: `p=½U+½δ₀` has `|p̂|=½` where `μ̂=0`); for
  minimizers it is unproved and unnecessary. (3) SandersAssembly
  closeness radius (`ρ''≥ρνδ²/(10⁶|Γ|²(1+…))`) is **not** the
  blocker (only polynomially small); the blocker there is the
  `μ_X`/Bohr-`Γ` mismatch. Precise step that was missing in Lean:
  a general-probability Chang statement — supplied on paper by
  Theorem A.
- **Retention:** all files in this track folder are the unique record
  of this experiment; `results/results.json` and `results/run_log.txt`
  are deterministic regenerations via the command above (verify by
  rerun + SHA-256). `LOWD-CLOSE.md` and this record are hand-written
  sources, not generated. Nothing outside the track folder was
  written (per task scope; coordinator to register in
  `experiments/INDEX.md`).
- **Next experiment or stopping reason:** Stopping for Track 4:
  low-D closure achieved modulo W1–W3 + Theorem A (paper).
  Successors (not this track): (i) Lean formalization of Theorem A
  (roadmap `LOWD-CLOSE.md` §7, row 2, reusing
  `sum_exp_bern_le:349` verbatim); (ii) intermediate-D* regime and
  sparse-hull realizability (overnight `STATUS.md` §8.2).
