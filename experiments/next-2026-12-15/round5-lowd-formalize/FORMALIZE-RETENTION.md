# R5-E — Low-D retention formalization: statement map vs LOWD-CLOSE.md Theorem R

Date: 2026-12-15. Track folder:
`experiments/next-2026-12-15/round5-lowd-formalize/`.
Deliverable: `RetentionFormalize.lean` (745 lines, namespace
`Erdos787Analytic.RetentionFormalize`), single-file compiled against
canonical oleans. **No canonical file was edited** (git status shows only
the new track folder). No `sorry`/`admit`/`native_decide` (rg scan: the
only hit is the header sentence stating this).

Inputs read first: canonical `AGENTS.md`;
`track4-lowD-close/LOWD-CLOSE.md` (Theorem R §5, roadmap §7);
`round4-w2w3/FORMALIZE-W2W3.md` + canonical
`proofs/analytic/Erdos787Analytic/Sub572W2W3.lean`;
`round2-chang-formalize/ChangGeneral.lean` and its canonical promotion
`Sub570ChangGeneral.lean`; canonical `Sub571W1.lean`;
`overnight-2026-12-15/phase4-fourier/FOURIER.md` §§1–5 (the `η`-branch
recurrence is paper-only there); canonical `ChangDissociated.lean`
(`DissociatedSet`, `exists_maximal_dissociated_span`),
`RelativeMeasure.lean` (`IsDissociatedModulo` :602,
`exists_maximal_isDissociatedModulo` :608,
`exists_rep_modulo_of_maximal` :635), and the frozen Bohr API in
`Sub569UyarLocal.lean` (`BohrSet`, `phase` :2702) for the Stage-2
assessment in §3.

## 1. Setting chosen (and why)

- **Stage 1/2 ambient group:** arbitrary `[AddCommGroup G] [DecidableEq G]`,
  exactly the Sub572 conventions (`capacityW`, `psiAt`, `tripleFinset`,
  `energy` over `G`). This instantiates to `G = ℤ` (integer layers) or
  `G = ZMod M` (cyclic model) without change; the Stage-1 theorem needs
  no group-specific property beyond Sub572's.
- **Boxes:** an index type `ι`, a finite index finset `𝒬 : Finset ι`, and
  Boolean indicators `Q : ι → G → Bool`. `boxFinset F Q i q = (F i).filter
  (Q q ·)`, `boxCard = n_i(Q)` (lines 45–56). Boolean boxes (rather than
  `Set G`-valued boxes) avoid all decidability friction for
  `Finset.filter`; a paper box `Q ⊆ ℤ` becomes `fun x => decide (x ∈ Q)`
  after any finite-window truncation.
- **Stage 2 finite model:** `ZMod M` with a chosen inverse-of-two
  coefficient `c` (`2·c = 1`), not the `ℤ` midpoint. Reason: on `ZMod M`
  the midpoint `c·(x+y)` is a *total* function with proved doubling and
  injectivity (`zmodMid`, lines 540–566), and `c` exists iff `2` is a
  unit (`ZMod.isUnit_iff_coprime`), in particular for odd `M`
  (`exists_two_mul_eq_one_zmod_of_odd`). On `ℤ` the midpoint is only
  partially defined (parity), so the abstract lemma's total map
  `m : G → G → G` would need an arbitrary extension off adjacent pairs.
- **Stage 3 group:** finite `[Fintype H]`, the convention of Sub570 /
  `RelativeMeasure`. Instantiation for the retention application is
  `H = ZMod M` with `p` the transferred minimizer (transfer = remaining
  goal G3 below).

## 2. Stage 1 — abstract retention implication (complete, proved)

Declarations (line numbers in `RetentionFormalize.lean`):

| LOWD-CLOSE Theorem R component | Lean declaration | Status |
|---|---|---|
| `S_t = Σ_{k=1}^t B₀^k`, `B₀ = 2^d·A` | `lossSum` (67, recursive `S₀=0`, `S_{m+1}=B+B·S_m`), `lossSum_eq_sum_range` (75: `= Σ_{k<m} B^{k+1}`) | **proved in file** |
| Backward iteration `n₀(Q) ≤ S_t` (bad box), `Σ_bad ≤ |𝒬_bad|S_t` | `boxCard_unroll` (102: `n_i ≤ B^m n_{i+m} + S_m`), `boxCard_zero_le_lossSum_of_bad` (134), counting inside main theorem | **proved in file** (from `hrec` interface) |
| `S_t ≤ t·B₀^t` (used in `log Λ` bound) | `lossSum_le_mul_pow` (89, `1 ≤ B`) | **proved in file** |
| Combination: `W ≥ c₀(N − |𝒬_bad|S_t)_+` (FOURIER Thm 2) | `capacityW_ge_of_recurrence_osc` (174) | **proved in file** (from `hrec`, `hcover`, `hosc` interface + Sub572 `ψ`) |
| Total-box form `|𝒬_bad| ≤ |𝒬|` | `capacityW_ge_of_recurrence_osc_total` (283) | **proved in file** |
| `(★)` numeric `Λ ≤ N/2 ⇒ W ≥ 5N/16` | `five_mul_card_div_sixteen_le_capacityW_of_osc` (319) | **proved in file** |
| `(★)` log form `d·logL + log t + t(d·log2 + logA) ≤ log(N/2)`, `|𝒬|=L^d` | `five_mul_card_div_sixteen_le_capacityW_of_log_star` (373) | **proved in file** (log inequality itself assumed as `hstar`) |
| `ψ ≥ 1` on `F_t` ⇒ OSC from oscillation `err` | `capacityW_ge_of_oscillation_err` (345, `c₀ = 1 − err`) | **proved in file** from Sub572 `one_le_psiAt_of_minimizer` |
| `Σ_{ambient} ψ = W`, `ψ ≥ 0`, `ψ = 0` off `F+F−F` | `sum_psiAt_tripleFinset_eq_capacityW`, `psiAt_nonneg`, `psiAt_eq_zero_of_not_mem` (Sub572) | **imported** |
| Generic `∑_S ψ ≤ ∑_T ψ` for vanishing `ψ` | `sum_le_sum_of_nonneg_vanish_outside` (149) | **proved in file** |

Main theorem statement (abbreviated; `p` a minimizer on `↥(F t)`):

```
capacityW_ge_of_recurrence_osc (hp0 hp1 hmin) (hc0 : 0 ≤ c0)
  (hcover : ∀ x ∈ F 0, ∃ q ∈ 𝒬, Q q x = true)
  (hrec : ∀ i < t, ∀ q ∈ 𝒬, n_i(q) ≤ (2^d·A)·(1 + n_{i+1}(q)))
  (hosc : ∀ q ∈ 𝒬, good q → ∀ x ∈ F 0 ∩ q, c0 ≤ psiAt p x) :
  c0 * max (N − |𝒬_bad|·S_t) 0 ≤ capacityW (F t)
```

Remarks on fidelity to Theorem R:

- The paper's `α_i ≤ A` and ratio hypotheses (`n_i/4 ≤ n_{i+1} ≤ n_i/2`,
  `n_t ≥ N/4^t`) are **not** hypotheses of the Stage-1 theorem: the
  additive loss bound needs only the recurrence. Those hypotheses enter
  the paper only upstream, to bound `MP2*`, hence `d` and `L`, hence to
  verify `(★)` (see §5, goal G5).
- `D_low(F_t) ≤ D0` is **not** a hypothesis of the Stage-1 theorem
  either: it is encapsulated by `hosc` with `c0 = 5/8` (paper: low-D
  gives tail `≤1/8` + main oscillation `≤1/8`, total `≤3/8`). The
  `err`-form corollary (345) makes the interface one level finer:
  `ψ ≥ 1` on `F_t` is imported from Sub572, not assumed.
- The minimizer interface `(hp0, hp1, hmin)` is exactly the output
  bundle of Sub572 `w3_certificate` (which additionally packages
  `ψ ≥ 1`, `ψ = 1` on support, ambient sum — the first two are used
  only via `one_le_psiAt_of_minimizer` in the `err` corollary).
  Instantiating `p` needs `(F t).Nonempty` for `w3_certificate`.

## 3. Stage 2 — domination/branch counting (abstract core proved; `η`-branches remain)

Proved in file:

| Paper step (FOURIER.md §1) | Lean declaration | Status |
|---|---|---|
| (ii) Domination: `|C_ε| ≤ |U|(1+n_{i+1}(Q)) ≤ A(1+n_{i+1})` | `card_le_of_domination` (448) | **proved in file**, fibre-counting form (no choice function): fibres `{x∈C \| m u x ∈ D}` inject into `D` |
| (iii) Sum over `2^d` branches | `one_step_recurrence_of_branch_data` (491) | **proved in file** (cover `C ⊆ ⋃ branch` suffices; disjointness/partition not needed) |
| One-step recurrence shape feeding Stage 1 `hrec` | `one_step_boxCard_recurrence_of_branch_data` (515) | **proved in file** |
| Midpoint map in odd `ZMod M`: `2·mid = x+y`, injectivity, `c` exists for odd `M` | `zmodMid`/`two_mul_zmodMid`/`zmodMid_inj_left`/`exists_two_mul_eq_one_zmod_of_odd` (540–566) | **proved in file** |

**Not attempted in Lean (exact remaining goals).** To discharge the
`hbranch`/`hcover` hypotheses of `one_step_boxCard_recurrence_of_branch_data`
in the `ZMod M` odd model (or the `ℤ` model), the paper's (i) remains:

- **(G2a) Square roots of characters.** For each box character
  `ξ_j ∈ Λ₀ ⊆ AddChar (ZMod M) ℂ`, produce `η_j` with `2·η_j = ξ_j` in
  the character group. Feasible when `M` is odd (multiplication by `2`
  is a bijection on a finite abelian group of odd order); on `ℤ` use
  `η_j(n) = γ_j·n/(2M)` into `AddCircle 1`. No such lemma was found in
  the canonical tree (the frozen `BohrSet.phase` API in
  `Sub569UyarLocal.lean:2702ff` gives phase lifts for a *single*
  character value, not square roots or branch partitions).
- **(G2b) Arcs and branches.** With arcs `I_j` of length `1/L < 1/2`,
  define `C_ε = {x ∈ F_i∩Q | η_j(x) ∈ I_j^{ε_j} ∀j}` and prove the cover
  `F_i∩Q ⊆ ⋃_ε C_ε` (from `2η_j(x) = ξ_j(x) ∈ I_j`) and
  `|{ε}| = 2^d`. This is finite `AddCircle`/interval bookkeeping
  (half-open arcs, doubling preimages) with no existing canonical API.
- **(G2c) Branch midpoint lemma.** `x, y ∈ C_ε`, `x + y = 2z` (in `ℤ`),
  resp. `z = c·(x+y)` (odd `ZMod M`), implies `z ∈ Q`: at the `η`-level
  choose the unique lifts in intervals `J_j^{ε}` of length `ℓ_j/2 < 1/2`;
  their sum lies in `J_j + ε_j`, whose `𝕋`-image is `I_j`, and
  `ξ_j(z) = η_j(x) + η_j(y)` has no square-root ambiguity. This lift
  argument is the analytic heart of FOURIER §1(i) and is paper-only.
- **(G2d) Maximal independent sets.** For each branch, a maximal
  independent `U_ε ⊆ C_ε` in the midpoint graph `G_i[C_ε]` with
  `|U_ε| ≤ α(G_i) ≤ A` and domination encoded as
  `∀ x ∈ C_ε, x ∈ U_ε ∨ ∃ u ∈ U_ε, m u x ∈ F_{i+1}∩Q`. (Existence
  pattern: `Finset.exists_maximal` as in
  `ChangDissociated.exists_maximal_dissociated_span`; independence
  number conventions: Sub571 `alphaMid`/`targetIndepFamily`.)
  In the `ℤ` model the total map `m` must additionally be chosen to
  agree with `(x+u)/2` on adjacent pairs (parity friction, §1).

Once (G2a)–(G2d) are supplied, `hrec` of Stage 1 is discharged with
`B₀ = 2^d·A` — that is the exact interface seam.

## 4. Stage 3 — Chang application (complete, proved)

| LOWD-CLOSE component | Lean declaration | Status |
|---|---|---|
| Glue: `IsDissociatedModulo {0} ⇒ DissociatedSet` (roadmap §7 row 3) | `dissociatedSet_of_isDissociatedModulo_zero` (576) | **proved in file** (subset-sum collision ⇒ signed sum `= 0` ⇒ trivial) |
| Maximal `Λ₀ ⊆ S_τ` spanning `S_τ` with `{-1,0,1}` coeffs, no error | `exists_dissociated_span_and_chang_bound` (641) | **proved in file** from `RelativeMeasure.exists_maximal_isDissociatedModulo` + `exists_rep_modulo_of_maximal` (`S = {0}`) |
| Chang bound `d·τ² ≤ 2log(MP2)` and `≤ 2log(2+MP2)` | same theorem, last two components | **proved in file** from Sub570 `card_mul_sq_le_two_mul_log_measure_general` + log monotonicity |
| `d ≤ 128·D₀²·log(2+MP2)` at `τ = 1/(8D*)` (`C_Ch = 2`) | `card_le_128_mul_of_chang` (691) | **proved in file** (pure algebra from the Sub570 cardinality bound; `D* ≤ D0`, `log ≥ 0`) |

Note: the maximality conclusion retained in `exists_dissociated_span_and_chang_bound`
is maximality in the `IsDissociatedModulo {0}` sense (the form
`RelativeMeasure` provides); `DissociatedSet Λ₀` is proved separately.
This matches the paper's use (maximal dissociated-modulo-`{0}`).

## 5. Remaining upstream goals (paper-only; not in this file)

Quoted exactly, so the interface is auditable:

- **(G1) Fourier oscillation ⇒ `hosc`/`hoscerr` with `err = 3/8`.**
  Tail: `|ψ_{S_τ^c}(x)| ≤ τ·D* = 1/8` at `τ = 1/(8D*)` (Parseval in the
  `fourierCoeff` normalization); main term: `|ψ_{S_τ}(x) − ψ_{S_τ}(y)| ≤ 1/8`
  for `x, y` in one `Λ₀`-box (`L ≥ 16πD₀d`, using the Stage-3
  `{-1,0,1}`-representation and `Σ|p̂|³ ≤ MP2*`). Needs: construction of
  the arc box system from `Λ₀` (characters `γ_j ∈ Λ₀`, `L^d` boxes) —
  the same arc bookkeeping as (G2b) — plus the arc-distance estimate.
  Delivers `hoscerr` with `err = 3/8`, hence `c₀ = 5/8` by (345).
- **(G3) Transfer `ℤ → ZMod M`.** For `M > R₀ + 2R_t`, embedding
  `I = [minF₀ − R_t, maxF₀ + R_t] ↪ ZMod M` preserves `E, D, P2` and the
  `ψ` values on `F₀` (cyclic convolutions agree on `I`). Required to
  instantiate Stage 3 at `H = ZMod M` with the transferred `p*` and to
  read (G1)/(G2) in the cyclic model.
- **(G4) `D_low` attainment.** `D_low(F_t) = min{D(p) : p minimises E}`
  is attained (argmin nonempty by Sub572 `exists_minimizer_energy`;
  `P2` continuous). Not needed by the Stage-1/3 interfaces (they take
  `p*`/`D*` as given), but needed to phrase Theorem R's hypothesis
  `D_low(F_t) ≤ D0` as a property of `F_t` alone.
- **(G5) Hull/(★) verification.** From `D_low ≤ D0`, `M ≤ 3R₀+1`,
  `P2* ≤ D0/n_t` (via Sub572 `card_le_capacityW`: `W ≥ n_t`), 
  `n_t ≥ N/4^t`, derive `MP2* ≤ X_t`, `Δ_A`, and at `t = t_R` the
  hypothesis (H_hull) `Δ = o(λ/logλ)` ⇒ the `(★)` inequality assumed
  as `hstar` in (373). This is real-asymptotic bookkeeping (no Lean
  `Asymptotics` interface in this file) and is where the dense-hull
  hypothesis `log g₀` lives; the file deliberately takes `hstar` +
  `|𝒬| = L^d` as the exact interface instead.

## 6. Hypothesis classification (summary)

**Proved in file:** recurrence unrolling and bad-box counting; the
retention combination (given `hrec/hcover/hosc`); total-box and
`5N/16` corollaries incl. the log-`(★)` form; abstract domination and
branch summation; `ZMod` midpoint facts; `IsDissociatedModulo {0} ⇒
DissociatedSet`; maximal spanning `Λ₀` + Chang bounds + `128·D₀²` form.

**Imported from canonical oleans:** Sub572 (`capacityW`, `psiAt`,
`tripleFinset`, `energy`, ambient-sum/nonneg/vanishing/`ψ≥1` lemmas);
Sub570 (`card_mul_sq_le_two_mul_log_measure_general`,
`card_mul_sum_sq_pos_general`); `RelativeMeasure`
(`exists_maximal_isDissociatedModulo`, `exists_rep_modulo_of_maximal`,
`IsDissociatedModulo`); `ChangDissociated` (`DissociatedSet`).
No direct Sub571 theorem is invoked (its `convAt` enters only through
Sub572 imports). Exact integrated names verified in source:
`Erdos787Analytic.W2W3Formalize.*` (Sub572), `Erdos787Analytic.*`
(Sub570, `RelativeMeasure`, `ChangDissociated`).

**Assumed interface (explicit hypotheses, paper-proved upstream):**
per-box recurrence `hrec` (discharged exactly by Stage-2 branch data
once (G2a)–(G2d) exist); box cover `hcover`; oscillation
`hosc`/`hoscerr` (from (G1)); minimizer bundle `(hp0,hp1,hmin)` on `F_t`
(from Sub572 `w3_certificate`); `|𝒬| = L^d` and log-`(★)` `hstar`
in the log corollary only (from (G5)). Nothing is hidden: every
`assumed` item is a named hypothesis of the proved implications.

## 7. Compile and axiom evidence

All runs: cwd `proofs/analytic`, fresh `lake env lean` process per file,
reusing canonical/Mathlib oleans (`Sub570`, `Sub571`, `Sub572`,
`RelativeMeasure`), **no `lake build`**, no canonical file modified.

```
lake env lean …\round5-lowd-formalize\RetentionFormalize.lean → exit 0, no errors, no warnings (final timed run: 19.2 s, Lean 4.36.0)
```

The file ends with 11 `#print axioms` probes. Every probed theorem —
`capacityW_ge_of_recurrence_osc`, `capacityW_ge_of_recurrence_osc_total`,
`five_mul_card_div_sixteen_le_capacityW_of_osc`,
`capacityW_ge_of_oscillation_err`,
`five_mul_card_div_sixteen_le_capacityW_of_log_star`, `boxCard_unroll`
(only `[propext, Quot.sound]`), `one_step_recurrence_of_branch_data`,
`card_le_of_domination`, `dissociatedSet_of_isDissociatedModulo_zero`,
`exists_dissociated_span_and_chang_bound`, `card_le_128_mul_of_chang` —
depends only on the standard axioms `[propext, Classical.choice,
Quot.sound]` (full output reproduced by running the file; see
`EXPERIMENT.md`).

SHA-256: `RetentionFormalize.lean` =
`0CB931106BCEDB92A66919CD2B5A349ADFF67B5E15A6E10F50B5F0BF79B9D8B0`.

## 8. Integration proposal (text only, NOT applied)

Canonical module name `Sub573Retention` (next free after `Sub572W2W3`;
verify unused by grep at integration time). Copy
`RetentionFormalize.lean` →
`proofs/analytic/Erdos787Analytic/Sub573Retention.lean` unchanged
(namespace `Erdos787Analytic.RetentionFormalize` kept, mirroring
`Sub571W1`/`W1Formalize`). Imports `Sub572W2W3`, `Sub570ChangGeneral`,
`RelativeMeasure` — all canonical, no cycle. Registration would need:
an import line in `Erdos787Analytic.lean`, a `verify_all.py` module
entry, and axiom probes for `capacityW_ge_of_recurrence_osc`,
`one_step_recurrence_of_branch_data`,
`exists_dissociated_span_and_chang_bound`. Do not register on the
strength of this scratch run alone; re-run single-file + probes in-tree.
