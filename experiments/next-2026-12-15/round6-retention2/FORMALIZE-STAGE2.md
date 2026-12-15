# R6-E — Retention Stage-2 branch construction (G2a–G2d) + Stage-3 Fourier tail (G1)

Date: 2026-12-15. Track folder:
`experiments/next-2026-12-15/round6-retention2/`.
Deliverable: `RetentionStage2.lean` (978 lines, namespace
`Erdos787Analytic.RetentionStage2`), single-file compiled against canonical
oleans. **No canonical file was edited** (`git status --porcelain` shows
only untracked `round6-*` experiment folders). No `sorry`/`admit`/
`native_decide` (rg scan: the only hit is the header sentence stating this).

Inputs read first: canonical `AGENTS.md`;
`round5-lowd-formalize/FORMALIZE-RETENTION.md` (goals G2a–G2d §3, G1 §5);
canonical `Sub573Retention.lean` (interfaces: `boxCard`, `boxFinset`,
`one_step_boxCard_recurrence_of_branch_data`, `zmodMid`,
`exists_two_mul_eq_one_zmod_of_odd`, `hrec`/`hoscerr` shapes,
`exists_dissociated_span_and_chang_bound`);
`overnight-2026-12-15/phase4-fourier/FOURIER.md` §1 (η-branching:
`2η_j = ξ_j`, same-branch midpoints stay in the ξ-box, domination
`|C_ε| ≤ A(1+n_{i+1}(Q))`) and §4 (tail `τD`);
frozen Bohr API in canonical `Sub569UyarLocal.lean`
(`Erdos787Beker.AddCharacter` :2390, `BohrSet.doublingEquiv` :2519,
`BohrSet.phase` :2702, `BohrSet.carrier/dilate/mixing_windows`) and
`Sub569UyarWindows.lean` (`pairedBohr_windows` :234).

Imports of the scratch file: `Sub573Retention`, `Sub569UyarLocal`,
`Sub569UyarWindows`, plus canonical `FiniteFourier` (for
`fourierCoeff`/`fourier_parseval`, already in the Sub573 import chain).

## 1. G2a — character square roots: **proved**

Goal (FORMALIZE-RETENTION §3): for odd `M`, every character
`ξ : ZMod M →+ AddCircle 1` has `η` with `2•η = ξ`; finite tuple form.

| Lean declaration | Line | Content |
|---|---|---|
| `sqrtCharacter` | 41 | `η := ξ.comp (BohrSet.doublingEquiv M hM).symm.toAddMonoidHom` (frozen `Erdos787Beker.BohrSet.doublingEquiv`, `x ↦ x+x`) |
| `sqrtCharacter_add_self` | 45 | `η x + η x = ξ x ∀x` |
| `two_nsmul_sqrtCharacter` | 57 | `(2:ℕ) • η = ξ` (ext + pointwise form) |
| `exists_sqrtCharacters` | 70 | tuple: `∀ ξ : Fin d → AddCharacter (ZMod M), ∃ η, ∀ j x, η j x + η j x = ξ j x` |

The scalar form `η(x) = ξ(c·x)`, `2c ≡ 1 (mod M)`, is the same map:
`doublingEquiv.symm` is multiplication by the inverse of 2. The
precomposition form (as instructed) is what is formalized; both the
pointwise `ηx+ηx` and group `2•η` statements are proved.

## 2. G2b — arcs and branches: **proved** (arbitrary arc data)

Arc = image of a half-open real interval in `AddCircle 1`:
`inArc a ℓ θ := ∃ r ∈ Set.Ico a (a+ℓ), (r : AddCircle 1) = θ` (line 86).
Doubling preimages: `inBranchArc a ℓ ε θ` with interval
`[a/2 + ε/2, a/2 + ε/2 + ℓ/2)`, `ε : Bool` (lines 90–97).

| Paper step | Lean declaration | Line | Status |
|---|---|---|---|
| 2-torsion of `AddCircle 1` is `{0, ↑(1/2)}` | `eq_zero_or_eq_half_inself_add_self_eq_zero` | 103 | **proved** (`AddCircle.nsmul_eq_zero_iff` at `n=2`) |
| `2θ ∈ I ⟹ θ ∈ I⁰ ∪ I¹` | `inBranchArc_of_double_mem_arc` | 121 | **proved**, no hypothesis on `ℓ` |
| box cover `F_i∩Q ⊆ ⋃_ε C_ε` | `exists_branch_of_mem_box` | 239 | **proved** (per-coordinate choice) |
| branch finsets `C_ε` | `branchFinset`, `mem_branchFinset` | 272, 278 | **proved** (classical `filter`) |
| `\|{ε}\| = 2^d` | inside `boxCard_recurrence_of_eta_branches` | 366ff | **proved** (`univ : Finset (Fin d → Bool)`) |
| preimages disjoint when `ℓ<1` | `not_inBranchArc_both` | 199 | **proved** (sharpness of FOURIER's `ℓ<1`) |

Instantiation note: the paper's partition arcs `ℓ_j = 1/L_j < 1/2`
(`L_j ≥ 2`, left endpoints e.g. `k_j/L_j`) are a special case of the
arbitrary data `(a_j, ℓ_j)`; the cover/midpoint inclusions above hold for
all `ℓ_j`, and disjointness (hence unique lifts, FOURIER §1(i)) is
separated as `not_inBranchArc_both` under `ℓ_j < 1`. The Sub573 counting
lemma only needs the union cover, so no disjointness is needed downstream.
What remains an explicit hypothesis of the final theorem is the **box
description** `hQ : ∀ x, Q q x = true ↔ ∀ j, inArc (a j) (ℓ j) (ξ j x)`
— i.e. choosing the concrete partition/box system is substitution of
`(a_j, ℓ_j) = (k_j/L_j, 1/L_j)`, not a further proof obligation of G2b as
stated in FORMALIZE-RETENTION §3 (cover + `2^d` branches).

## 3. G2c — branch midpoint lemma: **proved**

| Lean declaration | Line | Content |
|---|---|---|
| `inArc_add_of_inBranchArc` | 173 | same-branch `θ+φ ∈ arc`: real lifts in `[a/2+ε/2, a/2+ε/2+ℓ/2)` sum into `[a+ε, a+ε+ℓ)`, image = arc (`ε∈{0,1}` integer: `AddCircle.coe_period`) |
| `char_apply_zmodMid` | 224 | `ξ (zmodMid c x y) = η x + η y` from `∀z, ηz+ηz = ξz`, `2c=1` (Sub573 `zmodMid`/`two_mul_zmodMid`) |
| `zmodMid_mem_box_of_same_branch` | 258 | tuple form: `x,y ∈ C_ε ⟹ ∀j, ξ_j (zmodMid c x y) ∈ arc_j` |

This is exactly FOURIER §1(i): the identity `ξ(z) = η(x)+η(y)` has no
square-root ambiguity, and the interval-lift sum stays in the doubled arc.

## 4. G2d — maximal independent sets: **proved**; recurrence discharged

`exists_maximal_independent` (line 296): for a finite `C` and symmetric
`Adj`, a maximal independent `U ⊆ C` exists (max-cardinality choice over
the powerset-filter family via `Finset.exists_max_image`; `insert x U`
contradiction for domination), with
`∀ x ∈ C, x ∈ U ∨ ∃ u ∈ U, Adj u x`.

Adjacency is taken in the Sub571 `adjG`/`Edge442` form with target
`T = doubleFinset (F (i+1))`: `Adj u x := u ≠ x ∧ u + x ∈ doubleFinset (F (i+1))`.
Hence `|U| ≤ alphaMid (F i) (F (i+1)) ≤ A` by Sub571 `card_le_alphaMid`
(imported), and `zmodMid_eq_of_add_mem_double` (line 343) converts
`z+z = u+x`, `z ∈ F (i+1)`, into `zmodMid c u x ∈ F (i+1)`; G2c then puts
the midpoint in the box `boxFinset F Q (i+1) q`. Injectivity is Sub573
`zmodMid_inj_left`.

**Main theorem** `boxCard_recurrence_of_eta_branches` (line 366):
given `hc : 2c = 1`, roots `hη`, box descriptions `hQ`, and
`hα : alphaMid (F i) (F (i+1)) ≤ A`, concludes
`boxCard F Q i q ≤ (2^d * A) * (1 + boxCard F Q (i+1) q)`
by applying Sub573 `one_step_boxCard_recurrence_of_branch_data` with
`E = univ (Fin d → Bool)`, `branch ε = branchFinset (boxFinset F Q i q) η a ℓ ε`,
`m = zmodMid c`. Wrappers: `hrec_of_eta_branches` (line 440, exactly the
Stage-1 `∀ i<t, ∀ q∈𝒬` shape) and `boxCard_recurrence_of_sqrt_branches`
(line 457: from **odd `M` alone** — `c` from Sub573
`exists_two_mul_eq_one_zmod_of_odd`, `η` from G2a — plus `hQ`, `hα`).

Exact remaining hypotheses of the discharged recurrence: `hQ` (box
description by arcs) and `hα : alphaMid (F i) (F (i+1)) ≤ A`. These are
the paper's box-system choice and `α ≤ A` hypothesis, now the sole
interface above Stage 2.

## 5. G1 — Fourier tail + main oscillation: **tail proved; assembly modulo two named hypotheses**

Conventions (Sub573/Sub570): finite `H`, probability `p`,
`a γ := spectrumCoeff p γ = fourierCoeff (fun x => (M:ℂ)*(p x:ℂ)) γ`
(line 496; FOURIER's unnormalized `p̂`, `Σ_γ‖aγ‖² = M·P2` by
`sum_norm_sq_spectrumCoeff`, line 536, from canonical `fourier_parseval`).
`psiCoeff p E γ = ‖aγ‖²·aγ/(M·E)` (line 557), `‖psiCoeff‖ = ‖aγ‖³/(ME)`
(line 562). `D := (∑_x p x²)/E`.

| Component | Lean declaration | Line | Status |
|---|---|---|---|
| `‖a γ‖ ≤ 1` | `norm_spectrumCoeff_le_one` | 522 | **proved** (probability, triangle ineq.) |
| tail coefficients `Σ_{‖a‖<τ}‖ψ̂‖ ≤ τD` | `sum_norm_psiCoeff_tail_le` | 591 | **proved** (`τ ≥ 0`, `E > 0`; Parseval) |
| pointwise tail `‖ψ_{S^c} x‖ ≤ τD` | `norm_tailFun_le` | 661 | **proved** (triangle ineq., `‖γx‖=1`) |
| main mass `Σ_{S_τ}‖ψ̂‖ ≤ D` | `sum_norm_psiCoeff_main_le` | 620 | **proved** |
| main oscillation `≤ δD` from phase `δ` | `norm_mainFun_sub_le` | 678 | **proved** |
| product-difference estimate | `norm_prod_sub_le` | 801 | **proved** |
| inversion preserves differences | `norm_zpow_sub_le` | 827 | **proved** |
| `Λ₀`-combination phase bound `‖χx−χy‖ ≤ \|Λ₀\|δ₀` | `norm_char_apply_sub_le_of_rep` | 853 | **proved** |
| `Λ₀` + representation from Sub573 | `exists_Lambda0_rep_of_spectrum` | 883 | **proved** (Sub573 `exists_dissociated_span_and_chang_bound`) |
| main oscillation `≤1/8` from `Λ₀` | `norm_mainFun_sub_le_one_eighth_of_rep` | 922 | **proved** given `hbase`, `hsmall` |
| `hoscerr` assembly `err=3/8` | `abs_sub_le_three_eighths_of_Lambda0_phase` | 938 | **proved modulo `hrep`, `hbase`** (below) |

At `τ = 1/(8D)`: tail `≤1/8` per point (`1/4` per difference) + main
`≤1/8` gives `|ψx−ψy| ≤ 3/8` (FOURIER F-b; `c₀=5/8` then follows from
Sub573 `capacityW_ge_of_oscillation_err`, imported).

**Exact remaining hypotheses** (named, not hidden) of
`abs_sub_le_three_eighths_of_Lambda0_phase`:

- `hrep : ∀ x, ((ψ x : ℝ):ℂ) = ∑ γ, psiCoeff p E γ * γ x` — the
  identification of the abstract coefficients with the Fourier expansion
  of the actual `ψ`. For Sub572's `psiAt` (on `F_t ⊆ H`, via `convAt`/
  `tripleAt`) this needs the convolution-Fourier formulas for
  `convAt`/`tripleAt` and identification of `E` with
  `energy (F t) p` — i.e. part of transfer goal G3
  (`FORMALIZE-RETENTION.md` §5). **Not proved here.**
- `hbase : ∀ x y, ∀ γ ∈ Λ₀, ‖γ x − γ y‖ ≤ δ₀` with
  `hsmall : (|Λ₀|·δ₀)·D ≤ 1/8` — existence of the `Λ₀`-arc box system
  with complex-norm phase `δ₀ ≤ 1/(8·D·|Λ₀|)`. This is the remaining
  box-construction input for G1 (same arc bookkeeping as G2b, now for
  `AddChar H ℂ` values; FOURIER §4.1(b) has the `d_T`-metric version with
  `L ≥ 16πDd`). **Not proved here**; everything downstream of it is.

Note `τ ≥ 0` in the tail theorem is necessary (for `τ < 0` the tail
filter is empty and `τD < 0`).

## 6. Hypothesis classification

**Proved in this file:** G2a (square roots, tuple form); G2b arc
cover/doubling preimages/branch finsets/`2^d` count/disjointness under
`ℓ<1`; G2c interval-lift midpoint identity; G2d maximal independent sets
(generic) + `alphaMid` bound interface; the assembled one-step recurrence
and its `hrec`/`sqrt_branches` wrappers; G1 Parseval-for-spectrum,
`‖a‖≤1`, coefficient and pointwise tail bounds, main mass and
main-oscillation-from-phase bounds, Λ₀ product/zpow phase reduction,
Sub573-`Λ₀` repackaging, and the conditional `err=3/8` assembly.

**Imported from canonical oleans:** Sub573 (`boxFinset`, `boxCard`,
`one_step_boxCard_recurrence_of_branch_data`, `zmodMid` API,
`exists_two_mul_eq_one_zmod_of_odd`,
`exists_dissociated_span_and_chang_bound`); Sub571-W1
(`alphaMid`, `doubleFinset`, `card_le_alphaMid`); Sub570
(`fourierCoeff_measureDensity_apply_general`); `FiniteFourier`
(`fourierCoeff`, `fourier_parseval`); Mathlib `AddCircle`
(`nsmul_eq_zero_iff`, `coe_eq_zero_iff`, `coe_add_period`, …).
Frozen-API survey only (not invoked in proofs): `BohrSet.phase`,
`pairedBohr_windows`, `BohrSet.mixing_windows` — the interval-lift
arguments above subsume what G2b/G2c need from them.

**Assumed interface (explicit):** box description `hQ`;
`alphaMid (F i) (F (i+1)) ≤ A`; for G1: `hrep` (ψ-Fourier identification,
with G3) and `hbase`/`hsmall` (`Λ₀`-box phase bound).

## 7. Compile and axiom evidence

cwd `proofs/analytic`, fresh `lake env lean` per run, reusing
canonical/Mathlib oleans, **no `lake build`**, no canonical file modified:

```
lake env lean …\round6-retention2\RetentionStage2.lean → exit 0, no errors, no warnings (final timed run: 11.8 s, Lean 4.36.0)
```

The file ends with 16 `#print axioms` probes (output in
`compile-axioms.log`); every probed theorem — including the main
discharged recurrence `boxCard_recurrence_of_eta_branches` /
`boxCard_recurrence_of_sqrt_branches` — depends only on
`[propext, Classical.choice, Quot.sound]`.

SHA-256: `RetentionStage2.lean` =
`E0F01E1A37536EA40BB321F09372607AF455F74C2B8DA8000536FED13F6774D7`
(see `SHA256SUMS.txt`).

## 8. Integration proposal (text only, NOT applied)

Canonical module `Sub574RetentionStage2` (name verified unused by grep in
the canonical tree at writing time). Copy `RetentionStage2.lean` →
`proofs/analytic/Erdos787Analytic/Sub574RetentionStage2.lean` unchanged
(namespace `Erdos787Analytic.RetentionStage2` kept). Imports
`Sub573Retention`, `Sub569UyarLocal`, `Sub569UyarWindows`,
`FiniteFourier` — all canonical, no cycle (Stage2 is downstream of
Sub573). Registration would need an import line in
`Erdos787Analytic.lean`, a `verify_all.py` entry, and axiom probes for
`boxCard_recurrence_of_sqrt_branches` and
`abs_sub_le_three_eighths_of_Lambda0_phase`. Do not register on the
strength of this scratch run alone; re-run single-file + probes in-tree.
