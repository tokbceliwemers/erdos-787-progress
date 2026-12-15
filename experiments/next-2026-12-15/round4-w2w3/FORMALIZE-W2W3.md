# R4-C — W2/W3 formalization: statement map vs CAPACITY.md

Date: 2026-12-15. Track folder:
`experiments/next-2026-12-15/round4-w2w3/`.
Deliverable candidate module: `W2W3Formalize.lean` (1264 lines,
namespace `Erdos787Analytic.W2W3Formalize`, imports
`Erdos787Analytic.Sub571W1`). **No canonical file was edited**;
integration is proposed in §5 (text only).

Inputs read: canonical `AGENTS.md`;
`phase2-capacity/CAPACITY.md` §§2–3 (W2, W3, Correction C2);
canonical `Sub571W1.lean` (W1, namespace
`Erdos787Analytic.W1Formalize`); round3 `FORMALIZE.md` §3 (W1 lemma
map). W1's `Erdos787Analytic.W1Formalize.w1_bound` is imported and
used as stated there (checked against the canonical source and its
olean, 1,120,080 bytes, built 2026-12-15 08:58).

## 1. Conventions chosen (matching W1)

- Ambient `G` an arbitrary `[AddCommGroup G] [DecidableEq G]`
  (no finiteness, no torsion-free assumption in general; the one
  place needing it is isolated as an explicit hypothesis, §3 below).
- `X Y : Finset G`; probability mass `p : ↥X → ℝ` on the subtype;
  ordered convolution `convAt` imported from W1:
  `convAt p s = ∑ x y : ↥X, if (x:G)+(y:G)=s then p x * p y else 0`.
- `energy X p = ∑ s ∈ sumFinset X, (convAt p s)^2` where
  `sumFinset X = (X ×ˢ X).image (·+·)` (line 35/105). This is the
  ambient sum `∑_{s∈G} (p*p)(s)^2` restricted to its finite support:
  `convAt_eq_zero_of_not_mem` (line ~95) proves the terms outside
  `X+X` vanish, so no `Fintype G` hypothesis is needed.
- `minEnergy X = sInf (energySet X)`,
  `energySet X = {E(p) | p probability on ↥X}` (lines 430/436);
  `capacityW X = (minEnergy X)⁻¹` (line 440). This is CAPACITY's
  `W(F) = 1/min_p E(p)`. Attainment is *not* assumed in the
  definition: it is proved (`exists_minimizer_energy`, line 1115,
  compact simplex + continuity), and at a minimizer
  `energy X p = minEnergy X`
  (`energy_eq_minEnergy_of_minimizer`, line 1128). All W2 bounds are
  proved for every `p` first and transferred through `sInf`
  (`minEnergy_le` line 454, `le_minEnergy`), so no attainment is
  needed for W2 itself.
- Midpoint graph / independence number: W1's `alphaMid X Y`
  (edges between distinct `x x'` iff `x+x' ∈ 2Y`), imported.

## 2. W2 statement map (CAPACITY §2)

| CAPACITY claim | Lean declaration (line) | Statement (abbrev.) | Status |
|---|---|---|---|
| Identity I (§2.1), `E(p)=∑_t A_p(t)²` | `sum_convCross_mul` (151), `energy_eq_quad_sum` (246) | `∑_{s∈X+X} (f*g)(s)(h*k)(s) = ∑_{a+b=c+d} f a g b h c k d` (expanded form) | **proved** |
| (2) `∑p² ≤ √E(p)`, constant 1 (§2.1) | `sq_sum_sq_le_energy` (273), `sum_sq_le_sqrt_energy` (323) | `(∑x, p x^2)^2 ≤ E(p)`, resp. `≤ √(E p)`, for `p ≥ 0` | **proved** |
| §2.2 Cauchy–Schwarz `∑_{y∈Y}(p*p)(2y) ≤ √|Y|√E` | `sum_double_sq_le_energy` (512), `sum_convAt_double_le` (534) | needs doubling-injectivity on `Y` (hypothesis `h2inj`), see §3 | **proved (conditional on `h2inj`)** |
| §2.2 `E(p) ≥ 1/(A²(1+√|Y|)²)` ∀p | `inv_le_energy_of_w1` (550) | `1/(A²(1+√|Y|)²) ≤ E(p)` from `w1_bound` + (2) + CS | **proved** |
| §2.2 `W(X) ≤ A²(1+√|Y|)²` | `capacityW_le_of_alphaMid_le` (583) | `capacityW X ≤ A²(1+√|Y|)²`, `X≠∅`, `0<A`, `alphaMid X Y ≤ A`, `h2inj` | **proved** |
| §2.2 `W ≤ 4A²|Y|` if `Y≠∅` | `capacityW_le_four_mul` (604) | as above + `Y` nonempty | **proved** |
| §2.3 `1 ≤ |X+X| E(p)` ∀p | `one_le_card_sumFinset_mul_energy` (417) | `(1:ℝ) ≤ |X+X| · E(p)` for `∑p=1` (CS on `X+X`, `∑_{X+X}(p*p)=1`) | **proved** |
| §2.3 `W(X) ≤ |X+X|` | `capacityW_le_card_sumFinset` (484) | `X≠∅` | **proved** |
| §2.3 `E(uniform) ≤ 1/|X|` (`r(s)≤|X|`) | `energy_uniformProb_le` (398), `convAt_uniformProb_le` (~365) | per-`s` bound `≤1/|X|` via at-most-one-partner-per-first-coordinate (`sum_indicator_add_le_one`) | **proved** |
| §2.3 `|X| ≤ W(X)` | `card_le_capacityW` (494), bundled `card_le_capacityW_le_card_sumFinset` (503) | `|X| ≤ W(X) ≤ |X+X|` | **proved** |

Proof of (2) in Lean follows CAPACITY's elementary view: the
quadruple expansion of `E(p)` (from `energy_eq_quad_sum`) contains
the injective subfamily `(x,x',x',x)` summing to `(∑p²)²`; the
subfamily bound is `Finset.sum_le_sum_of_subset_of_nonneg` over the
filtered product type (`energy_eq_sum_filter_quad`, line 260).
This avoids formalizing `A_p(t)` and dropping `t≠0` terms.

The W2(b) derivation is exactly CAPACITY §2.2, with squares kept
integral until the last step: `1/A ≤ U+V ≤ √E + √|Y|√E`
(`w1_bound`, `sum_sq_le_sqrt_energy`, `sum_convAt_double_le`),
squared via `pow_le_pow_left₀` and `Real.sq_sqrt`, then divided by
`(1+√|Y|)² > 0` (`div_le_iff₀`). No full-context `nlinarith` is used
anywhere; the only `linarith` calls have explicit hypotheses.

## 3. The doubling-injectivity hypothesis (explicit, necessary)

CAPACITY works in a torsion-free ambient group, where `y ↦ 2y` is
injective, so `∑_{y∈Y} (p*p)(2y)² ≤ E(p)`. For arbitrary abelian
`G` this is **false without injectivity**: e.g. `G = ZMod 2`,
`Y = {0,1}`, `X = {0}`, `p = δ₀` gives `∑_y (p*p)(2y)² = 2 > 1 = E(p)`,
and `∑_y (p*p)(2y) = 2 > √2·√E(p)`. W2(b) is therefore formalized
with the explicit hypothesis

```
h2inj : ∀ a ∈ Y, ∀ b ∈ Y, a + a = b + b → a = b
```

(injectivity of doubling on `Y`; strictly weaker than global
injectivity/torsion-freeness, and exactly what
`Finset.sum_image` needs). All other W2 statements (a), (c) need no
such hypothesis. Note the asymmetry with W1, whose
`∑_{s∈2Y} ≤ ∑_{y∈Y}` direction *helps* without injectivity (round3
§2); here the reverse comparison is needed.

## 4. W3 statement map (CAPACITY §3)

Definitions: `tripleFinset X = F+F-F` (line 627),
`tripleAt p t = ∑_{x+y=z+t} p x p y p z` (line 642; this is
`(p*p*p̃)(t)` since `p̃(t-s)=p(s-t)` and `x+y=s`, `s-t=z` gives
`x+y=z+t`), `psiAt p t = tripleAt p t / E(p)` (line 793).

| CAPACITY claim | Lean declaration (line) | Status |
|---|---|---|
| Gradient (3) `∂E/∂p_t = 4·triple(t)` | summed form `sum_convAt_mul_convCross_eq_sum_triple` (682): `∑_s (p*p)(s)(p*d)(s) = ∑_w d w·triple(w)` — this *is* the directional derivative contracted with `d`, proved from `sum_convCross_mul` by renaming the fourth index | **proved** |
| Perturbation `triple(u) ≤ triple(t)` for `t∈F`, `u∈supp` (§3.2) | `exists_energy_expansion` (822) + `coeff_nonneg_of_nonneg_near_zero` (877) + `tripleAt_le_of_minimizer` (963) | **proved** (see below) |
| Euler `∑ p·triple = E` (§3.2) | `sum_mul_tripleAt_eq_energy` (734) (gradient identity at `d=p`) | **proved** |
| `triple = E` on supp, `≥E` on `F` (§3.2) | `tripleAt_eq_energy_of_pos_of_minimizer` (1154), `energy_le_tripleAt_of_minimizer` (1183) | **proved** |
| `ψ≥0` ambient; `ψ=1` on supp; `ψ≥1` on `F` | `psiAt_nonneg` (796), `psiAt_eq_one_of_pos_of_minimizer` (1195), `one_le_psiAt_of_minimizer` (1207) | **proved** |
| `∑_{ambient} ψ = W(F)` (Correction C2) | `sum_tripleAt_tripleFinset` (744): `∑_{F+F-F} triple = (∑p)³`; `sum_psiAt_tripleFinset_eq_capacityW` (1220); `psiAt_eq_zero_of_not_mem` (1237) | **proved** in support-finset form |
| Minimizer exists (§3 statement) | `exists_minimizer_energy` (1115): simplex compact (closed subset of product of `Icc 0 1`), `E` continuous (finite sums/products of coordinate evaluations), `IsCompact.exists_isMinOn` | **proved** |
| Bundled W3 | `w3_certificate` (1247) | **proved** |

Perturbation extraction (no analysis/KKT): `E(p+εd)` is expanded
*finitely* as `E(p) + ε·(4∑ d·triple) + ε²C₂ + ε³C₃ + ε⁴C₄`
(`exists_energy_expansion`, via `convAt_add_smul` line 802 and
squaring pointwise). For `d = δ_t − δ_u` and `0 ≤ ε ≤ p(u)` the
segment is feasible, so minimality gives
`0 ≤ ε·C₁+ε²C₂+ε³C₃+ε⁴C₄` on `[0, p(u)]`, and
`coeff_nonneg_of_nonneg_near_zero` (explicit
`ε = min(δ/2, min(1/2, (−C₁)/(4M)))` with `M = |C₂|+|C₃|+|C₄|+1`)
concludes `C₁ ≥ 0`, i.e. `triple(u) ≤ triple(t)`. Endpoint cases:
`t = u` is `le_rfl`; `p(t)=0` needs no special case (the feasible
curve `p+ε(δ_t−δ_u)` is valid for every `t∈F`); equality on the
support is perturbation in both directions. Support points exist
from `∑p=1` (`W1Formalize.exists_ne_zero_of_sum_eq_one`).

Ambient sum (C2): `∑ ψ = W` is stated as the sum over
`tripleFinset X = F+F-F`, with `psiAt_eq_zero_of_not_mem` proving
`ψ` vanishes off it — the faithful infinite-`G` form of
"sum over the whole ambient group". (For finite `G` this finset
sum equals the `∑_{t∈G}` sum; that identification is not separately
stated.)

**Not formalized (honest scope):** CAPACITY §3.3 dual sufficiency
(the `c⁴` corollary `E(q) ≥ c⁴E(p)`) and §3.4 (Sidon exact values);
§2.3's monotonicity/translation/dilation invariance consequences.
W3 here is the perturbation certificate of §3.1–3.2 only, as tasked.
No `sorry`/`admit`/`native_decide` anywhere (rg scan clean).

## 5. Compile and axiom evidence

All runs: cwd canonical `proofs/analytic`, fresh `lake env lean`
process per file, reusing canonical/Mathlib oleans (including
`Sub571W1.olean`), **no `lake build`**, no canonical file modified.

```
lake env lean …\round4-w2w3\W2W3Formalize.lean   → exit 0, no errors, no warnings
lake env lean …\round4-w2w3\AxiomCheck.lean      → exit 0
```

Final timed run of the main file: **31.5 s** (single-file, reused
oleans). `AxiomCheck.lean` is a byte copy of `W2W3Formalize.lean`
plus 16 `#print axioms` lines after the namespace. Every probed
theorem — `sum_sq_le_sqrt_energy`, `inv_le_energy_of_w1`,
`capacityW_le_of_alphaMid_le`, `capacityW_le_four_mul`,
`card_le_capacityW_le_card_sumFinset`, `energy_uniformProb_le`,
`one_le_card_sumFinset_mul_energy`,
`sum_convAt_mul_convCross_eq_sum_triple`,
`exists_energy_expansion`, `coeff_nonneg_of_nonneg_near_zero`,
`tripleAt_le_of_minimizer`, `exists_minimizer_energy`,
`psiAt_eq_one_of_pos_of_minimizer`, `one_le_psiAt_of_minimizer`,
`sum_psiAt_tripleFinset_eq_capacityW`, `w3_certificate` — depends
only on `[propext, Classical.choice, Quot.sound]` (full output
reproduced by running the probe; see `EXPERIMENT.md`).

SHA-256:
`W2W3Formalize.lean` =
`2F844D6AF58AE24D3FB706A034D3C6745B0D2A82D3B530009950B33AB1054FEC`;
`AxiomCheck.lean` =
`2D0240B87D805AD9F30CFB074D9CC7D0C040C972FD6E8669A3725FAD41C5A26B`.

## 6. Integration proposal (text only, NOT applied)

Canonical module name `Sub572W2W3` (next free after `Sub571W1`;
grep-verified unused in `proofs/analytic/Erdos787Analytic/`).
Copy `W2W3Formalize.lean` →
`proofs/analytic/Erdos787Analytic/Sub572W2W3.lean` unchanged
(namespace `Erdos787Analytic.W2W3Formalize` kept, mirroring
`Sub571W1`/`W1Formalize`). Its only canonical import is
`Erdos787Analytic.Sub571W1`; no cycle (Sub571W1 does not import it),
no `lakefile` change (`lean_lib` globs the directory).

Registration diffs:

1. `proofs/analytic/Erdos787Analytic.lean`, after line 39
   (`import Erdos787Analytic.Sub571W1`):
   ```
   import Erdos787Analytic.Sub572W2W3
   ```
2. `verify_all.py`, `MATHLIB_LEAN_MODULES`, after line 475:
   ```python
       "analytic/Erdos787Analytic/Sub572W2W3.lean": "Erdos787Analytic.Sub572W2W3",
   ```
3. `verify_all.py`, `LEAN_AXIOM_PROBES`, after the `Sub571W1` block
   (lines 2651–2656):
   ```python
       "analytic/Erdos787Analytic/Sub572W2W3.lean": [
           "Erdos787Analytic.W2W3Formalize.capacityW_le_of_alphaMid_le",
           "Erdos787Analytic.W2W3Formalize.capacityW_le_four_mul",
           "Erdos787Analytic.W2W3Formalize.card_le_capacityW_le_card_sumFinset",
           "Erdos787Analytic.W2W3Formalize.w3_certificate",
       ],
   ```

After copying, re-run single-file `lake env lean` on
`Sub572W2W3.lean` in the canonical tree and the axiom probe before
registering; do not register on the strength of this scratch run
alone.
