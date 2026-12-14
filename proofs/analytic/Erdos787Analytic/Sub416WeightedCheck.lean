import Erdos787Analytic.Sub370WeightedAt
import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub401Endpoint
import Erdos787Analytic.Sub222TripleTau219
import Erdos787Analytic.Sub263SignedMain
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub218SignedMain

/-!
# Sub416 (scratch): `WeightedAt` discharge checklist, ZERO side-condition gaps

Scratch only: `C:\Temp\opencode\sub416_weightedcheck.lean`. No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub416_weightedcheck.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once). No `lake build`.

## Verbatim facts this file is pinned against (read in-tree, not assumed)

* `WeightedAt kf` (`Sub366Bridge.WeightedAt`, Sub366Bridge.lean:122-157):
  `∀ X Y d, ThresholdData kf X Y d → oneThirteenthThreshold (1/1024) kf ≤ |X| →
  ∀ Y0 Xp, Y0⊆Y → (∀y∈Y0, y+y∉Y) → Xp⊆Y0∩X → |Xp+Xp|≤Dd kf·|Xp| →
  (∀a∈Xp, a+a∉Y) → Xp.Nonempty →
  threshold ≤ 691200·C₁²·kf²⁹·|Xp| →
  ∀ N [NeZero N] X'' f, X''⊆Xp → |Xp|/2≤|X''| → IsAddFreimanIso 2 … →
  4·|2•Xp-2•Xp|<N → N≤8·|2•Xp-2•Xp|+1 → N≤8·Dd⁴·|Xp|+1 → Odd N →
  ∀ r, 1≤r→r<kf→ (2τ(r+1))·#good_r ≤ Σ_{good_r} pair_y/|E_y|`
  at `S=X''.image f`, `τ₁=tau1Canon S`, `K=8·exp(363·kf)`.
  The 16 antecedents are exactly the conjunction `ProducedTuple209`
  (Sub209Hp1Prod.lean:598-617), in the same order.
* There is **no `def D219`** anywhere (grep `def D219` empty in
  Sub219/Sub370; `D219` occurs only as the existential witness name in
  prose/`exists_eta_D219`/`exists_D_sumSqB219`/`tailGain217_at_produced219`,
  Sub219ModelSq.lean:803,863,962). Sub219's proved package
  (`tailGain217_at_produced219`, Sub219:962-985): at a produced tuple,
  `∃ η D, 0≤η ∧ η≤1/2 ∧ DissociatedSet D ∧ (‖Ŝψ‖≤α·η outside closure D) ∧
  (‖Ŝψ‖≤α/2 outside closure D) ∧ (SumSqB levels 1≤r<kf) ∧ TailGain217 D`.
  Its only scale inputs are derived inside: `Odd N` from `hprod`,
  `2≤kf` from `hk88_of_threshold215 hprod.1` (Sub215:1032-1069:
  `ThresholdData.hkbig : 115200·C₁²≤kf` ⇒ `(2:ℝ)^88≤kf ∧ 2≤kf`).
  So `2^88` is **not** a `D219` hypothesis; it is the `ThresholdData`
  consequence. `tailGain217_at_produced219` needs no `kf≥2^88` input.
* Sub370 does **not** contain `WeightedAt ⇔ SignedMainInput257(D219) ≡
  TripleTau218(D219)`. What Sub370 (`Sub370WeightedAt`, namespace
  `…Sub370WeightedAt`, defs/theorems numbered 279) proves:
  `weightedAt_of_signedMain279` (`SignedMainAtProduced279 kf → WeightedAt kf`,
  every `kf`, no threshold), `weightedAt_of_signedMainExists279`
  (existential-`D` sharpening), `weightedAt_eventual279` (`W=0`),
  `avgPairWeak231_of_weightedAt279` (converse identification at a produced
  tuple). `SignedMainAtProduced279` (Sub370:127-139) quantifies over
  **produced tuples** and over admissible `D` (Chang tail `≤α/2` +
  `TailGain217`), concluding `SignedMainInput257` (Sub263:87-93:
  `∀r,1≤r→r<kf→ -(¼)ατ(r)#good ≤ Re(errSumPart_{M_D∖0})`).
* `TripleTau218` (Sub218SignedMain:500-505) is for a *given* `S,τ₁,K,D`:
  `∀r≥1, (3/4)ατ(r)#good_r ≤ (|M_D|/N)·Σ Triple_y/|E_y|`. It has **no**
  `kf` bound and **no** produced-tuple quantifier; by itself (arbitrary
  `S,D`) the summed form is not the remaining input and the per-fibre
  strengthening is false for arbitrary subgroups (Sub218:56-62;
  Sub222:46-52, counterexample `R_y=0.375`). The `kf`-bounded form at
  `D219` is `TripleTau219` (Sub222TripleTau219:119-124:
  `∀r,1≤r→r<kf→ (3/4)… ≤ (|M_{D219}|/N)·weightedTriple219`), with
  `mainSet219/weightedTriple219/Part219` defeq wrappers over
  Sub215/216/218 (`mainSet215`, `weightedTriple218`, `part216`).
* Direction proved in-tree: `SignedMain216 ⇒ TripleTau218`
  (Sub218 `tripleTau218_of_signedMain218`; Sub222
  `tripleTau219_of_signedMain216`), and `SignedMainInput257 ⇒ PartLower257`
  (Sub263:117-133, constant `3/4→3/8`). **No** in-tree
  `TripleTau ⇒ SignedMain` (constants/context differ: `TripleTau` is
  `Part216 ≥ (3/4)ατ#good`, `SignedMainInput257` is a bound on
  `Re(main)` alone). So `≡` in the prompt is corrected to the proved
  sufficiency chain used below:
    `TripleTau219(D) --(3/4≥3/8, Sub222 tripleTau219_iff_part219)-->
     PartLower257(D) --(Sub263 avgPairWeak_level_of_partLower257,
     αK≥8 + hDtail + TailGain217)--> AvgPairWeak231
     --(definitional, Sub370 pattern)--> WeightedAt`.
  `αK≥8` is discharged in-tree at every produced tuple
  (`eight_le_alpha_mul_K216` + `density_of_produced215` +
  `hk88_of_threshold215`, copying Sub370:189-208).

## The remaining hypothesis (exactly, no more, no less)

`TripleTauAtProduced416 kf` (below): for **every produced tuple** at `kf`
(the full 16-antecedent `ProducedTuple209`, i.e. every `ThresholdData`
tuple `WeightedAt` quantifies over), **there exists** an admissible `D`
(Chang tail `≤α/2` outside `closure D` and `TailGain217` at `D`) with
`TripleTau219 (kf:=kf) S τ₁ K D`. This matches Sub370's existential-`D`
sharpening form with `TripleTau219` in place of `SignedMainInput257`.
Taking `D` = the `D219` witness of `tailGain217_at_produced219` is
permitted (`tripleTauAtProduced416_of_forall_D219package416` below: the
package hypotheses `hDtail`/`TailGain217` are *proved* for that witness;
only `TripleTau219` at it remains). Quantifying over arbitrary `S⊆ZMod N`
with arbitrary `D` would be a different, unsupported (and per-fibre,
false) statement — see the audit report.

## Threshold `W`

`eventual_weighted416_of_tripletau` takes the hypothesis only for
`kf ≥ 2^88` (nat) and returns `W := 2^88`. (In fact any `W0` works:
`eventual_weighted416_of_tripletau_W0`; and `W=0` would also work by
vacuity below `2^88`, since `ThresholdData` forces `(2:ℝ)^88≤kf` —
not needed here.) No `D219`-specific bound on `kf` exists in-tree.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub222TripleTau219
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub263SignedMain
open Erdos787Analytic.Sub366Bridge
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub416WeightedCheck

set_option maxRecDepth 8192

/-! ## §1. The exact remaining hypothesis, in `D219`/`TripleTau219` form -/

/-- **Remaining TripleTau input at produced tuples (`kf`-bounded,
existential admissible `D`)**: at every produced tuple
(`ProducedTuple209`, the 16 `WeightedAt` antecedents), some `D` with
Chang tail `≤α/2` outside `closure(D)`, `TailGain217` at `D`, and
`TripleTau219` (Sub222: `TripleTau218` restricted to `1≤r<kf`, at `D`)
at `S=X''.image f`, `τ₁=tau1Canon S`, `K=8·exp(363·kf)`.

This is the `Sub370.weightedAt_of_signedMainExists279` shape with
`TripleTau219` replacing `SignedMainInput257`. It is implied by
"TripleTau219 at the specific `D219` of `tailGain217_at_produced219`"
(see `tripleTauAtProduced416_of_forall_D219package416`). -/
def TripleTauAtProduced416 (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∃ D : Finset (AddChar (ZMod N) ℂ),
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) ∧
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D ∧
      TripleTau219 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D

/-- **Unbounded variant**: `TripleTau218` (Sub218, `∀r≥1`, no `kf` bound)
at an admissible `D`, at every produced tuple. Stronger than
`TripleTauAtProduced416` (it forgets the `r<kf` restriction). -/
def TripleTau218AtProduced416 (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∃ D : Finset (AddChar (ZMod N) ℂ),
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) ∧
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D ∧
      TripleTau218 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D

/-- `TripleTau218` (unbounded, Sub218) ⇒ `TripleTau219` (`kf`-bounded,
Sub222): restrict `r<kf`; the wrappers `mainSet219`/`weightedTriple219`
are defeq to `mainSet215`/`weightedTriple218`. -/
theorem tripleTau219_of_tripleTau218_416 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {D : Finset (AddChar (ZMod N) ℂ)}
    (h : TripleTau218 S τ₁ K D) :
    TripleTau219 (kf := kf) S τ₁ K D :=
  fun r hr _ => h r hr

theorem tripleTauAtProduced416_of_tripleTau218AtProduced416 {kf : ℕ}
    (h : TripleTau218AtProduced416 kf) : TripleTauAtProduced416 kf := by
  intro N _ X Y Y0 Xp X'' d f hprod
  obtain ⟨D, hDtail, hTail, hTriple⟩ := h hprod
  exact ⟨D, hDtail, hTail, tripleTau219_of_tripleTau218_416 hTriple⟩

/-- **`TripleTau219` at the specific `D219` package ⇒
`TripleTauAtProduced416`**: if `TripleTau219` holds at *every* `D`
carrying the `tailGain217_at_produced219` package (the package includes
`hDtail` with `α/2` and `TailGain217`, both *proved* in-tree for the
witness), then the existential form holds. Only `TripleTau219` remains
as a hypothesis; every other package clause is discharged by
`tailGain217_at_produced219` itself. -/
theorem tripleTauAtProduced416_of_forall_D219package416 {kf : ℕ}
    (h : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∀ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)),
        0 ≤ η → η ≤ 1 / 2 → DissociatedSet D →
        (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η) →
        (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
        (∀ r : ℕ, 1 ≤ r → r < kf →
          (∑ ψ ∈ outSet216 D,
              (specB215 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r ψ) ^ 2)
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)
                * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2
                * ((goodPrefixes (X''.image f)
                    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                      (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) ^ 2)
              / (16 * (N : ℝ) ^ 4)) →
        TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D →
        TripleTau219 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D) :
    TripleTauAtProduced416 kf := by
  intro N _ X Y Y0 Xp X'' d f hprod
  obtain ⟨η, D, hηnn, hηle, hDdis, hηout, hDtail, hSumSq, hTail⟩ :=
    tailGain217_at_produced219 hprod
  exact ⟨D, hDtail, hTail,
    h hprod η D hηnn hηle hDdis hηout hDtail hSumSq hTail⟩

/-! ## §2. `TripleTau219(D)` ⇒ `PartLower257(D)` ⇒ `WeightedAt` -/

/-- **`TripleTau219 ⇒ PartLower257`** (constant weakening `3/4 ≥ 3/8`):
via Sub222 `tripleTau219_iff_part219` (`Part219 = part216` by defeq
wrapper), nonnegativity of `α·τ(r)·#good_r`. `Odd N` is the only extra
hypothesis (needed for the `Part` rewrite; at produced tuples it is
`hprod`'s last component). -/
theorem partLower257_of_tripleTau219_416 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {D : Finset (AddChar (ZMod N) ℂ)}
    (hTriple : TripleTau219 (kf := kf) S τ₁ K D) :
    PartLower257 (kf := kf) S τ₁ K D := by
  intro r hr1 hrkf
  have hpart : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ part216 S τ₁ K r D :=
    (tripleTau219_iff_part219 hNodd S τ₁ K D).mp hTriple r hr1 hrkf
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hXnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg hαnn
      (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le) (Nat.cast_nonneg _)
  have hle : (3 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    have e38 : (3 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = (3 / 8) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    have e34 : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = (3 / 4) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    rw [e38, e34]
    exact mul_le_mul_of_nonneg_right (by norm_num) hXnn
  exact le_trans hle hpart

/-- **`TripleTauAtProduced416 kf ⇒ WeightedAt kf`** (every `kf`, no
threshold — mirroring Sub370 `weightedAt_of_signedMainExists279` with
`PartLower257` from `TripleTau219` in place of the signed-main route).
All produced-tuple side conditions are discharged in-tree:
`hk88/hk2` (`hk88_of_threshold215 hprod.1`), `αK≥8`
(`eight_le_alpha_mul_K216`, `density_of_produced215`), `Odd N`
(`hprod.2.…`), `τ₁>0` (`tau1Canon_pos` + density positivity),
`K>0` (positivity). No `kf≥2^88` input is used. -/
theorem weightedAt_of_tripleTauAtProduced416 {kf : ℕ}
    (hInput : TripleTauAtProduced416 kf) :
    WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  obtain ⟨D, hDtail, hTailGain, hTriple⟩ := hInput hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hNodd' : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPartLower := partLower257_of_tripleTau219_416 hNodd' hτpos hKpos hTriple
  have hPart := hPartLower r hr1 hrkf
  exact avgPairWeak_level_of_partLower257 hNodd' hSpos hτpos hKpos hr1 D
    hDtail hαK8 hPart (hTailGain r hr1 hrkf)

/-- **Identification (both directions, at produced tuples)**:
`WeightedAt kf` iff its consequent `AvgPairWeak231` holds at every
produced tuple. Forward is Sub370 `avgPairWeak231_of_weightedAt279`;
backward is definitional (the Sub370 proof pattern). This is the only
`⇔` in the chain: `SignedMainInput257`/`TripleTau219` enter one-way as
sufficient conditions for `AvgPairWeak231`. -/
theorem weightedAt_iff_avgPairWeak416 {kf : ℕ} :
    WeightedAt kf ↔
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        AvgPairWeak231 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) := by
  constructor
  · intro hW _ _ _ _ _ _ _ _ _ hprod
    exact Sub370WeightedAt.avgPairWeak231_of_weightedAt279 hW hprod
  · intro hAvg X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
      hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
    haveI := instN
    have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
        X Y Y0 Xp X'' d f :=
      ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
        hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
    exact hAvg hprod r hr1 hrkf

/-! ## §3. Eventual forms and the endpoint assembly (modulo TripleTau only) -/

/-- **(1) Eventual `WeightedAt` from `TripleTau219(D219)` at all large
`kf`**: hypothesis for `kf ≥ 2^88` (nat) ⇒ `∃ W, ∀ kf ≥ W, WeightedAt kf`
with `W := 2^88` (verbatim threshold; no `D219` bound exists in-tree,
and internally the proof needs no `kf` threshold at all — the `2^88`
comes from `ThresholdData.hkbig` via `hk88_of_threshold215`). -/
theorem eventual_weighted416_of_tripletau
    (hTriple : ∀ kf : ℕ, 2 ^ 88 ≤ kf → TripleTauAtProduced416 kf) :
    ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf :=
  ⟨2 ^ 88, fun kf hkf => weightedAt_of_tripleTauAtProduced416 (hTriple kf hkf)⟩

/-- General-threshold form: hypothesis for `kf ≥ W0` (any `W0`) ⇒
`∃ W, ∀ kf ≥ W, WeightedAt kf` with `W := W0`. -/
theorem eventual_weighted416_of_tripletau_W0 {W0 : ℕ}
    (hTriple : ∀ kf ≥ W0, TripleTauAtProduced416 kf) :
    ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf :=
  ⟨W0, fun kf hkf => weightedAt_of_tripleTauAtProduced416 (hTriple kf hkf)⟩

/-- **(2) Endpoint assembly, modulo exactly the TripleTau input**:
`(∀ kf ≥ W0, TripleTauAtProduced416 kf)` ⇒
`∃ N0, ∀ n ≥ N0, (1/204800)(log n)^{14/13}(loglog n)^{-22/13} ≤ ↑(g787 n) ∧ ≤ ↑(g787Real n)`.
KM is Sub412 `exists_KMInput412` (unconditional,
`∃ C>0, KMInput230le265 C`); the weighted input is §3(1); the endpoint
is Sub401 `g787_and_g787Real_of_KM_and_weighted287`
(`B287` unfolded by `B287_eq287`, which is `rfl`). No other hypothesis. -/
theorem unconditional_except_tripletau416 {W0 : ℕ}
    (hTriple : ∀ kf ≥ W0, TripleTauAtProduced416 kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
        ∧ (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  have hKM : ∃ C : ℝ, 0 < C ∧
      Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C :=
    Sub412KMFinal.exists_KMInput412
  have hW : ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf :=
    eventual_weighted416_of_tripletau_W0 hTriple
  obtain ⟨N0, hN0⟩ :=
    Sub401Endpoint.g787_and_g787Real_of_KM_and_weighted287 hKM hW
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 n hn
  rw [Sub401Endpoint.B287_eq287] at h1 h2
  exact ⟨h1, h2⟩

/-- `2^88`-threshold specialisation of (2). -/
theorem unconditional_except_tripletau416_2pow88
    (hTriple : ∀ kf : ℕ, 2 ^ 88 ≤ kf → TripleTauAtProduced416 kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
        ∧ (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) :=
  unconditional_except_tripletau416 (W0 := 2 ^ 88) hTriple

end Erdos787Analytic.Sub416WeightedCheck

#print axioms Erdos787Analytic.Sub416WeightedCheck.tripleTau219_of_tripleTau218_416
#print axioms Erdos787Analytic.Sub416WeightedCheck.tripleTauAtProduced416_of_tripleTau218AtProduced416
#print axioms Erdos787Analytic.Sub416WeightedCheck.tripleTauAtProduced416_of_forall_D219package416
#print axioms Erdos787Analytic.Sub416WeightedCheck.partLower257_of_tripleTau219_416
#print axioms Erdos787Analytic.Sub416WeightedCheck.weightedAt_of_tripleTauAtProduced416
#print axioms Erdos787Analytic.Sub416WeightedCheck.weightedAt_iff_avgPairWeak416
#print axioms Erdos787Analytic.Sub416WeightedCheck.eventual_weighted416_of_tripletau
#print axioms Erdos787Analytic.Sub416WeightedCheck.eventual_weighted416_of_tripletau_W0
#print axioms Erdos787Analytic.Sub416WeightedCheck.unconditional_except_tripletau416
#print axioms Erdos787Analytic.Sub416WeightedCheck.unconditional_except_tripletau416_2pow88
