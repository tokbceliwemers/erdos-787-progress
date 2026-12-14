import Erdos787Analytic.Sub498Fibreuni
import Erdos787Analytic.Sub274BogolyubovGap
import Erdos787Analytic.Sub505Basis
import Erdos787Analytic.Sub506Gap
import Erdos787Analytic.Sub503Transfer

/-!
# Sub490 scratch: ZMod covering form of `GAPContain485` (route (4): bypass the
# ℤ-lift), `cover489` + assembly modulo `EquidZMod490`

Scratch only: `C:\Temp\opencode\sub490_cover.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub490_cover.lean` (retry once). No `sorry`.
Namespace `Erdos787Analytic.Sub523Cover`.

## Verdict (details in the `.md`)

* `GAPContain485` (Sub498) is a ℤ statement; its `hEquidPiece` field is exactly
  Sub274's `pairCount259 (t + Box) A_{t,p} ≤ R · pairCount259 X'' A_{t,p}`.
  The ℤ-GAP lift of a ZMod GAP does not transfer the cover (diameter /
  wraparound obstruction; the `range ≤ |X-X|` bound needed for a prime-modulus
  embedding is false, cf. `X = {0,N}`), so we bypass `GAPContain485` and prove
  the ZMod-native analogue for `S = X''.image f ⊆ ZMod N` at a produced tuple,
  then transfer to `FibreUniformInt255` by Sub503 (exact, no loss).
* **Cover (unconditional, `cover490` / `cover490_produced`).** `Γ` = the
  `Spec_{1/2}` dissociated basis of Sub505 at `S` (`|Γ| ≤ 8000 log kf + 24000`
  from density `α_S ≥ 1/(17 (Dd kf)^4)`, Sub503 `density17_of_produced486`, and
  `log (Dd kf) ≤ 250 log kf + 700`, Sub252).  `P = gapSet262 0 c L ⊆ Bohr(Γ,ρ)`,
  `ρ = 1/(2(|Γ|+1))`, proper, from Sub506 `bohr_sup_gap486_regular_loss`:
  `#Bohr(Γ,ρ) ≤ (200R²)^R · #P`, `R = |Γ|+1`.  Ruzsa covering in `ZMod N`
  (`ruzsa_covering_card_mul_le_card_add`) with `A := S`, `B := P` gives
  `T ⊆ S`, `S ⊆ T + (P - P)`, `#T · #P ≤ #(S+P) ≤ N` — a cover by translates
  of the *signed* GAP box `P - P` (not of `P`: `#T ≤ N/#P` for `P`-translates
  is false in general, see `.md`).  With `#Bohr ≥ (ρ/10)^{|Γ|} · N`
  (`pow_card_mul_le_card_bohrSet`), `#T ≤ (200R²)^R · (20R)^{|Γ|} = exp(ET490)`
  (the factor is `(10/ρ) = 20R` at this `ρ`, not `4R`).
* **Budget (unconditional at `kf ≥ 10^12`, `cover_budget490`).**
  `dim·log 2 + ET490 ≤ 363·kf` for `dim = |Γ|+1 ≤ 8000 log kf + 24001`,
  by crude bounds (`log kf ≤ √kf/250`, Sub498; `log(200R²) ≤ 38 + 2 log kf`,
  `log(20R) ≤ 20 + log kf`).  Combined with the equidistribution loss
  `R ≤ exp ER` and `dim·log 2 + ET490 + ER ≤ 363·kf + log 8`,
  `lam_le_K260` (Sub274) gives `(#T·2^dim)·R ≤ 8·exp(363·kf)`.
* **Assembly modulo the named equidistribution input.**
  `EquidZMod490` is Sub498's `hEquidPiece` transported to `ZMod N` (pair counts
  `pairCountZ490` in place of `pairCount259`, `pairSet241c S` in place of
  `intPairCount X''`; the two agree on `S = X''.image f` by Sub503, exactly).
  Modulo `EquidZModAtProduced490` (the same statement restricted to cover
  data at produced tuples, with `R ≤ exp ER` and budget), we get
  `∀ V ⊆ S, |V|² ≤ (8·exp(363·kf)) · pairSet241c S V`
  (`fibreUniformZMod_of_cover490`), hence `UniformInt252 X''` (Sub503,
  no loss), hence `FibreUniformInt255 X'' f (8·exp(363·kf))` and
  `CountingInputProd233 kf`.  `EquidZMod490` is **not** proved: cover +
  halving do not imply it (sphere obstruction, Sub521 §3).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub272SandersAudit
open Erdos787Analytic.Sub274BogolyubovGap
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub285Km7
open scoped Pointwise

namespace Erdos787Analytic.Sub523Cover

/-! ## §0. Exact statements quoted -/

/-- **`GAPContain485` quoted** (`Sub498Fibreuni.lean:305-323`), verbatim:
dimension `d`, centres `T ⊆ ℤ`, steps `lo hi`, `pieceOf`, `coord`, `R ET ER`;
properness; `Xp`-cover by `t + Box`; `Xpp`-representation; halving;
`hEquidPiece` in Sub274 form; budgets `#T ≤ exp ET`, `R ≤ exp ER`,
`d·log 2 + ET + ER ≤ 363·kf + log 8`.  ℤ-form (the lift obstruction, §1). -/
theorem gapContain485_spec490 {kf : ℕ} {Xp Xpp : Finset ℤ} :
    Sub498Fibreuni.GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp) ↔
      ∃ (d : ℕ) (T : Finset ℤ) (step lo hi : Fin d → ℤ) (pieceOf : ℤ → ℤ)
          (coord : ℤ → Fin d → ℤ) (R ET ER : ℝ),
        0 ≤ R ∧
        Set.InjOn (gapEval259 step)
          ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)) ∧
        (∀ a ∈ Xp, ∃ t ∈ T, ∃ v ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)),
          a = t + gapEval259 step v) ∧
        (∀ a ∈ Xpp, pieceOf a ∈ T
          ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
          ∧ a = pieceOf a + gapEval259 step (coord a)) ∧
        (Xp.card : ℝ) / 2 ≤ (Xpp.card : ℝ) ∧
        (∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ T, ∀ p : Fin d → ℤ,
          pairCount259 (translateBox260 t (gapBox259 step lo hi))
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
            ≤ R * pairCount259 Xpp
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) ∧
        (T.card : ℝ) ≤ Real.exp ET ∧ R ≤ Real.exp ER ∧
        (d : ℝ) * Real.log 2 + ET + ER ≤ 363 * (kf : ℝ) + Real.log 8 :=
  Iff.rfl

/-- **Sub274 `uniform_of_bohr_cover260` quoted**
(`Sub274BogolyubovGap.lean:293-306`): ℤ representation + properness +
`hEquidPiece` (verbatim form above) ⇒ `UniformInt252 X'' ((#T·2^d)·R)`. -/
theorem uniform_of_bohr_cover260_spec490 {d : ℕ} {step lo hi : Fin d → ℤ}
    {T : Finset ℤ} {pieceOf : ℤ → ℤ} {coord : ℤ → Fin d → ℤ} {X'' : Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (hProper : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)))
    (hrep : ∀ a ∈ X'', pieceOf a ∈ T
      ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = pieceOf a + gapEval259 step (coord a))
    (hEquidPiece : ∀ (A : Finset ℤ), A ⊆ X'' → ∀ t ∈ T, ∀ p : Fin d → ℤ,
      pairCount259 (translateBox260 t (gapBox259 step lo hi))
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
        ≤ R * pairCount259 X''
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) :
    Sub252MainTerm.UniformInt252 X'' (((T.card : ℝ) * (2 ^ d : ℝ)) * R) :=
  Sub274BogolyubovGap.uniform_of_bohr_cover260 hR hProper hrep hEquidPiece

/-- **Sub274 budget `lam_le_K260` quoted** (`:386-404`). -/
theorem lam_le_K260_spec490 {d kf : ℕ} {Tc R ET ER : ℝ}
    (_hTc : 0 ≤ Tc) (hR : 0 ≤ R)
    (hT : Tc ≤ Real.exp ET) (hRE : R ≤ Real.exp ER)
    (hlog : (d : ℝ) * Real.log 2 + ET + ER ≤ 363 * (kf : ℝ) + Real.log 8) :
    (Tc * (2 ^ d : ℝ)) * R ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
  Sub274BogolyubovGap.lam_le_K260 _hTc hR hT hRE hlog

/-- **Sub505 produced-scale basis quoted**
(`exists_basis486_produced_scale486`, `Sub505Basis.lean:491-504`): from
`α_S = |S|/N ≥ 1/(17·Ddval^4)` and `log Ddval ≤ 250·log kfR + 700`, a
dissociated `Γ ⊆ Spec_{1/2}(S)` with `(Γ.card:ℝ) ≤ 8000·log kfR + 24000`. -/
theorem exists_basis486_produced_scale490_spec {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    {Ddval kfR : ℝ} (hkfpos : 0 < kfR) (hDdpos : 0 < Ddval)
    (hdensα : 1 / (17 * Ddval ^ 4) ≤ (S.card : ℝ) / (N : ℝ))
    (hlogDd : Real.log Ddval ≤ 250 * Real.log kfR + 700) :
    ∃ Γ : Finset (AddChar (ZMod N) ℂ),
      DissociatedSet Γ ∧
      Γ ⊆ Sub505Basis.spec486 S ∧
      (∀ χ ∈ Sub505Basis.spec486 S, SignedSum Γ χ) ∧
      (∀ χ ∈ Sub505Basis.spec486 S,
        χ ∈ AddSubgroup.closure (↑Γ : Set (AddChar (ZMod N) ℂ))) ∧
      (∀ χ ∈ Sub505Basis.spec486 S, ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ t : ZMod N,
        t ∈ bohrSet Γ ρ' → ‖χ t - 1‖ ≤ (Γ.card : ℝ) * ρ') ∧
      (Γ.card : ℝ) ≤ 8000 * Real.log kfR + 24000 :=
  Sub505Basis.exists_basis486_produced_scale486 hNodd hSne hkfpos hDdpos hdensα hlogDd

/-- **Sub506 regular-scale GAP quoted**
(`bohr_sup_gap486_regular_loss`, `Sub506Gap.lean:182-190`): proper
`P = gapSet262 0 c L ⊆ Bohr(Γ,ρ)` at `ρ ≥ 1/(2(|Γ|+1))` with
`#Bohr(Γ,ρ) ≤ (200·R²)^R · #P`, `R = |Γ|+1`. -/
theorem bohr_sup_gap486_regular_loss490_spec {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρlb : 1 / (2 * ((Γ.card : ℝ) + 1)) ≤ ρ) :
    ∃ (P : Finset (ZMod N)) (c : Fin (Γ.card + 1) → ZMod N)
      (L : Fin (Γ.card + 1) → ℕ),
      P = gapSet262 0 c L ∧ IsProperGap262 0 c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      ((bohrSet Γ ρ).card : ℝ)
        ≤ (200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1) * (P.card : ℝ) :=
  Sub506Gap.bohr_sup_gap486_regular_loss Γ hρ0 hρ1 hρlb

/-- **Bohr size lower bound quoted** (`pow_card_mul_le_card_bohrSet`,
`BohrSets.lean:244-247`): `#Bohr(Γ,ρ) ≥ (ρ/10)^{|Γ|} · |G|`. -/
theorem pow_card_mul_le_card_bohrSet490_spec {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    ((ρ / 10) ^ Γ.card) * (Fintype.card (ZMod N) : ℝ) ≤
      ((bohrSet Γ ρ).card : ℝ) :=
  pow_card_mul_le_card_bohrSet hρ0 hρ2

/-- **Ruzsa covering quoted** (`ruzsa_covering_card_mul_le_card_add`,
`TuranConflict.lean:20196-20210`): `T ⊆ A`, `A ⊆ T + (B-B)`,
`#T·#B ≤ #(A+B)`.  This is a cover by translates of `B - B`, *not* of `B`. -/
theorem ruzsa_covering490_spec {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (hB : B.Nonempty) :
    ∃ T ⊆ A, A ⊆ T + (B - B) ∧ T.card * B.card ≤ (A + B).card
      ∧ ∀ a ∈ A, ∃ t ∈ T, ∃ d ∈ B - B, a = t + d :=
  Erdos787Analytic.ruzsa_covering_card_mul_le_card_add hB

/-- **Density at produced tuples quoted** (`density17_of_produced486`,
`Sub503Transfer.lean:381-392`): `α250 (X''.image f) ≥ 1/(17·(Dd kf)^4)`. -/
theorem density17_of_produced490_spec {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
        ≤ ((X''.image f).card : ℝ)
      ∧ 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤
        Sub250GapFibre.alpha250 (X''.image f) :=
  Sub503Transfer.density17_of_produced486 hprod

/-- **Log bound for `Dd` quoted** (`log_Dd_le252`, `Sub252MainTerm.lean:303`). -/
theorem log_Dd_le490_spec {kf : ℕ} (hk2 : 2 ≤ kf) :
    Real.log (Sub69MdblBound.Dd kf) ≤ 250 * Real.log (kf : ℝ) + 700 :=
  Sub252MainTerm.log_Dd_le252 hk2

/-- **Sub498 square-root log bound quoted** (`log_le_sqrt_div485`,
`Sub498Fibreuni.lean:408`): `log kf ≤ √kf/250` for `kf ≥ 10^12`. -/
theorem log_le_sqrt_div490_spec {kf : ℕ} (hkf : 10 ^ 12 ≤ kf) :
    Real.log (kf : ℝ) ≤ Real.sqrt (kf : ℝ) / 250 :=
  Sub498Fibreuni.log_le_sqrt_div485 hkf

/-- **Sub503 transfer quoted** (`pair_and_card_transfer486`,
`Sub503Transfer.lean:255-261`): `pairSet241c (X''.image f) (A.image f)
= intPairCount X'' A` and cards agree, for `A ⊆ X''`.  This equality is the
exact sense in which `EquidZMod490` below is `hEquidPiece` transported by `f`. -/
theorem pair_and_card_transfer490_spec {N : ℕ} [NeZero N] {X'' A : Finset ℤ}
    {f : ℤ → ZMod N} (hA : A ⊆ X'')
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    pairSet241c (X''.image f) (A.image f) = Sub252MainTerm.intPairCount X'' A
      ∧ ((A.image f).card : ℝ) = (A.card : ℝ) :=
  Sub503Transfer.pair_and_card_transfer486 hA hf

/-! ## §1. ZMod signed GAP box, pair counts, midpoint lemma -/

/-- Signed GAP evaluation in `ZMod N`: `u ↦ Σ uᵢ • cᵢ`, `u : Fin d → ℤ`. -/
def gapEvalZ490 {N d : ℕ} (c : Fin d → ZMod N) (u : Fin d → ℤ) : ZMod N :=
  ∑ i, u i • c i

/-- Signed coefficient box `∏ᵢ [-(Lᵢ-1), Lᵢ-1]` (the `P - P` box of a proper
one-sided GAP `P = gapSet262 0 c L`). -/
def signedBox490 {d : ℕ} (L : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (-(((L i : ℤ)) - 1)) (((L i : ℤ)) - 1))

/-- The signed GAP box in `ZMod N` (image of the signed coefficient box). -/
def gapBoxZ490 {N d : ℕ} (c : Fin d → ZMod N) (L : Fin d → ℕ) : Finset (ZMod N) :=
  (signedBox490 L).image (gapEvalZ490 c)

/-- Translate of a finset in `ZMod N`. -/
def translateBoxZ490 {N : ℕ} (t : ZMod N) (Q : Finset (ZMod N)) : Finset (ZMod N) :=
  Q.image (fun z => t + z)

/-- Midpoint pair set in `ZMod N` with witnesses in `W`. -/
def pairSetMidZ490 {N : ℕ} (W V : Finset (ZMod N)) : Finset (ZMod N × ZMod N) :=
  (V ×ˢ V).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z))

/-- Midpoint pair count in `ZMod N` (real cast). -/
noncomputable def pairCountZ490 {N : ℕ} (W V : Finset (ZMod N)) : ℝ :=
  ((pairSetMidZ490 W V).card : ℝ)

/-- Parity vector of ZMod GAP coordinates. -/
def parityVecZ490 {N d : ℕ} (coord : ZMod N → Fin d → ℤ) (a : ZMod N) : Fin d → ℤ :=
  fun i => coord a i % 2

theorem mem_signedBox490 {d : ℕ} {L : Fin d → ℕ} {u : Fin d → ℤ} :
    u ∈ signedBox490 L ↔ ∀ i, -(((L i : ℤ)) - 1) ≤ u i ∧ u i ≤ ((L i : ℤ)) - 1 := by
  simp [signedBox490, Fintype.mem_piFinset, Finset.mem_Icc]

theorem gapEvalZ490_add {N d : ℕ} (c : Fin d → ZMod N) (u v : Fin d → ℤ) :
    gapEvalZ490 c (u + v) = gapEvalZ490 c u + gapEvalZ490 c v := by
  unfold gapEvalZ490
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, add_zsmul]

/-- Every element of `P - P` (one-sided GAP `P`) has a signed representation
in the signed box: `x - y` with `x = Σ xᵢ•cᵢ`, `y = Σ yᵢ•cᵢ`, `xᵢ,yᵢ ∈ [0,Lᵢ)`,
gives coefficients `xᵢ - yᵢ ∈ [-(Lᵢ-1), Lᵢ-1]`. -/
theorem exists_signed_rep_of_mem_sub_gap490 {N d : ℕ} [NeZero N]
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {z : ZMod N}
    (hz : z ∈ gapSet262 0 c L - gapSet262 0 c L) :
    ∃ u ∈ signedBox490 L, gapEvalZ490 c u = z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp hz
  obtain ⟨cx, hcx, hcxeq⟩ := mem_gapSet262.mp hx
  obtain ⟨cy, hcy, hcyeq⟩ := mem_gapSet262.mp hy
  have hxeq : gapEval262 c cx = x := by simpa using hcxeq
  have hyeq : gapEval262 c cy = y := by simpa using hcyeq
  refine ⟨fun i => ((cx i : ℤ)) - ((cy i : ℤ)), ?_, ?_⟩
  · rw [mem_signedBox490]
    intro i
    have h1 : ((cx i : ℤ)) < (L i : ℤ) := by exact_mod_cast hcx i
    have h2 : ((cy i : ℤ)) < (L i : ℤ) := by exact_mod_cast hcy i
    constructor <;> omega
  · have hterm : ∀ i, (((cx i : ℤ)) - ((cy i : ℤ))) • c i
        = (cx i) • c i - (cy i) • c i := fun i => by
      rw [sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
    calc gapEvalZ490 c (fun i => ((cx i : ℤ)) - ((cy i : ℤ)))
        = ∑ i, ((cx i) • c i - (cy i) • c i) := by
          unfold gapEvalZ490
          exact Finset.sum_congr rfl (fun i _ => hterm i)
      _ = gapEval262 c cx - gapEval262 c cy := by
          rw [gapEval262, gapEval262, Finset.sum_sub_distrib]
      _ = x - y := by rw [hxeq, hyeq]
      _ = z := hxy

/-- Midpoint lemma in `ZMod N` for a translated signed GAP box: same-parity
pairs in one translate have a midpoint in that translate.  The parity-averaged
coefficients stay in `[-(Lᵢ-1), Lᵢ-1]`; `a + b = z + z` holds in `ZMod N`
(no division by `2` in the group is used). -/
theorem gap_midpoint_mem_translated_boxZ490 {N d : ℕ} [NeZero N]
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {coord : ZMod N → Fin d → ℤ}
    {t : ZMod N} {B : Finset (ZMod N)}
    (hcoord : ∀ a ∈ B, coord a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coord a))
    {a b : ZMod N} (ha : a ∈ B) (hb : b ∈ B)
    (hpar : parityVecZ490 coord a = parityVecZ490 coord b) :
    ∃ z ∈ translateBoxZ490 t (gapBoxZ490 c L), a + b = z + z := by
  classical
  have hboxa : ∀ i, -(((L i : ℤ)) - 1) ≤ coord a i ∧ coord a i ≤ ((L i : ℤ)) - 1 :=
    fun i => mem_signedBox490.mp (hcoord a ha).1 i
  have hboxb : ∀ i, -(((L i : ℤ)) - 1) ≤ coord b i ∧ coord b i ≤ ((L i : ℤ)) - 1 :=
    fun i => mem_signedBox490.mp (hcoord b hb).1 i
  have hex : ∀ i, ∃ z : ℤ, coord a i + coord b i = z + z := by
    intro i
    have hpi : coord a i % 2 = coord b i % 2 := congrFun hpar i
    have hev : Even (coord a i + coord b i) := by
      rw [Int.even_iff]
      have h0a : 0 ≤ coord a i % 2 := Int.emod_nonneg _ (by norm_num)
      have h0b : 0 ≤ coord b i % 2 := Int.emod_nonneg _ (by norm_num)
      have h2a : coord a i % 2 < 2 := Int.emod_lt _ (by norm_num)
      have h2b : coord b i % 2 < 2 := Int.emod_lt _ (by norm_num)
      omega
    obtain ⟨z, hz⟩ := hev
    exact ⟨z, hz⟩
  choose m hm using hex
  have hmbox : m ∈ signedBox490 L := by
    rw [mem_signedBox490]
    intro i
    have hai := hboxa i
    have hbi := hboxb i
    have hmi := hm i
    constructor <;> omega
  have huv : coord a + coord b = m + m := by
    funext i
    rw [Pi.add_apply, Pi.add_apply]
    exact hm i
  refine ⟨t + gapEvalZ490 c m, ?_, ?_⟩
  · unfold translateBoxZ490 gapBoxZ490
    exact Finset.mem_image.mpr ⟨gapEvalZ490 c m,
      Finset.mem_image.mpr ⟨m, hmbox, rfl⟩, rfl⟩
  · calc a + b = (t + gapEvalZ490 c (coord a)) + (t + gapEvalZ490 c (coord b)) := by
          conv_lhs => rw [(hcoord a ha).2, (hcoord b hb).2]
      _ = (t + t) + gapEvalZ490 c (coord a + coord b) := by
          rw [gapEvalZ490_add]; ring
      _ = (t + t) + gapEvalZ490 c (m + m) := by rw [huv]
      _ = (t + gapEvalZ490 c m) + (t + gapEvalZ490 c m) := by
          rw [gapEvalZ490_add]; ring

/-- If every pair of `B` has its midpoint in `W`, then `|B|² ≤ pairCountZ W B`. -/
theorem card_sq_le_pairCountZ_of_all_mid490 {N : ℕ} [NeZero N]
    {W B : Finset (ZMod N)}
    (h : ∀ a ∈ B, ∀ b ∈ B, ∃ z ∈ W, a + b = z + z) :
    ((B.card : ℝ) ^ 2) ≤ pairCountZ490 W B := by
  classical
  have hall : pairSetMidZ490 W B = B ×ˢ B := by
    ext p
    unfold pairSetMidZ490
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hp
      exact hp.1
    · intro hp
      obtain ⟨z, hzW, hz⟩ := h p.1 hp.1 p.2 hp.2
      exact ⟨hp, Finset.mem_image.mpr ⟨z, hzW, hz.symm⟩⟩
  unfold pairCountZ490
  rw [hall, Finset.card_product]
  push_cast
  rw [pow_two]

theorem parityVecZ490_mem490 {N d : ℕ} (coord : ZMod N → Fin d → ℤ) (a : ZMod N) :
    parityVecZ490 coord a ∈
      Fintype.piFinset (fun _ : Fin d => ({0, 1} : Finset ℤ)) := by
  rw [Fintype.mem_piFinset]
  intro i
  have h0 : 0 ≤ coord a i % 2 := Int.emod_nonneg _ (by norm_num)
  have h2 : coord a i % 2 < 2 := Int.emod_lt _ (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  show coord a i % 2 = 0 ∨ coord a i % 2 = 1
  omega

theorem card_parity_classesZ490 (d : ℕ) :
    (Fintype.piFinset (fun _ : Fin d => ({0, 1} : Finset ℤ))).card = 2 ^ d := by
  rw [Fintype.card_piFinset]
  simp [Finset.prod_const, Finset.card_univ]

/-- Per-class bound: a parity-homogeneous piece inside one translated signed
GAP box satisfies `|B|² ≤ pairCountZ (t + Q) B` (loss `1`). -/
theorem card_sq_le_pairCount_translatedZ490 {N d : ℕ} [NeZero N]
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {coord : ZMod N → Fin d → ℤ}
    {t : ZMod N} {B : Finset (ZMod N)}
    (hcoord : ∀ a ∈ B, coord a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coord a))
    (hpar : ∀ a ∈ B, ∀ b ∈ B, parityVecZ490 coord a = parityVecZ490 coord b) :
    (B.card : ℝ) ^ 2 ≤ pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L)) B :=
  card_sq_le_pairCountZ_of_all_mid490 (fun a ha b hb =>
    gap_midpoint_mem_translated_boxZ490 hcoord ha hb (hpar a ha b hb))

/-- Same-class midpoint pair counts over disjoint classes sum to at most the
full pair count (ZMod form of Sub272 `:151-178`). -/
theorem sum_pairSetMidZ490_card_le {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
    {cls : ZMod N → ι} {C : Finset ι} {W A : Finset (ZMod N)} :
    (∑ c ∈ C, (pairSetMidZ490 W (A.filter fun a => cls a = c)).card)
      ≤ (pairSetMidZ490 W A).card := by
  classical
  have hdisj : (C : Set ι).PairwiseDisjoint
      (fun c => pairSetMidZ490 W (A.filter fun a => cls a = c)) := by
    intro c _hc d _hd hcd
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 : cls p.1 = c := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
    have h2 : cls p.1 = d := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1).2
    exact hcd (h1.symm.trans h2)
  have hsub : C.biUnion (fun c => pairSetMidZ490 W (A.filter fun a => cls a = c))
      ⊆ pairSetMidZ490 W A := by
    intro p hp
    obtain ⟨c, _hc, hp'⟩ := Finset.mem_biUnion.mp hp
    have hpA1 := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1).1
    have hpA2 := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpA1, hpA2⟩, (Finset.mem_filter.mp hp').2⟩
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

/-- Cauchy combination in `ZMod N` (ZMod form of Sub272 `card_sq_le_classes259`):
per-class `|A_c|² ≤ L · (same-class pairs with witnesses in W)` gives
`|A|² ≤ (#classes · L) · pairCountZ W A`. -/
theorem card_sq_le_classesZ490 {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
    {cls : ZMod N → ι} {C : Finset ι} {W A : Finset (ZMod N)} {L : ℝ} (hL : 0 ≤ L)
    (hmaps : ∀ a ∈ A, cls a ∈ C)
    (hclass : ∀ c ∈ C,
      ((A.filter fun a => cls a = c).card : ℝ) ^ 2
        ≤ L * ((pairSetMidZ490 W (A.filter fun a => cls a = c)).card : ℝ)) :
    (A.card : ℝ) ^ 2 ≤ ((C.card : ℝ) * L) * pairCountZ490 W A := by
  classical
  have hsumNat := sum_pairSetMidZ490_card_le (cls := cls) (C := C) (W := W) (A := A)
  have hsumReal : (∑ c ∈ C,
        ((pairSetMidZ490 W (A.filter fun a => cls a = c)).card : ℝ))
      ≤ pairCountZ490 W A := by
    unfold pairCountZ490
    rw [← Nat.cast_sum]
    exact_mod_cast hsumNat
  have hmapsTo : Set.MapsTo cls (↑A : Set (ZMod N)) (↑C : Set ι) := by
    intro a ha
    exact Finset.mem_coe.mpr (hmaps a (Finset.mem_coe.mp ha))
  have hcardNat : A.card = ∑ c ∈ C, (A.filter fun a => cls a = c).card :=
    Finset.card_eq_sum_card_fiberwise hmapsTo
  have hcardReal : (A.card : ℝ)
      = ∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) := by
    rw [hcardNat]
    push_cast
    rfl
  have hCS := _root_.sq_sum_le_card_mul_sum_sq (s := C)
    (f := fun c => ((A.filter fun a => cls a = c).card : ℝ))
  have hsumSq : (∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) ^ 2)
      ≤ L * (∑ c ∈ C,
          ((pairSetMidZ490 W (A.filter fun a => cls a = c)).card : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => hclass c hc
  calc (A.card : ℝ) ^ 2
      = (∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ)) ^ 2 := by rw [hcardReal]
    _ ≤ (C.card : ℝ)
          * ∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) ^ 2 := hCS
    _ ≤ (C.card : ℝ)
          * (L * (∑ c ∈ C,
              ((pairSetMidZ490 W (A.filter fun a => cls a = c)).card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsumSq (Nat.cast_nonneg _)
    _ = ((C.card : ℝ) * L)
          * (∑ c ∈ C,
              ((pairSetMidZ490 W (A.filter fun a => cls a = c)).card : ℝ)) := by ring
    _ ≤ ((C.card : ℝ) * L) * pairCountZ490 W A :=
        mul_le_mul_of_nonneg_left hsumReal
          (mul_nonneg (Nat.cast_nonneg _) hL)

/-- `pairCountZ490 S V = pairSet241c S V` by definition (`twoS38 S` is the
image of the doubles). -/
theorem pairCountZ490_self490 {N : ℕ} [NeZero N] (S V : Finset (ZMod N)) :
    pairCountZ490 S V = pairSet241c S V :=
  rfl

theorem pairSet241c_nonneg490 {N : ℕ} [NeZero N] (S V : Finset (ZMod N)) :
    0 ≤ pairSet241c S V := by
  unfold pairSet241c
  positivity

/-! ## §2. `EquidZMod490` and the ZMod assembly -/

/-- **Equidistribution input in `ZMod N`** — Sub498's `hEquidPiece`
(`Sub498Fibreuni:317-321`, Sub274 form `:301-305`) transported by `f`:
for every `V ⊆ S`, centre `t ∈ T` and parity vector `p`, the same-class piece
`V_{t,p}` satisfies
`pairCountZ (t + Q) V_{t,p} ≤ R · pairSet241c S V_{t,p}`,
where `Q` is the signed GAP box.  Under `S = X''.image f` and `V = A.image f`
the right side is `intPairCount X'' A` (Sub503, §0), i.e. this is exactly the
ℤ statement with `pairCount259` replaced by its `f`-image.  **Named
hypothesis, not proved** (sphere obstruction). -/
def EquidZMod490 {N : ℕ} [NeZero N] {S T : Finset (ZMod N)} {d : ℕ}
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin d → ℤ} {R : ℝ} : Prop :=
  ∀ (V : Finset (ZMod N)), V ⊆ S → ∀ t ∈ T, ∀ p : Fin d → ℤ,
    pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L))
        (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))
      ≤ R * pairSet241c S
        (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))

/-- **ZMod uniform bound from signed-GAP representation + `EquidZMod490`**
(ZMod form of Sub274 `uniform_of_bohr_cover260`): loss `((#T·2^d)·R)`. -/
theorem uniformZMod_of_cover490 {N : ℕ} [NeZero N] {d : ℕ}
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {T : Finset (ZMod N)}
    {pieceOf : ZMod N → ZMod N} {coordOf : ZMod N → Fin d → ℤ}
    {S : Finset (ZMod N)} {R : ℝ} (hR : 0 ≤ R)
    (hrep : ∀ a ∈ S, pieceOf a ∈ T ∧ coordOf a ∈ signedBox490 L
      ∧ a = pieceOf a + gapEvalZ490 c (coordOf a))
    (hEquid : EquidZMod490 (S := S) (T := T) (c := c) (L := L)
      (pieceOf := pieceOf) (coordOf := coordOf) (R := R)) :
    ∀ V ⊆ S, (V.card : ℝ) ^ 2
      ≤ (((T.card : ℝ) * (2 ^ d : ℝ)) * R) * pairSet241c S V := by
  classical
  intro V hV
  set cls : ZMod N → ZMod N × (Fin d → ℤ) :=
    fun a => (pieceOf a, parityVecZ490 coordOf a) with hclsdef
  set C := T ×ˢ (Fintype.piFinset (fun _ : Fin d => ({0, 1} : Finset ℤ))) with hCdef
  have h := card_sq_le_classesZ490 (cls := cls) (C := C) (W := S) (A := V) (L := R)
    hR
    (by
      intro a ha
      have hra := hrep a (hV ha)
      rw [hCdef, Finset.mem_product]
      exact ⟨hra.1, parityVecZ490_mem490 coordOf a⟩)
    (by
      rintro ⟨t, p⟩ hc
      have hcT : t ∈ T := (Finset.mem_product.mp hc).1
      have hfilterEq : V.filter (fun a => cls a = (t, p))
          = V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p) := by
        apply Finset.filter_congr
        intro a _
        rw [hclsdef]
        simp [Prod.ext_iff]
      have hmid : ((V.filter (fun a => cls a = (t, p))).card : ℝ) ^ 2
          ≤ pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L))
              (V.filter (fun a => cls a = (t, p))) := by
        rw [hfilterEq]
        apply card_sq_le_pairCount_translatedZ490 (t := t)
        · intro a ha
          have ha' := Finset.mem_filter.mp ha
          have hra := hrep a (hV ha'.1)
          have hpa : pieceOf a = t := ha'.2.1
          exact ⟨hra.2.1, by have h := hra.2.2; rw [hpa] at h; exact h⟩
        · intro a ha b hb
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          exact ha'.2.2.trans hb'.2.2.symm
      have heq := hEquid V hV t hcT p
      rw [← hfilterEq] at heq
      have hle := le_trans hmid heq
      rw [← pairCountZ490_self490] at hle
      simpa [pairCountZ490] using hle)
  have hCcard : (C.card : ℝ) = (T.card : ℝ) * (2 ^ d : ℝ) := by
    rw [hCdef, Finset.card_product, card_parity_classesZ490]
    push_cast
    ring
  rw [hCcard, pairCountZ490_self490] at h
  exact h

/-- **ZMod fibre-uniform bound at the budget loss** `8·exp(363·kf)` from
`EquidZMod490` + budgets (`lam_le_K260`). -/
theorem fibreUniformZMod_of_cover490 {N : ℕ} [NeZero N] {kf d : ℕ}
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {T : Finset (ZMod N)}
    {pieceOf : ZMod N → ZMod N} {coordOf : ZMod N → Fin d → ℤ}
    {S : Finset (ZMod N)} {R ET ER : ℝ} (hR : 0 ≤ R)
    (hrep : ∀ a ∈ S, pieceOf a ∈ T ∧ coordOf a ∈ signedBox490 L
      ∧ a = pieceOf a + gapEvalZ490 c (coordOf a))
    (hEquid : EquidZMod490 (S := S) (T := T) (c := c) (L := L)
      (pieceOf := pieceOf) (coordOf := coordOf) (R := R))
    (hTbound : (T.card : ℝ) ≤ Real.exp ET) (hRbound : R ≤ Real.exp ER)
    (hbudget : (d : ℝ) * Real.log 2 + ET + ER
      ≤ 363 * (kf : ℝ) + Real.log 8) :
    ∀ V ⊆ S, (V.card : ℝ) ^ 2
      ≤ (8 * Real.exp (363 * (kf : ℝ))) * pairSet241c S V := by
  intro V hV
  have hU := uniformZMod_of_cover490 hR hrep hEquid V hV
  have hlamK : (((T.card : ℝ) * (2 ^ d : ℝ)) * R)
      ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
    lam_le_K260_spec490 (Nat.cast_nonneg _) hR hTbound hRbound hbudget
  exact le_trans hU
    (mul_le_mul_of_nonneg_right hlamK (pairSet241c_nonneg490 S V))

/-! ## §3. Budget arithmetic at `kf ≥ 10^12` -/

theorem log_two_le_one490 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `log x ≤ n` if `x ≤ 2^n` (numeric constants via powers of two). -/
theorem log_le_of_le_pow2_490 {x : ℝ} {n : ℕ} (hx : 0 < x)
    (h : x ≤ (2 : ℝ) ^ n) : Real.log x ≤ (n : ℝ) := by
  calc Real.log x ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hx h
    _ = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left log_two_le_one490
          (Nat.cast_nonneg n)
        simpa using hmul

/-- Log-cover-budget factor: `ET490 Gc =
(Gc+1)·log(200·(Gc+1)²) + Gc·log(20·(Gc+1))`, so that
`#T ≤ exp(ET490 Gc)` for `Gc = |Γ|` (see `cover490`). -/
noncomputable def ET490 (Gc : ℕ) : ℝ :=
  ((Gc : ℝ) + 1) * Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
    + (Gc : ℝ) * Real.log (20 * ((Gc : ℝ) + 1))

/-- **Cover budget at `kf ≥ 10^12`**: if `(Gc:ℝ) ≤ 8000·log kf + 24000` then
`((Gc+1):ℝ)·log 2 + ET490 Gc ≤ 363·kf`.  Crude bounds: `log kf ≤ √kf/250`
(Sub498), `(log kf)² ≤ kf/62500`, `log kf ≤ kf/250000000`,
`log(Gc+1) ≤ 15 + log kf`, hence `log(200(Gc+1)²) ≤ 38 + 2·log kf` and
`log(20(Gc+1)) ≤ 20 + log kf`; total `≤ 5·kf ≪ 363·kf`. -/
theorem cover_budget490 {kf Gc : ℕ} (hkf12 : 10 ^ 12 ≤ kf)
    (hGc : (Gc : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000) :
    (((Gc + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Gc ≤ 363 * (kf : ℝ) := by
  have hK12 : (10 : ℝ) ^ 12 ≤ (kf : ℝ) := by exact_mod_cast hkf12
  have hKpos : (0 : ℝ) < (kf : ℝ) := by positivity
  have hKnn : (0 : ℝ) ≤ (kf : ℝ) := hKpos.le
  have hLnn : 0 ≤ Real.log (kf : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ kf))
  have hLsqrt : Real.log (kf : ℝ) ≤ Real.sqrt (kf : ℝ) / 250 :=
    log_le_sqrt_div490_spec hkf12
  have hs106 : (1000000 : ℝ) ≤ Real.sqrt (kf : ℝ) := by
    have h1 : Real.sqrt ((10 : ℝ) ^ 12) = 1000000 := by
      rw [show ((10 : ℝ) ^ 12) = (1000000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt ((10 : ℝ) ^ 12) ≤ Real.sqrt (kf : ℝ) :=
      Real.sqrt_le_sqrt hK12
    rwa [h1] at h2
  have hss : Real.sqrt (kf : ℝ) * Real.sqrt (kf : ℝ) = (kf : ℝ) :=
    Real.mul_self_sqrt hKnn
  have hsK : (1000000 : ℝ) * Real.sqrt (kf : ℝ) ≤ (kf : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hs106 (Real.sqrt_nonneg (kf : ℝ))
    rwa [hss] at h
  have hs_le : Real.sqrt (kf : ℝ) ≤ (kf : ℝ) / 1000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    linarith [hsK]
  have hLsmall : Real.log (kf : ℝ) ≤ (kf : ℝ) / 250000000 := by
    linarith [hLsqrt, hs_le]
  have hLsq : (Real.log (kf : ℝ)) ^ 2 ≤ (kf : ℝ) / 62500 := by
    have h := pow_le_pow_left₀ hLnn hLsqrt 2
    have heq : (Real.sqrt (kf : ℝ) / 250) ^ 2 = (kf : ℝ) / 62500 := by
      rw [div_pow, Real.sq_sqrt hKnn]
      norm_num
    rwa [heq] at h
  -- Log bounds for `Gc + 1`.
  have hGnn : (0 : ℝ) ≤ (Gc : ℝ) := Nat.cast_nonneg _
  have hRpos : (0 : ℝ) < (Gc : ℝ) + 1 := by linarith
  have hRle : (Gc : ℝ) + 1 ≤ 24001 * (Real.log (kf : ℝ) + 1) := by
    linarith [hGc, hLnn]
  have hlog24001 : Real.log 24001 ≤ 15 := by
    have h := log_le_of_le_pow2_490 (n := 15) (by norm_num)
      (by norm_num : (24001 : ℝ) ≤ (2 : ℝ) ^ 15)
    simpa using h
  have hlog200 : Real.log 200 ≤ 8 := by
    have h := log_le_of_le_pow2_490 (n := 8) (by norm_num)
      (by norm_num : (200 : ℝ) ≤ (2 : ℝ) ^ 8)
    simpa using h
  have hlog20 : Real.log 20 ≤ 5 := by
    have h := log_le_of_le_pow2_490 (n := 5) (by norm_num)
      (by norm_num : (20 : ℝ) ≤ (2 : ℝ) ^ 5)
    simpa using h
  have hlogR : Real.log ((Gc : ℝ) + 1) ≤ 15 + Real.log (kf : ℝ) := by
    calc Real.log ((Gc : ℝ) + 1)
        ≤ Real.log (24001 * (Real.log (kf : ℝ) + 1)) :=
          Real.log_le_log hRpos hRle
      _ = Real.log 24001 + Real.log (Real.log (kf : ℝ) + 1) :=
          Real.log_mul (by norm_num) (by positivity : Real.log (kf : ℝ) + 1 ≠ 0)
      _ ≤ 15 + Real.log (kf : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < Real.log (kf : ℝ) + 1 by linarith [hLnn])
          linarith [hlog24001, h1]
  have hlog200R2 : Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
      ≤ 38 + 2 * Real.log (kf : ℝ) := by
    have e : Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
        = Real.log 200 + 2 * Real.log ((Gc : ℝ) + 1) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hRpos.ne'), Real.log_pow]
      push_cast
      ring
    rw [e]
    linarith [hlog200, hlogR]
  have hlog20R : Real.log (20 * ((Gc : ℝ) + 1)) ≤ 20 + Real.log (kf : ℝ) := by
    have e : Real.log (20 * ((Gc : ℝ) + 1))
        = Real.log 20 + Real.log ((Gc : ℝ) + 1) :=
      Real.log_mul (by norm_num) hRpos.ne'
    rw [e]
    linarith [hlog20, hlogR]
  -- `ET490 Gc ≤ (Gc+1)·(58 + 3·log kf) ≤ 24000·(log kf)² + 536003·log kf + 1392058`.
  have hET0 : ET490 Gc ≤ ((Gc : ℝ) + 1) * (58 + 3 * Real.log (kf : ℝ)) := by
    have h1 : ((Gc : ℝ) + 1) * Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
        ≤ ((Gc : ℝ) + 1) * (38 + 2 * Real.log (kf : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog200R2 (by positivity)
    have h2 : (Gc : ℝ) * Real.log (20 * ((Gc : ℝ) + 1))
        ≤ ((Gc : ℝ) + 1) * (20 + Real.log (kf : ℝ)) := by
      calc (Gc : ℝ) * Real.log (20 * ((Gc : ℝ) + 1))
          ≤ (Gc : ℝ) * (20 + Real.log (kf : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog20R hGnn
        _ ≤ ((Gc : ℝ) + 1) * (20 + Real.log (kf : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith [hLnn])
    unfold ET490
    calc ((Gc : ℝ) + 1) * Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
          + (Gc : ℝ) * Real.log (20 * ((Gc : ℝ) + 1))
        ≤ ((Gc : ℝ) + 1) * (38 + 2 * Real.log (kf : ℝ))
          + ((Gc : ℝ) + 1) * (20 + Real.log (kf : ℝ)) := add_le_add h1 h2
      _ = ((Gc : ℝ) + 1) * (58 + 3 * Real.log (kf : ℝ)) := by ring
  have hET1 : ET490 Gc
      ≤ 24000 * (Real.log (kf : ℝ)) ^ 2 + 536003 * Real.log (kf : ℝ) + 1392058 := by
    have hle : ((Gc : ℝ) + 1) * (58 + 3 * Real.log (kf : ℝ))
        ≤ (8000 * Real.log (kf : ℝ) + 24001) * (58 + 3 * Real.log (kf : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [hGc]) (by linarith [hLnn])
    have heq : (8000 * Real.log (kf : ℝ) + 24001) * (58 + 3 * Real.log (kf : ℝ))
        = 24000 * (Real.log (kf : ℝ)) ^ 2 + 536003 * Real.log (kf : ℝ) + 1392058 := by
      ring
    rw [heq] at hle
    exact le_trans hET0 hle
  -- Assemble: each piece `≤ kf`, total `≤ 5·kf`.
  have hcast : (((Gc + 1 : ℕ)) : ℝ) = (Gc : ℝ) + 1 := by push_cast; ring
  have hdimlog : (((Gc + 1 : ℕ)) : ℝ) * Real.log 2 ≤ (Gc : ℝ) + 1 := by
    rw [hcast]
    calc ((Gc : ℝ) + 1) * Real.log 2 ≤ ((Gc : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left log_two_le_one490 (by linarith)
      _ = (Gc : ℝ) + 1 := mul_one _
  have h24000L2 : 24000 * (Real.log (kf : ℝ)) ^ 2 ≤ (kf : ℝ) := by
    linarith [hLsq, hKnn]
  have hLterm : 536003 * Real.log (kf : ℝ) ≤ (kf : ℝ) := by
    linarith [hLsmall, hKnn]
  have hconst : (1392058 : ℝ) ≤ (kf : ℝ) := by
    have h12 : ((10 : ℝ) ^ 12) = 1000000000000 := by norm_num
    linarith [hK12]
  have h24000le : (24000 : ℝ) ≤ (kf : ℝ) := by
    have h12 : ((10 : ℝ) ^ 12) = 1000000000000 := by norm_num
    linarith [hK12]
  rw [hcast] at hdimlog ⊢
  linarith [hdimlog, hGc, hET1, h24000L2, hLterm, hconst, h24000le, hKnn, hLnn]

/-! ## §4. Cover data and `cover490` (unconditional) -/

/-- **Cover datum in `ZMod N`** (the conclusions of `cover490`, bundled):
`Γ` = Sub505 basis of `S`; `ρ = 1/(2(|Γ|+1))`; proper
`P = gapSet262 0 c L ⊆ Bohr(Γ,ρ)` from Sub506 with the relative size bound;
`T ⊆ S` covering `S` by translates of the signed box `P - P` (representation
`pieceOf`/`coordOf`); `#T ≤ exp(ET490 |Γ|)`; `#T·#P ≤ N`; and the budget
`(|Γ|+1)·log 2 + ET490 |Γ| ≤ 363·kf` at `kf ≥ 10^12`. -/
def CoverDatum490 {kf : ℕ} {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) (P : Finset (ZMod N))
    (c : Fin (Γ.card + 1) → ZMod N) (L : Fin (Γ.card + 1) → ℕ)
    (T : Finset (ZMod N)) (pieceOf : ZMod N → ZMod N)
    (coordOf : ZMod N → Fin (Γ.card + 1) → ℤ) : Prop :=
  ρ = 1 / (2 * ((Γ.card : ℝ) + 1)) ∧
  DissociatedSet Γ ∧ Γ ⊆ Sub505Basis.spec486 S ∧
  (Γ.card : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000 ∧
  P = gapSet262 0 c L ∧ IsProperGap262 0 c L ∧ P ⊆ bohrSet Γ ρ ∧
  (∀ i, 0 < L i) ∧
  ((bohrSet Γ ρ).card : ℝ)
    ≤ (200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1) * (P.card : ℝ) ∧
  T ⊆ S ∧
  (∀ a ∈ S, pieceOf a ∈ T ∧ coordOf a ∈ signedBox490 L
    ∧ a = pieceOf a + gapEvalZ490 c (coordOf a)) ∧
  (T.card : ℝ) ≤ Real.exp (ET490 Γ.card) ∧
  (T.card : ℝ) * (P.card : ℝ) ≤ (N : ℝ) ∧
  (((Γ.card + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Γ.card ≤ 363 * (kf : ℝ)

/-- **Cover theorem `cover490` (unconditional given density + log bound).**
For `S ⊆ ZMod N` nonempty, `N` odd, `α_S ≥ 1/(17·Ddval^4)`,
`log Ddval ≤ 250·log kf + 700`, `kf ≥ 10^12`: there is a `CoverDatum490`
datum for `S`.  Proof: Sub505 basis `Γ`; Sub506 proper GAP
`P ⊆ Bohr(Γ,ρ)` at `ρ = 1/(2(|Γ|+1))`; Ruzsa covering of `S` by translates
of `P - P` with `#T·#P ≤ N`; `#T ≤ (200R²)^R·(20R)^{|Γ|} = exp(ET490)`
via `#Bohr ≥ (ρ/10)^{|Γ|}·N`; budget by `cover_budget490`.  Note: no
Bogolyubov containment `Bohr ⊆ 2S-2S` is used or asserted. -/
theorem cover490 {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)}
    (hSne : S.Nonempty) {kf : ℕ} (hkf12 : 10 ^ 12 ≤ kf) {Ddval : ℝ}
    (hDdpos : 0 < Ddval)
    (hdens : 1 / (17 * Ddval ^ 4) ≤ (S.card : ℝ) / (N : ℝ))
    (hlogDd : Real.log Ddval ≤ 250 * Real.log (kf : ℝ) + 700) :
    ∃ (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) (P : Finset (ZMod N))
      (c : Fin (Γ.card + 1) → ZMod N) (L : Fin (Γ.card + 1) → ℕ)
      (T : Finset (ZMod N)) (pieceOf : ZMod N → ZMod N)
      (coordOf : ZMod N → Fin (Γ.card + 1) → ℤ),
      CoverDatum490 (kf := kf) (S := S) Γ ρ P c L T pieceOf coordOf := by
  classical
  have hkfpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  obtain ⟨Γ, hΓdis, hΓsub, -, -, -, hΓcard⟩ :=
    exists_basis486_produced_scale490_spec hNodd hSne hkfpos hDdpos hdens hlogDd
  -- Radius `ρ = 1/(2(|Γ|+1))` and Sub506 GAP.
  have hRpos : (0 : ℝ) < (Γ.card : ℝ) + 1 := by positivity
  have hρ0 : (0 : ℝ) ≤ 1 / (2 * ((Γ.card : ℝ) + 1)) := by positivity
  have hρ1 : 1 / (2 * ((Γ.card : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * ((Γ.card : ℝ) + 1))]
    have h1 : (1 : ℝ) ≤ (Γ.card : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) Γ.card
      linarith
    linarith
  obtain ⟨P, c, L, hPeq, hproper, hPsub, hLpos, hBohrP⟩ :=
    bohr_sup_gap486_regular_loss490_spec Γ hρ0 hρ1 le_rfl
  have hPne : P.Nonempty := by
    refine ⟨0, ?_⟩
    rw [hPeq]
    exact mem_gapSet262.mpr ⟨0, fun i => hLpos i, by simp [gapEval262]⟩
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hPne.card_pos
  -- Ruzsa covering of `S` by translates of `P - P`.
  obtain ⟨T, hTS, _hcov, hmul, hpt⟩ := ruzsa_covering490_spec (A := S) (B := P) hPne
  have hTN : (T.card : ℝ) * (P.card : ℝ) ≤ (N : ℝ) := by
    have h1 : (T.card : ℝ) * (P.card : ℝ) ≤ ((S + P).card : ℝ) := by
      exact_mod_cast hmul
    have h2 : ((S + P).card : ℝ) ≤ (N : ℝ) := by
      have hle := Finset.card_le_univ (S + P)
      rw [ZMod.card N] at hle
      exact_mod_cast hle
    exact le_trans h1 h2
  -- Representation by signed coordinates (choice).
  have hex : ∀ a : ZMod N, ∃ t : ZMod N, ∃ u : Fin (Γ.card + 1) → ℤ,
      a ∈ S → t ∈ T ∧ u ∈ signedBox490 L ∧ a = t + gapEvalZ490 c u := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨t, htT, d, hd, had⟩ := hpt a ha
      rw [hPeq] at hd
      obtain ⟨u, hu, hdu⟩ := exists_signed_rep_of_mem_sub_gap490 hd
      exact ⟨t, u, fun _ => ⟨htT, hu, by rw [had, ← hdu]⟩⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose pieceOf coordOf hrep using hex
  -- Size of `T`: `#T·#P ≤ N`, `#Bohr ≥ (ρ/10)^{|Γ|}·N`, `#Bohr ≤ Loss·#P`.
  have hBohrLB : (((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card) * (N : ℝ)
      ≤ ((bohrSet Γ (1 / (2 * ((Γ.card : ℝ) + 1)))).card : ℝ) := by
    have h := pow_card_mul_le_card_bohrSet490_spec (Γ := Γ)
      (ρ := 1 / (2 * ((Γ.card : ℝ) + 1))) hρ0 (le_trans hρ1 (by norm_num))
    rwa [ZMod.card N] at h
  have hbase0 : (0 : ℝ) ≤ ((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card :=
    pow_nonneg (by positivity) _
  have hmul2 : ((((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card)
        * (T.card : ℝ)) * (P.card : ℝ)
      ≤ ((200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1)) * (P.card : ℝ) := by
    calc ((((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card)
          * (T.card : ℝ)) * (P.card : ℝ)
        = (((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card)
          * ((T.card : ℝ) * (P.card : ℝ)) := by ring
      _ ≤ (((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hTN hbase0
      _ ≤ ((bohrSet Γ (1 / (2 * ((Γ.card : ℝ) + 1)))).card : ℝ) := hBohrLB
      _ ≤ ((200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1)) * (P.card : ℝ) := hBohrP
  have hle1 : (((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card)
        * (T.card : ℝ)
      ≤ (200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1) :=
    le_of_mul_le_mul_right hmul2 hPpos
  have hρ10 : ((1 / (2 * ((Γ.card : ℝ) + 1))) / 10)
      = 1 / (20 * ((Γ.card : ℝ) + 1)) := by
    rw [div_div]
    congr 1
    ring
  have hpowpos : (0 : ℝ) < (20 * ((Γ.card : ℝ) + 1)) ^ Γ.card := by positivity
  have hTle : (T.card : ℝ)
      ≤ ((200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1))
        * (20 * ((Γ.card : ℝ) + 1)) ^ Γ.card := by
    have h2 : (T.card : ℝ) / ((20 * ((Γ.card : ℝ) + 1)) ^ Γ.card)
        ≤ (200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1) := by
      have e : (T.card : ℝ) / ((20 * ((Γ.card : ℝ) + 1)) ^ Γ.card)
          = (((1 / (2 * ((Γ.card : ℝ) + 1))) / 10) ^ Γ.card) * (T.card : ℝ) := by
        rw [hρ10, div_eq_mul_inv, ← inv_pow, one_div]
        ring
      rw [e]
      exact hle1
    exact (div_le_iff₀ hpowpos).mp h2
  have hexpET : Real.exp (ET490 Γ.card)
      = ((200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1))
        * (20 * ((Γ.card : ℝ) + 1)) ^ Γ.card := by
    have eET : ET490 Γ.card
        = (((Γ.card + 1 : ℕ)) : ℝ) * Real.log (200 * ((Γ.card : ℝ) + 1) ^ 2)
          + (Γ.card : ℝ) * Real.log (20 * ((Γ.card : ℝ) + 1)) := by
      unfold ET490
      push_cast
      ring
    rw [eET, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity : (0 : ℝ) < 200 * ((Γ.card : ℝ) + 1) ^ 2),
      Real.exp_log (by positivity : (0 : ℝ) < 20 * ((Γ.card : ℝ) + 1))]
  have hTexp : (T.card : ℝ) ≤ Real.exp (ET490 Γ.card) := by
    rw [hexpET]
    exact hTle
  have hbudget : (((Γ.card + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Γ.card
      ≤ 363 * (kf : ℝ) :=
    cover_budget490 hkf12 hΓcard
  exact ⟨Γ, 1 / (2 * ((Γ.card : ℝ) + 1)), P, c, L, T, pieceOf, coordOf,
    rfl, hΓdis, hΓsub, hΓcard, hPeq, hproper, hPsub, hLpos, hBohrP,
    hTS, hrep, hTexp, hTN, hbudget⟩

/-- **Cover at a produced tuple** (`S = X''.image f`): density `17` from
Sub503, `log (Dd kf) ≤ 250·log kf + 700` from Sub252, `Odd N` from the tuple. -/
theorem cover490_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d f) (hkf12 : 10 ^ 12 ≤ kf) :
    ∃ (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) (P : Finset (ZMod N))
      (c : Fin (Γ.card + 1) → ZMod N) (L : Fin (Γ.card + 1) → ℕ)
      (T : Finset (ZMod N)) (pieceOf : ZMod N → ZMod N)
      (coordOf : ZMod N → Fin (Γ.card + 1) → ℤ),
      CoverDatum490 (kf := kf) (S := Xpp.image f) Γ ρ P c L T pieceOf coordOf := by
  have hk1 : 1 ≤ kf := by omega
  have hk2 : 2 ≤ kf := by omega
  have hprod0 := hprod
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNodd⟩ := hprod0
  obtain ⟨hdensMul, hdensAlpha⟩ := density17_of_produced490_spec hprod
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSne : (Xpp.image f).Nonempty := by
    have hpos : (0 : ℝ) < ((Xpp.image f).card : ℝ) := by
      refine lt_of_lt_of_le ?_ hdensMul
      exact mul_pos (div_pos one_pos
        (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNpos
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hdens : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ((Xpp.image f).card : ℝ) / (N : ℝ) := by
    have h := hdensAlpha
    rwa [Sub250GapFibre.alpha250] at h
  exact cover490 hNodd hSne hkf12 hDdpos hdens (log_Dd_le490_spec hk2)

/-! ## §5. Assembly modulo `EquidZMod490` and transfer to `FibreUniformInt255` -/

/-- **Remaining equidistribution input at produced tuples**: for the cover
datum of `cover490_produced` at every produced tuple (`kf ≥ 10^12`), there
are `R ≤ exp ER` with `EquidZMod490` and the log-budget
`dim·log 2 + ET490 + ER ≤ 363·kf + log 8`.  This is Sub498's `hEquidPiece`
transported by `f` to the cover datum (Sub503 pair-count equality); it is
**not** proved here — cover + halving do not imply it (Sub521 §3). -/
def EquidZModAtProduced490 : Prop :=
  ∀ {kf N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f →
    10 ^ 12 ≤ kf →
    ∀ {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
      {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
      {T : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
      {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ},
      CoverDatum490 (kf := kf) (S := Xpp.image f) Γ ρ P c L T pieceOf coordOf →
      ∃ R ER : ℝ, 0 ≤ R ∧ R ≤ Real.exp ER ∧
        (((Γ.card + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Γ.card + ER
          ≤ 363 * (kf : ℝ) + Real.log 8 ∧
        EquidZMod490 (S := Xpp.image f) (T := T) (c := c) (L := L)
          (pieceOf := pieceOf) (coordOf := coordOf) (R := R)

/-- **Fibre uniformity at a produced tuple** from a cover datum +
`EquidZMod490` + budgets: ZMod uniform at `8·exp(363·kf)`
(`fibreUniformZMod_of_cover490`) ⇒ `UniformInt252` (Sub503, exact) ⇒
`FibreUniformInt255` (Sub272). -/
theorem fibreUniformInt_of_cover490 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d f)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {T : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (hcover : CoverDatum490 (kf := kf) (S := Xpp.image f)
      Γ ρ P c L T pieceOf coordOf)
    {R ER : ℝ} (hR : 0 ≤ R) (hRle : R ≤ Real.exp ER)
    (hbudget : (((Γ.card + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Γ.card + ER
      ≤ 363 * (kf : ℝ) + Real.log 8)
    (hEquid : EquidZMod490 (S := Xpp.image f) (T := T) (c := c) (L := L)
      (pieceOf := pieceOf) (coordOf := coordOf) (R := R)) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f
      (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrep, hTexp, _, _⟩ := hcover
  have hUK := fibreUniformZMod_of_cover490 (kf := kf) (d := Γ.card + 1)
    hR hrep hEquid hTexp hRle hbudget
  have hUint : Sub252MainTerm.UniformInt252 Xpp
      (8 * Real.exp (363 * (kf : ℝ))) :=
    Sub503Transfer.uniformIntZ_of_uniformZMod486_produced hprod hUK
  exact Sub272SandersAudit.fibreUniform_of_uniform259 hUint

/-- **Fibre uniformity modulo `EquidZModAtProduced490`** at one produced
tuple (cover supplied by `cover490_produced`). -/
theorem fibreUniformInt_of_cover489_equid490
    (hEquid : EquidZModAtProduced490)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d f) (hkf12 : 10 ^ 12 ≤ kf) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f
      (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨Γ, ρ, P, c, L, T, pieceOf, coordOf, hcover⟩ :=
    cover490_produced hprod hkf12
  obtain ⟨R, ER, hR, hRle, hbudget, heq⟩ := hEquid hprod hkf12 hcover
  exact fibreUniformInt_of_cover490 hprod hcover hR hRle hbudget heq

/-- **Capstone**: `CountingInputProd233 kf` for `kf ≥ 10^12`, modulo
`EquidZModAtProduced490` (via Sub255 `countingInput_of_produced_fibreUniform`
at `K = 8·exp(363·kf)`; the cover and its budget are unconditional). -/
theorem countingInputProd233_of_cover489_equid490
    (hEquid : EquidZModAtProduced490) {kf : ℕ} (hkf12 : 10 ^ 12 ≤ kf) :
    Sub233Assembly.CountingInputProd233 kf :=
  Sub255FibreUniform.countingInput_of_produced_fibreUniform kf
    (fun hprod => fibreUniformInt_of_cover489_equid490 hEquid hprod hkf12)

end Erdos787Analytic.Sub523Cover

#print axioms Erdos787Analytic.Sub523Cover.gapContain485_spec490
#print axioms Erdos787Analytic.Sub523Cover.uniform_of_bohr_cover260_spec490
#print axioms Erdos787Analytic.Sub523Cover.lam_le_K260_spec490
#print axioms Erdos787Analytic.Sub523Cover.exists_basis486_produced_scale490_spec
#print axioms Erdos787Analytic.Sub523Cover.bohr_sup_gap486_regular_loss490_spec
#print axioms Erdos787Analytic.Sub523Cover.pow_card_mul_le_card_bohrSet490_spec
#print axioms Erdos787Analytic.Sub523Cover.ruzsa_covering490_spec
#print axioms Erdos787Analytic.Sub523Cover.density17_of_produced490_spec
#print axioms Erdos787Analytic.Sub523Cover.log_Dd_le490_spec
#print axioms Erdos787Analytic.Sub523Cover.log_le_sqrt_div490_spec
#print axioms Erdos787Analytic.Sub523Cover.pair_and_card_transfer490_spec
#print axioms Erdos787Analytic.Sub523Cover.exists_signed_rep_of_mem_sub_gap490
#print axioms Erdos787Analytic.Sub523Cover.gap_midpoint_mem_translated_boxZ490
#print axioms Erdos787Analytic.Sub523Cover.card_sq_le_classesZ490
#print axioms Erdos787Analytic.Sub523Cover.uniformZMod_of_cover490
#print axioms Erdos787Analytic.Sub523Cover.fibreUniformZMod_of_cover490
#print axioms Erdos787Analytic.Sub523Cover.cover_budget490
#print axioms Erdos787Analytic.Sub523Cover.cover490
#print axioms Erdos787Analytic.Sub523Cover.cover490_produced
#print axioms Erdos787Analytic.Sub523Cover.fibreUniformInt_of_cover490
#print axioms Erdos787Analytic.Sub523Cover.fibreUniformInt_of_cover489_equid490
#print axioms Erdos787Analytic.Sub523Cover.countingInputProd233_of_cover489_equid490
