import Erdos787Analytic.Sub497Hno
import Erdos787Analytic.Sub484Mass
import Erdos787Analytic.Sub447Scales

/-!
# Sub485 (scratch): `YTransfer253` versus the Sub317 sampler — per-`A`
conversion is exactly the missing equidistribution input; the averaged
`Lp` defect alone does not supply it

Scratch only: `C:\Temp\opencode\sub485_sampler.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub485_sampler.lean` (retry once on olean
errors). No `sorry` / `native_decide`.

## Headlines (details in the `.md`)

* **Verbatim quotes (§0).** `YTransfer253` (`Sub253UniformHno.lean:106-107`):
  `∀ A ⊆ X'', yPairCount253 A Y ≤ L * intPairCount X'' A` — a `∀A`
  statement. `LpSampling267` (`Sub311SsP.lean:375-388`, proved at
  `C0 = C0268 = 4096001` by `Sub317Sampling.lpSampling267_proved268`):
  for every input pair `(A, L)` and a Bohr set with
  `|A + Bohr(Γ₀,ρ)| ≤ K|A|`, some nonempty shift set
  `T ⊆ Bohr(Γ₀,ρ)` of density `≥ exp(-Dexp)|Bohr|` has all tuple shifts
  `t = Σⱼ(bⱼ - aⱼ)`, `aⱼ, bⱼ ∈ T`, with
  `lpAvgPow267 (τ_t(1_A * 1_L) - 1_A * 1_L) p ≤ epsp^p (|A|/|G|)^p (|L|/|G|)`.
  Copies below are `Iff.rfl` specs.
* **Quantifiers (§1).** `∀A` needs no uniform sampler: per-`A` sampler
  sets `T_A`, Bohr sets, and budgets may all depend on `A`
  (`yTransfer485_of_perA`). The obstruction is not uniformity over `A`;
  it is that the per-`A` conversion `Q A T → yPairCount A Y ≤ L·intPair`
  is exactly the missing equidistribution inequality, and the `Lp`
  defect is a statement about `τ_t(1_A * 1_L) - 1_A * 1_L` in `ZMod N`,
  which never sees `Y`.
* **Freiman reduction (§2, proved).** At a produced tuple,
  `intPairCount X'' A = pairSet241c (X''.image f) (A.image f)` (Sub252),
  and `yPairCount A Y + intPairCount X'' A ≤ |A|²`
  (`yPair_add_intPair_le485`, via Sub497 `yPair_not_good484` disjointness):
  the `Y`-pairs counted on the left are *disjoint* from the `2S`-pairs the
  `ZMod N` sampler can see. Hence `UniformInt252 X'' lam` (the `ZMod`
  pair-set lower bound for every `V ⊆ S`) implies
  `YTransfer253 X'' Y (lam - 1)` at produced tuples
  (`yTransfer485_of_uniform485`). The sampler would have to prove that
  uniform pair-set bound — for every subset `V` of `S`, worst-case.
* **Conditional theorem (§3, proved).** Named per-`A` conversion input
  `SamplerConversion485 X'' f C1 epsp` (a genuine `p = 3` `Lp`-defect
  bound for `(A.image f, X''.image f)` *plus* the counting conversion
  `|A|² ≤ (Dd kf)^C1 · intPairCount X'' A + epsp·|A|·N`, the shape a
  Hölder step against `1_{2S}` would give) at the forced choice
  `epsp = (N·(Dd kf)^C1)⁻¹` implies `YTransfer253 X'' Y ((Dd kf)^(C1+1))`
  (`yTransfer485_of_samplerConversion`, error absorbed by the diagonal
  `|A| ≤ intPairCount`), hence eventually `WeightedAt kf` at `C1 = 197`
  (`exists_kf0_weightedAt485`, via Sub497 `weightedAt484_of_yTransfer`).
* **Why Sub317 does not give the conversion (§4).** Its proved Fourier
  content at `p = 2, kk = 1` is the weighted sum
  `Σ_χ ‖rel_A‖²‖rel_L‖²‖χt - 1‖² ≤ epsp²/(|L|/|G|)` (Sub484Mass
  `exists_weighted_sum_le482`, aliased below): weights vanish at
  `χt = 1`, so no coordinate — in particular no triple-convolution
  coefficient `Σ_χ rel_{2S}(-χ)·conj(rel_A)²` governing `pairSet` — is
  controlled (`not_bound_of_zero_weight485`, abstract form;
  `not_relClose_singleton485` from Sub484Mass). Tuple shifts with
  `a = b` have defect exactly `0`
  (`lpAvgPow_eq_zero_of_tuple_eq485`): almost-periodicity of the
  convolution, not equidistribution of `pairSet`, and nothing about `Y`.
  Powers-of-3 (`powers3_spec485`, Sub497/Sub265) show `hno` + diagonal
  alone give no transfer at any loss.
* **Accounting (§5, proved).** Forcing the conversion error
  `epsp·|A|·N ≤ |A|` (via `|A| ≤ intPair`) at loss `(Dd kf)^197` needs
  `epsp ≤ (N (Dd kf)^197)⁻¹` (worst case `|A| = 1` forces
  `epsp ≤ 1/(N·(Dd)^C1)` in the stated shape). At `p = 3, kk = 1` the
  Sub317 budget is then `Dexp ≥ C0268·3·log(2K)·N²(Dd kf)^394 + 1`, so
  `log DexpMin ≥ 394·log(Dd kf) + 2·log N` (`log_DexpMin485_ge`) — twice
  the `198·log(Dd kf)` log-loss budget (`log_DexpMin485_gt_198`), and,
  since `log(Dd kf) ≥ 181·log kf` (`log_Dd_ge485`, from
  `Dd = 2^30·C2^6·(3kf/2)^13`, `C2 ≥ 115200·C1²·kf^28`), also
  `log DexpMin > 24000·H442 kf` for `kf ≥ 6`
  (`log_DexpMin485_gt_24000H`), beyond the Sub471 level budget
  `log Dexp455 ≤ log(C0268·2·log(2K)+1) + 24000·H` at `s ≤ 12000·H`.

## Verdict

**No derivation from Sub317 as it stands.** The per-`A` quantifier shape
is fine, and the conditional chain through `UniformInt`/`YTransfer253`
to `WeightedAt` is complete (§§1–3); but the conversion hypothesis is
precisely the equidistribution content (averaged shifted pair counts
near their main term, equivalently out-of-span relative-Fourier
control) that the `Lp` defect — weighted by `‖χt - 1‖²`, vanishing on
the characters that matter, and blind to `Y` — does not contain
(Sub484Mass §2), and at the forced `epsp` its `log Dexp` cost exceeds
both the `(Dd)^198` log-loss budget and the `24000·H` sampler-level
budget by a factor `≈ 2–3`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub317Sampling
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub499Sampler

set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/- Audit checks: the in-tree statements quoted in the header. -/
#check @Erdos787Analytic.Sub253UniformHno.YTransfer253
#check @Erdos787Analytic.Sub311SsP.LpSampling267
#check @Erdos787Analytic.Sub317Sampling.lpSampling267_proved268
#check @Erdos787Analytic.Sub484Mass.exists_weighted_sum_le482
#check @Erdos787Analytic.Sub484Mass.l2sq_conv482
#check @Erdos787Analytic.Sub497Hno.yPair_add_goodPair_le484
#check @Erdos787Analytic.Sub497Hno.weightedAt484_of_yTransfer
#check @Erdos787Analytic.Sub471Sampler.log_Dexp455_le471_of_level

/-! ## §0. Verbatim quotes -/

/-- **Verbatim copy of `YTransfer253`** (`Sub253UniformHno.lean:106-107`):
`∀ A ⊆ X'', yPairCount253 A Y ≤ L * intPairCount X'' A`. -/
def YTransfer253485 (X'' Y : Finset ℤ) (L : ℝ) : Prop :=
  ∀ A ⊆ X'', Sub253UniformHno.yPairCount253 A Y
    ≤ L * Sub252MainTerm.intPairCount X'' A

/-- The copy is definitionally the in-tree `YTransfer253`. -/
theorem yTransfer253485_iff {X'' Y : Finset ℤ} {L : ℝ} :
    YTransfer253485 X'' Y L ↔ Sub253UniformHno.YTransfer253 X'' Y L :=
  Iff.rfl

/-- **Verbatim copy of `LpSampling267`** (`Sub311SsP.lean:375-388`;
same copy as Sub484Mass `LpSampling267482`). -/
def LpSampling267485 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A L : Finset G}
    (p epsp K C0 Dexp : ℝ) (kk : ℕ) : Prop :=
  (0 : ℝ) < C0 → 1 ≤ K → 2 ≤ p → 0 < epsp → epsp ≤ 1 →
  (bohrSet Γ₀ ρ).Nonempty →
  ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ) →
  C0 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1 ≤ Dexp →
  ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
    Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
    ∀ a b : Fin kk → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
      lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L)
          (x + ∑ j, (b j - a j)) -
        convExp (indFun263 A) (indFun263 L) x) p ≤
        epsp ^ p * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ p) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))

/-- The copy is definitionally the in-tree statement. -/
theorem lpSampling267485_iff {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} {p epsp K C0 Dexp : ℝ} {kk : ℕ} :
    LpSampling267485 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
        p epsp K C0 Dexp kk ↔
      LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
        p epsp K C0 Dexp kk :=
  Iff.rfl

/-- **`LpSampling267` proved** at `C0 = C0268 = 4096001` (Sub317
`lpSampling267_proved268`), restated for the verbatim copy. -/
theorem lpSampling267485_proved {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (p epsp K Dexp : ℝ) (kk : ℕ) :
    LpSampling267485 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      p epsp K C0268 Dexp kk :=
  lpSampling267_proved268 p epsp K Dexp kk

/-! ## §1. Quantifiers: per-`A` samplers suffice logically -/

/-- Per-`A` sampler shape: for every `A ⊆ X''` there is a (possibly
`A`-dependent) shift set `T` with property `Q A T`. No uniformity of
`T`, Bohr set, or budget across `A` is demanded. -/
def PerASampler485 {N : ℕ} (X'' : Finset ℤ)
    (Q : Finset ℤ → Finset (ZMod N) → Prop) : Prop :=
  ∀ A ⊆ X'', ∃ T : Finset (ZMod N), Q A T

/-- **Quantifier aggregation**: if the per-`A` conversion implication
`Q A T → yPairCount A Y ≤ L·intPairCount X'' A` holds for every `A`,
then the `∀A` statement `YTransfer253485` holds from the per-`A`
sampler. The whole content is the per-`A` implication `hQ`; no uniform
sampler set is needed. -/
theorem yTransfer485_of_perA {N : ℕ} {X'' Y : Finset ℤ} {L : ℝ}
    {Q : Finset ℤ → Finset (ZMod N) → Prop}
    (hQ : ∀ A ⊆ X'', ∀ T : Finset (ZMod N), Q A T →
      Sub253UniformHno.yPairCount253 A Y
        ≤ L * Sub252MainTerm.intPairCount X'' A)
    (hper : PerASampler485 X'' Q) :
    YTransfer253485 X'' Y L := by
  intro A hA
  obtain ⟨T, hT⟩ := hper A hA
  exact hQ A hA T hT

/-- Monotonicity of the transfer loss (`intPairCount ≥ 0`). -/
theorem yTransfer485_mono {X'' Y : Finset ℤ} {L L' : ℝ} (hL : L ≤ L')
    (hT : YTransfer253485 X'' Y L) : YTransfer253485 X'' Y L' := by
  intro A hA
  refine le_trans (hT A hA) ?_
  exact mul_le_mul_of_nonneg_right hL
    (Sub253UniformHno.intPairCount253_nonneg _ _)

/-! ## §2. Freiman reduction: uniform pair-set bound ⇒ transfer -/

/-- Shifted pair count in `ZMod N` (what a shifted convolution tested
against `1_{2S}` would count): `#{q ∈ V² : q₁+q₂+t ∈ 2S}`. -/
noncomputable def pairShift485 {N : ℕ} [NeZero N] (S V : Finset (ZMod N))
    (t : ZMod N) : ℝ :=
  ((((V ×ˢ V).filter (fun q => q.1 + q.2 + t
    ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))

theorem pairShift485_zero {N : ℕ} [NeZero N] {S V : Finset (ZMod N)} :
    pairShift485 S V 0 = Sub241cPairstep.pairSet241c S V := by
  simp [pairShift485, Sub241cPairstep.pairSet241c]

/-- **Freiman transfer** (Sub252): `intPairCount X'' A` in `ℤ` equals
`pairSet241c (X''.image f) (A.image f)` in `ZMod N`. -/
theorem intPair_eq_pairSet485 {N : ℕ} [NeZero N] {X'' A : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hA : A ⊆ X'') :
    Sub252MainTerm.intPairCount X'' A
      = Sub241cPairstep.pairSet241c (X''.image f) (A.image f) :=
  (Sub252MainTerm.pairSet_image_eq_intPairCount252 hA hf).symm

/-- The transported good-pair count in `ℤ` (Sub497) equals
`intPairCount X'' A`: Freiman reversibility both ways. -/
theorem goodCard_eq_intPair485 {N : ℕ} [NeZero N] {X'' A : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hA : A ⊆ X'') :
    (((A ×ˢ A).filter (fun p => f p.1 + f p.2
        ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))).card : ℝ)
      = Sub252MainTerm.intPairCount X'' A := by
  classical
  have hfilter : (A ×ˢ A).filter (fun p => f p.1 + f p.2
        ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))
      = (A ×ˢ A).filter (fun p => p.1 + p.2
          ∈ X''.image (fun z => z + z)) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro h
      obtain ⟨hp, hsum⟩ := h
      rw [Finset.mem_product] at hp
      obtain ⟨s, hsS, hseq⟩ := Finset.mem_image.mp hsum
      obtain ⟨z, hzX, hzs⟩ := Finset.mem_image.mp hsS
      have hfeq : f p.1 + f p.2 = f z + f z := by
        rw [← hseq, ← hzs]
      have hzz : p.1 + p.2 = z + z :=
        Sub497Hno.add_eq_of_map_add_eq484 hf (hA hp.1) (hA hp.2) hzX hfeq
      exact ⟨Finset.mem_product.mpr hp,
        Finset.mem_image.mpr ⟨z, hzX, hzz.symm⟩⟩
    · intro h
      obtain ⟨hp, hsum⟩ := h
      rw [Finset.mem_product] at hp
      obtain ⟨z, hzX, hzsum⟩ := Finset.mem_image.mp hsum
      have hfeq : f p.1 + f p.2 = f z + f z :=
        Sub252MainTerm.map_add_eq_of_add_eq252 hf (hA hp.1) (hA hp.2) hzX
          hzsum.symm
      exact ⟨Finset.mem_product.mpr hp,
        Finset.mem_image.mpr ⟨f z, Finset.mem_image.mpr ⟨z, hzX, rfl⟩,
          hfeq.symm⟩⟩
  unfold Sub252MainTerm.intPairCount
  rw [hfilter]

/-- **`Y`-pairs plus `2S`-pairs fit in `|A|²`** (produced tuples):
the distinct `Y`-pairs in `A` are disjoint from the pairs counted by
`intPairCount` (Sub497 `yPair_not_good484` + Freiman transfer). The
`ZMod N` sampler sees only the second summand. -/
theorem yPair_add_intPair_le485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' A : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) (hA : A ⊆ X'') :
    Sub253UniformHno.yPairCount253 A Y
        + Sub252MainTerm.intPairCount X'' A
      ≤ (A.card : ℝ) ^ 2 := by
  have hprod0 := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    _hXpne, _hthrXp, _hXsub, _hhalf, hf, _hNgt, _hNle, _hNbound,
    _hNodd⟩ := hprod
  have h := Sub497Hno.yPair_add_goodPair_le484 hprod0 hA
  rwa [goodCard_eq_intPair485 hf hA] at h

/-- **Uniform pair-set bound ⇒ transfer** (produced tuples):
`UniformInt252 X'' lam` — i.e. `|A|² ≤ lam·pairSet` for every
`A ⊆ X''`, transported to `ZMod N` — implies
`YTransfer253 X'' Y (lam - 1)`, by disjointness:
`yPair ≤ |A|² - intPair ≤ (lam - 1)·intPair`. This is the exact
`ZMod`-visible sufficient statement a sampler would have to prove. -/
theorem yTransfer485_of_uniform485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {lam : ℝ} (hU : Sub252MainTerm.UniformInt252 X'' lam) :
    YTransfer253485 X'' Y (lam - 1) := by
  intro A hA
  have hdisj := yPair_add_intPair_le485 hprod hA
  have hUA := hU A hA
  have heq : (lam - 1) * Sub252MainTerm.intPairCount X'' A
      = lam * Sub252MainTerm.intPairCount X'' A
        - Sub252MainTerm.intPairCount X'' A := by ring
  rw [heq]
  linarith [hdisj, hUA]

/-! ## §3. The conditional: per-`A` sampler conversion ⇒ `WeightedAt` -/

/-- The forced sampler accuracy at produced modulus `N` and loss
`(Dd kf)^C1`. -/
noncomputable def epsp485 (N : ℕ) (Dv : ℝ) (C1 : ℕ) : ℝ :=
  ((N : ℝ) * Dv ^ C1)⁻¹

theorem epsp485_mul_N485 {N : ℕ} (hN : (N : ℝ) ≠ 0) (Dv : ℝ) (C1 : ℕ) :
    epsp485 N Dv C1 * (N : ℝ) = (Dv ^ C1)⁻¹ := by
  rw [epsp485, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hN, mul_one]

/-- **Named sampler-conversion hypothesis** (per produced `A`, at
`p_exp = 3`, accuracy `epsp`): there is a defect `≥ 0` bounded by the
exact `LpSampling267` right-hand side for the pair
`(A.image f, X''.image f)` in `ZMod N`, *and* the counting conversion
`|A|² ≤ (Dd kf)^C1 · intPairCount X'' A + epsp·|A|·N` holds. The second
clause is the shape a Hölder step `|⟨τ_t conv - conv, 1_{2S}⟩| ≤
‖defect‖₃‖1_{2S}‖_{3/2}` plus equidistribution of the averaged shifted
consecutive pair counts would give; it is **assumed**, not proved by
Sub317 (see §4). -/
def SamplerConversion485 {kf N : ℕ} [NeZero N] (X'' : Finset ℤ)
    (f : ℤ → ZMod N) (C1 : ℕ) (epsp : ℝ) : Prop :=
  ∀ A ⊆ X'', ∃ defect : ℝ, 0 ≤ defect ∧
    defect ≤ epsp ^ (3 : ℝ)
      * ((((A.image f).card : ℝ) / (Fintype.card (ZMod N) : ℝ)) ^ (3 : ℝ))
      * (((X''.image f).card : ℝ) / (Fintype.card (ZMod N) : ℝ)) ∧
    (A.card : ℝ) ^ 2 ≤ (Sub69MdblBound.Dd kf) ^ C1
        * Sub252MainTerm.intPairCount X'' A
      + epsp * (A.card : ℝ) * (N : ℝ)

/-- **Conversion ⇒ transfer**: at a produced tuple, the named
per-`A` sampler conversion at `epsp = (N·(Dd kf)^C1)⁻¹` gives
`YTransfer253 X'' Y ((Dd kf)^(C1+1))`. The error
`epsp·|A|·N = |A|/(Dd kf)^C1 ≤ |A| ≤ intPairCount` is absorbed by the
diagonal pairs, doubling the loss once, absorbed by `Dd ≥ 2`. -/
theorem yTransfer485_of_samplerConversion {C1 kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hconv : SamplerConversion485 (kf := kf) X'' f C1
      (epsp485 N (Sub69MdblBound.Dd kf) C1)) :
    YTransfer253485 X'' Y ((Sub69MdblBound.Dd kf) ^ (C1 + 1)) := by
  have hk1 : 1 ≤ kf := hprod.1.1
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one hDd1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hU : Sub252MainTerm.UniformInt252 X''
      (2 * (Sub69MdblBound.Dd kf) ^ C1) := by
    intro A hA
    obtain ⟨_defect, _hdefnn, _hdefbd, hconvA⟩ := hconv A hA
    have herr1 : epsp485 N (Sub69MdblBound.Dd kf) C1 * (A.card : ℝ)
        * (N : ℝ) ≤ (A.card : ℝ) := by
      have he : epsp485 N (Sub69MdblBound.Dd kf) C1 * (A.card : ℝ)
          * (N : ℝ)
          = (A.card : ℝ) * ((Sub69MdblBound.Dd kf) ^ C1)⁻¹ := by
        calc epsp485 N (Sub69MdblBound.Dd kf) C1 * (A.card : ℝ) * (N : ℝ)
            = (A.card : ℝ)
              * (epsp485 N (Sub69MdblBound.Dd kf) C1 * (N : ℝ)) := by ring
          _ = (A.card : ℝ) * ((Sub69MdblBound.Dd kf) ^ C1)⁻¹ := by
              rw [epsp485_mul_N485 hNpos.ne']
      rw [he]
      have hinv : ((Sub69MdblBound.Dd kf) ^ C1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ hDd1)
      calc (A.card : ℝ) * ((Sub69MdblBound.Dd kf) ^ C1)⁻¹
          ≤ (A.card : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
        _ = (A.card : ℝ) := mul_one _
    have herr2 : (A.card : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ C1
        * Sub252MainTerm.intPairCount X'' A :=
      le_trans (Sub253UniformHno.card_le_intPairCount253 hA)
        (le_mul_of_one_le_left
          (Sub253UniformHno.intPairCount253_nonneg _ _)
          (one_le_pow₀ hDd1))
    calc (A.card : ℝ) ^ 2
        ≤ (Sub69MdblBound.Dd kf) ^ C1 * Sub252MainTerm.intPairCount X'' A
          + epsp485 N (Sub69MdblBound.Dd kf) C1 * (A.card : ℝ) * (N : ℝ) :=
          hconvA
      _ ≤ (Sub69MdblBound.Dd kf) ^ C1 * Sub252MainTerm.intPairCount X'' A
          + (Sub69MdblBound.Dd kf) ^ C1
            * Sub252MainTerm.intPairCount X'' A :=
          add_le_add le_rfl (le_trans herr1 herr2)
      _ = (2 * (Sub69MdblBound.Dd kf) ^ C1)
          * Sub252MainTerm.intPairCount X'' A := by ring
  have hT1 := yTransfer485_of_uniform485 hprod hU
  refine yTransfer485_mono ?_ hT1
  have hDd2 : (2 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    le_trans (by norm_num) (Sub253UniformHno.four_le_Dd253 hk1)
  have hpowpos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ C1 :=
    pow_pos hDdpos C1
  calc 2 * (Sub69MdblBound.Dd kf) ^ C1 - 1
      ≤ 2 * (Sub69MdblBound.Dd kf) ^ C1 := by linarith [hpowpos.le]
    _ ≤ Sub69MdblBound.Dd kf * (Sub69MdblBound.Dd kf) ^ C1 :=
        mul_le_mul_of_nonneg_right hDd2 hpowpos.le
    _ = (Sub69MdblBound.Dd kf) ^ (C1 + 1) := (pow_succ' _ _).symm

/-- **Sampler conversion ⇒ `WeightedAt`** (the Sub497 route at
`C1 + 1 + 2 ≤ 200`, no KM hypothesis). -/
theorem weightedAt485_of_samplerConversion {C1 : ℕ} (hC1 : C1 + 1 + 2 ≤ 200)
    {kf : ℕ}
    (hkfBig : (1 : ℝ) * (Sub237HFNum.B237 kf
        + 1 * (Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hconv : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
        X Y Y0 Xp X'' d f →
      SamplerConversion485 (kf := kf) X'' f C1
        (epsp485 N (Sub69MdblBound.Dd kf) C1)) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf :=
  Sub497Hno.weightedAt484_of_yTransfer hC1 hkfBig
    (fun hprod => yTransfer485_of_samplerConversion hprod (hconv hprod))

/-- **Eventual conditional form**: for all large `kf` (budget at
`C = 1` from Sub237), the named per-`A` sampler conversion at
`C1 = 197`, `epsp = (N·(Dd kf)^197)⁻¹`, at every produced tuple implies
`WeightedAt kf`. -/
theorem exists_kf0_weightedAt485 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      (∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
          X Y Y0 Xp X'' d f →
        SamplerConversion485 (kf := kf) X'' f 197
          (epsp485 N (Sub69MdblBound.Dd kf) 197)) →
      Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨kf0, hk0⟩ := Sub237HFNum.exists_kf0_scale237
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨kf0, fun kf hkf hconv => ?_⟩
  exact weightedAt485_of_samplerConversion (by norm_num) (hk0 kf hkf).1 hconv

/-! ## §4. Obstruction: what the proved defect actually controls -/

/-- **Trivial shifts have defect exactly `0`**: tuple shifts with
`b j - a j = 0` for all `j` (e.g. a singleton shift set, `a = b`)
give `τ_t conv - conv = 0`. The `Lp` conclusion is almost-periodicity,
satisfied trivially on the diagonal; it contains no equidistribution
of pair counts and nothing about `Y`. -/
theorem lpAvgPow_eq_zero_of_tuple_eq485 {A L : Finset G} {kk : ℕ}
    {p : ℝ} (hp : p ≠ 0) {a b : Fin kk → G}
    (hab : ∀ j, b j - a j = 0) :
    lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L)
        (x + ∑ j, (b j - a j)) -
      convExp (indFun263 A) (indFun263 L) x) p = 0 := by
  classical
  have hsum : (∑ j, (b j - a j)) = 0 := by simp [hab]
  rw [hsum]
  simp [lpAvgPow267, Real.zero_rpow hp]

/-- **Weighted bound from `LpSampling267` at `p = 2, kk = 1`**
(Sub484Mass `exists_weighted_sum_le482`, aliased): the entire Fourier
content of the proved sampler is
`Σ_χ ‖rel_A‖²‖rel_L‖²‖χ(y-x) - 1‖² ≤ epsp²/(|L|/|G|)` for shifts from
the sampler set. Weights `‖χt - 1‖²` vanish at `χt = 1`. -/
theorem weighted485_spec {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp K Dexp : ℝ} (hK : 1 ≤ K) (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    (hBne : (bohrSet Γ₀ ρ).Nonempty)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    (hbud : C0268 * 2 * (1 : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1 ≤ Dexp) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ x ∈ T, ∀ y ∈ T,
        (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            ‖ψ (y - x) - 1‖ ^ 2) ≤
          epsp ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ)) :=
  Sub484Mass.exists_weighted_sum_le482 hA hL hK he0 he1 hBne hdbl hbud

/-- **Abstract weight obstruction**: a bound on `a₀·0 + a₁·1` does not
bound `a₀`. Formally: the implication (nonnegative `a`, weighted sum
`≤ 1` ⟹ `a₀ ≤ 1`) is false, with counterexample `a = (2, 0)`. This is
the logical shape of `‖χt - 1‖²`-weighted Parseval control versus the
unweighted triple-convolution coefficients governing `pairSet`. -/
theorem not_bound_of_zero_weight485 :
    ¬ ∀ a : Fin 2 → ℝ, (∀ i, 0 ≤ a i) → a 0 * 0 + a 1 * 1 ≤ 1 → a 0 ≤ 1 := by
  intro h
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have h2 := h (fun i => if i = 0 then 2 else 0)
    (by intro i; by_cases hi : i = 0 <;> simp [hi])
    (by simp [h01])
  have h21 : (2 : ℝ) ≤ 1 := by simpa using h2
  norm_num at h21

/-- **Singleton obstruction** (Sub484Mass
`not_relClose_singleton482`, aliased): `{0}`, allowed as a shift set at
`Dexp ≥ log|Bohr|`, has `rel_{{0}} ≡ 1`, so out-of-span
rel-closeness at any `θ < 1` fails whenever an out-of-span character
exists. Density of a sampler set alone gives no out-of-span `θ` —
the missing half of the conversion in §3. -/
theorem not_relClose_singleton485_spec {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ θ : ℝ}
    (hout : ∃ χ : AddChar G ℂ, χ ∉ spanChars268 γ) (hθ : θ < 1) :
    ¬ Sub484Mass.SamplerRelClose482 γ ρ ({0} : Finset G) θ :=
  Sub484Mass.not_relClose_singleton482 hout hθ

/-- **Powers-of-3 obstruction** (Sub497 `powers3_obstruction484` =
Sub265 repackaged, aliased): for every loss `L` there is `n` with
`hno` at `kf = 2` and diagonal avoidance but `¬YTransfer253` at loss
`L`. (`hno` + diagonal alone cannot give any transfer; the model
violates doubling, so it does not disprove the produced statement —
it shows the sampler must use produced `ZMod` structure, i.e. exactly
the uniform pair-set bound of §2.) -/
theorem powers3_spec485 (L : ℝ) :
    ∃ n : ℕ, ¬ Sub253UniformHno.YTransfer253
        (Sub265YTransferBlocks.A257 n) (Sub265YTransferBlocks.Y257 n) L
      ∧ (∀ K ⊆ Sub265YTransferBlocks.A257 n, K.card = 2 →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b
            ∧ a + b ∈ Sub265YTransferBlocks.Y257 n)
      ∧ (∀ a ∈ Sub265YTransferBlocks.A257 n,
          a + a ∉ Sub265YTransferBlocks.Y257 n) :=
  Sub497Hno.powers3_obstruction484 L

/-! ## §5. `epsp`/`Dexp` accounting against the `(Dd)^198` loss -/

theorem epsp485_pos485 {N : ℕ} (hN : 0 < N) {Dv : ℝ} (hD : 0 < Dv)
    (C1 : ℕ) : 0 < epsp485 N Dv C1 := by
  rw [epsp485]
  positivity

theorem epsp485_le_one485 {N : ℕ} (hN : 1 ≤ N) {Dv : ℝ} (hD : 1 ≤ Dv)
    (C1 : ℕ) : epsp485 N Dv C1 ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp1 : (1 : ℝ) ≤ Dv ^ C1 := one_le_pow₀ hD
  have hle : (1 : ℝ) ≤ (N : ℝ) * Dv ^ C1 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (N : ℝ) * Dv ^ C1 :=
          mul_le_mul hN1 hp1 zero_le_one (le_trans zero_le_one hN1)
  rw [epsp485]
  exact inv_le_one_of_one_le₀ hle

/-- Minimal Sub317 density budget at `p_exp = 3`, `kk = 1`,
`C0 = C0268`, accuracy `epsp485 N Dv C1`:
`DexpMin = C0268·3·log(2K)/epsp² + 1` with
`epsp = (N·Dv^C1)⁻¹`. -/
noncomputable def DexpMin485 (N : ℕ) (Dv K : ℝ) (C1 : ℕ) : ℝ :=
  C0268 * 3 * (1 : ℝ) ^ 2 * Real.log (2 * K) / (epsp485 N Dv C1) ^ 2 + 1

theorem log_two_ge_half485 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
    rw [he]
    exact le_trans Real.exp_one_lt_d9.le (by norm_num)
  by_contra hgt
  push_neg at hgt
  have hpos := Real.exp_pos (1 / 2 : ℝ)
  have hprod := mul_pos (sub_pos.mpr hgt)
    (show (0 : ℝ) < Real.exp (1 / 2) + 2 by linarith [hpos])
  nlinarith [hsq, hprod]

/-- **`log DexpMin` lower bound**: with `epsp = (N·Dv^C1)⁻¹`,
`log DexpMin485 N Dv K C1 ≥ 2·C1·log Dv + 2·log N` (for `N ≥ 1`,
`Dv ≥ 1`, `K ≥ 1`; the factor `C0268·3·log(2K) ≥ 1`). -/
theorem log_DexpMin485_ge {N : ℕ} (hN : 1 ≤ N) {Dv K : ℝ}
    (hDv : 1 ≤ Dv) (hK : 1 ≤ K) (C1 : ℕ) :
    2 * (C1 : ℝ) * Real.log Dv + 2 * Real.log (N : ℝ)
      ≤ Real.log (DexpMin485 N Dv K C1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hDpos : (0 : ℝ) < Dv := lt_of_lt_of_le zero_lt_one hDv
  have hpowpos : (0 : ℝ) < Dv ^ C1 := pow_pos hDpos C1
  have hlog2K : (1 : ℝ) / 2 ≤ Real.log (2 * K) :=
    le_trans log_two_ge_half485
      (Real.log_le_log (by norm_num) (by linarith [hK]))
  have hF1 : (1 : ℝ) ≤ C0268 * 3 * Real.log (2 * K) := by
    have hC : C0268 = 4096001 := rfl
    rw [hC]
    calc (1 : ℝ) ≤ 4096001 * 3 * (1 / 2) := by norm_num
      _ ≤ 4096001 * 3 * Real.log (2 * K) :=
          mul_le_mul_of_nonneg_left hlog2K (by norm_num)
  have hterm : C0268 * 3 * (1 : ℝ) ^ 2 * Real.log (2 * K)
        / (epsp485 N Dv C1) ^ 2
      = (C0268 * 3 * Real.log (2 * K)) * ((N : ℝ) * Dv ^ C1) ^ 2 := by
    rw [epsp485]
    field_simp [hNpos.ne', hpowpos.ne']
  have hge : (N : ℝ) ^ 2 * Dv ^ (2 * C1) ≤ DexpMin485 N Dv K C1 := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) ^ 2 * Dv ^ (2 * C1) := by positivity
    have h1 : (N : ℝ) ^ 2 * Dv ^ (2 * C1)
        ≤ (C0268 * 3 * Real.log (2 * K)) * ((N : ℝ) * Dv ^ C1) ^ 2 := by
      calc (N : ℝ) ^ 2 * Dv ^ (2 * C1)
          = 1 * ((N : ℝ) ^ 2 * Dv ^ (2 * C1)) := by ring
        _ ≤ (C0268 * 3 * Real.log (2 * K))
            * ((N : ℝ) ^ 2 * Dv ^ (2 * C1)) :=
            mul_le_mul_of_nonneg_right hF1 hnn
        _ = (C0268 * 3 * Real.log (2 * K)) * ((N : ℝ) * Dv ^ C1) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            congr 2
            ring
    have h2 : (C0268 * 3 * Real.log (2 * K)) * ((N : ℝ) * Dv ^ C1) ^ 2
        ≤ DexpMin485 N Dv K C1 := by
      unfold DexpMin485
      rw [← hterm]
      have hnn2 : (0 : ℝ) ≤ C0268 * 3 * (1 : ℝ) ^ 2 * Real.log (2 * K)
          / (epsp485 N Dv C1) ^ 2 := by
        have hepos : (0 : ℝ) < epsp485 N Dv C1 :=
          epsp485_pos485 (by omega) hDpos C1
        have hlognn : (0 : ℝ) ≤ Real.log (2 * K) :=
          Real.log_nonneg (by linarith [hK])
        have hCnn : (0 : ℝ) ≤ C0268 := C0268_pos268.le
        positivity
      linarith [hnn2]
    exact le_trans h1 h2
  have hposLHS : (0 : ℝ) < (N : ℝ) ^ 2 * Dv ^ (2 * C1) := by positivity
  calc 2 * (C1 : ℝ) * Real.log Dv + 2 * Real.log (N : ℝ)
      = Real.log ((N : ℝ) ^ 2 * Dv ^ (2 * C1)) := by
        rw [Real.log_mul (pow_ne_zero 2 hNpos.ne')
          (pow_ne_zero (2 * C1) hDpos.ne'), Real.log_pow, Real.log_pow]
        push_cast
        ring
    _ ≤ Real.log (DexpMin485 N Dv K C1) :=
        Real.log_le_log hposLHS hge

/-- At `C1 = 197` the minimal log-density cost exceeds the
`198·log Dv` log-loss budget: `log DexpMin ≥ 394·log Dv`. -/
theorem log_DexpMin485_gt_198 {N : ℕ} (hN : 1 ≤ N) {Dv K : ℝ}
    (hDv : 1 < Dv) (hK : 1 ≤ K) :
    198 * Real.log Dv < Real.log (DexpMin485 N Dv K 197) := by
  have h := log_DexpMin485_ge hN hDv.le hK 197
  have hlogpos : 0 < Real.log Dv := Real.log_pos hDv
  have hlogNnn : (0 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN)
  push_cast at h
  linarith [h, hlogpos, hlogNnn]

/-- **`log (Dd kf) ≥ 181·log kf`**: `Dd kf = 2^30·(C2 kf)^6·(3kf/2)^13`
with `C2 kf ≥ 115200·C1²·kf^28` (Sub69 `le_C2`), so
`log Dd ≥ 6·28·log kf + 13·log kf`. -/
theorem log_Dd_ge485 {kf : ℕ} (hk : 1 ≤ kf) :
    181 * Real.log (kf : ℝ) ≤ Real.log (Sub69MdblBound.Dd kf) := by
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hC2pos : (0 : ℝ) < (Sub69MdblBound.C2 kf : ℝ) := by
    have h115 : (0 : ℝ) < 115200 * Sub69MdblBound.C1 ^ 2 * (kf : ℝ) ^ 28 := by
      have hC1 : (0 : ℝ) < Sub69MdblBound.C1 :=
        lt_of_lt_of_le zero_lt_one Sub69MdblBound.C1_ge_one
      positivity
    exact lt_of_lt_of_le h115 (Sub69MdblBound.le_C2 kf)
  have hC2ge : (kf : ℝ) ^ 28 ≤ (Sub69MdblBound.C2 kf : ℝ) := by
    refine le_trans ?_ (Sub69MdblBound.le_C2 kf)
    have hfac : (1 : ℝ) ≤ 115200 * Sub69MdblBound.C1 ^ 2 := by
      have h1 : (1 : ℝ) ≤ Sub69MdblBound.C1 ^ 2 :=
        one_le_pow₀ Sub69MdblBound.C1_ge_one
      calc (1 : ℝ) ≤ 115200 * 1 := by norm_num
        _ ≤ 115200 * Sub69MdblBound.C1 ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
    calc (kf : ℝ) ^ 28 = 1 * (kf : ℝ) ^ 28 := by ring
      _ ≤ (115200 * Sub69MdblBound.C1 ^ 2) * (kf : ℝ) ^ 28 :=
          mul_le_mul_of_nonneg_right hfac (pow_nonneg hkpos.le 28)
      _ = 115200 * Sub69MdblBound.C1 ^ 2 * (kf : ℝ) ^ 28 := by ring
  have hlogC2 : 28 * Real.log (kf : ℝ)
      ≤ Real.log (Sub69MdblBound.C2 kf : ℝ) := by
    have h := Real.log_le_log (pow_pos hkpos 28) hC2ge
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hDdlog_eq : Real.log (Sub69MdblBound.Dd kf)
      = 30 * Real.log 2 + 6 * Real.log (Sub69MdblBound.C2 kf : ℝ)
        + 13 * Real.log (3 * (kf : ℝ) / 2) := by
    have h32 : (3 * (kf : ℝ) / 2) ≠ 0 := by positivity
    unfold Sub69MdblBound.Dd
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero 30 (by norm_num))
        (pow_ne_zero 6 hC2pos.ne')) (pow_ne_zero 13 h32),
      Real.log_mul (pow_ne_zero 30 (by norm_num)) (pow_ne_zero 6 hC2pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h13 : Real.log (kf : ℝ) ≤ Real.log (3 * (kf : ℝ) / 2) :=
    Real.log_le_log hkpos (by linarith [hkpos.le])
  have h2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hDdlog_eq]
  linarith [hlogC2, h13, h2nn]

theorem log_three_ge_one485 : (1 : ℝ) ≤ Real.log 3 :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr
    (le_trans Real.exp_one_lt_d9.le (by norm_num))

/-- At `kf ≥ 6` the minimal log-density cost also exceeds the Sub471
sampler-level budget `24000·H442 kf` (where `H442 kf = log(2kf) + 1`):
`log DexpMin ≥ 394·181·log kf = 71314·log kf > 24000·H442 kf`. -/
theorem log_DexpMin485_gt_24000H {kf N : ℕ} {K : ℝ}
    (hk : 6 ≤ kf) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    24000 * Sub447Scales.H442 kf
      < Real.log (DexpMin485 N (Sub69MdblBound.Dd kf) K 197) := by
  have hk1 : 1 ≤ kf := by omega
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hk1
  have hlog := log_DexpMin485_ge hN hDd1 hK 197
  have hlogDd := log_Dd_ge485 hk1
  have hlogkfpos : (0 : ℝ) < Real.log (kf : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < kf by omega))
  have hlogNnn : (0 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN)
  have hHle : Sub447Scales.H442 kf ≤ 2 * Real.log (kf : ℝ) := by
    have hlog6le : Real.log 2 + 1 ≤ Real.log (kf : ℝ) := by
      have hge : Real.log (6 : ℝ) ≤ Real.log (kf : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk)
      have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
      rw [h6] at hge
      have h3 := log_three_ge_one485
      linarith [hge, h3]
    unfold Sub447Scales.H442
    rw [Real.log_mul (by norm_num) hkpos.ne']
    linarith [hlog6le]
  push_cast at hlog
  linarith [hlog, hlogDd, hHle, hlogkfpos, hlogNnn]

end Erdos787Analytic.Sub499Sampler

#print axioms Erdos787Analytic.Sub499Sampler.lpSampling267485_iff
#print axioms Erdos787Analytic.Sub499Sampler.lpSampling267485_proved
#print axioms Erdos787Analytic.Sub499Sampler.yTransfer485_of_perA
#print axioms Erdos787Analytic.Sub499Sampler.intPair_eq_pairSet485
#print axioms Erdos787Analytic.Sub499Sampler.goodCard_eq_intPair485
#print axioms Erdos787Analytic.Sub499Sampler.yPair_add_intPair_le485
#print axioms Erdos787Analytic.Sub499Sampler.yTransfer485_of_uniform485
#print axioms Erdos787Analytic.Sub499Sampler.yTransfer485_of_samplerConversion
#print axioms Erdos787Analytic.Sub499Sampler.weightedAt485_of_samplerConversion
#print axioms Erdos787Analytic.Sub499Sampler.exists_kf0_weightedAt485
#print axioms Erdos787Analytic.Sub499Sampler.lpAvgPow_eq_zero_of_tuple_eq485
#print axioms Erdos787Analytic.Sub499Sampler.weighted485_spec
#print axioms Erdos787Analytic.Sub499Sampler.not_bound_of_zero_weight485
#print axioms Erdos787Analytic.Sub499Sampler.log_DexpMin485_ge
#print axioms Erdos787Analytic.Sub499Sampler.log_DexpMin485_gt_198
#print axioms Erdos787Analytic.Sub499Sampler.log_Dd_ge485
#print axioms Erdos787Analytic.Sub499Sampler.log_DexpMin485_gt_24000H
