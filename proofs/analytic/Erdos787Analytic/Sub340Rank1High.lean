import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub254SummedIntMid
import Erdos787Analytic.Sub333Rank1Succ

/-!
# Sub273: rank-1 high-density companion `hRank1High273` (μ > 1/2, κ = 1/18)

Scratch only: `C:\Temp\opencode\sub273_rank1high.lean` (+ report
`C:\Temp\opencode\sub273_rank1high.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub273_rank1high.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verbatim consumption forms (read in Sub322 / Sub313 / Sub329)

`StepProps269` (`Sub322KmRecord2.lean:79-86`):
```lean
def StepProps269 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (d0 : ℝ) (c c' : Cfg265) :
    Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)
```
i.e. successor density gain `(1+1/1024)μ`, rank step `K63·(d0+2)^8`,
size retention `2^{-loss269}·|A| ≤ |A'|`, midpoint monotonicity.

`ManyPropsWeak` (`Sub313B2.lean:404-406`):
```lean
def ManyPropsWeak (κ : ℝ) (c : Cfg265) : Prop :=
  κ * density265 c * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)
```

`Rank1High273` below (the field proved here, modulo the named inputs
in case (b) only):
```lean
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    1 / 2 < density261 A (box261 Ns) →
    ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
```
This is the assignment's `hRank1High273` form (`κ = 1/18`,
`StepProps269`). Note it does **not** literally discharge Sub336's
`hRank1High270` field (`Sub336Capstone.lean:378-384`), which asks for
`ManyPropsWeak (1/4)` and `StepProps270`; see the κ-accounting in §6
below and the report.

## Proof status by regime

* **(a) `μ ≥ 3/4`: proved unconditionally**
  (`many18_of_density_ge_3q273`). Sub254
  `interval_midpoint_density_ge_3q254` (`Sub254SummedIntMid.lean:407-423`):
  for `S ⊆ Finset.Icc l r` in `ℤ` with `0 < (Icc l r).card` and
  `(3/4) ≤ S.card / (Icc l r).card`,
  `(S.card:ℝ)^2 / 18 ≤ (Sub170Midpoint.PInt170 S : ℝ)`.
  Transfer to rank-1 configs: `S = A.image (fun x => x 0) ⊆ Icc 1 (Ns 0)`,
  `|S| = |A|`, `|(Icc 1 (Ns 0))| = Ns 0 = |(box261 Ns)|`, and the
  identification `midCount261_eq_pInt170_273`:
  `midCount261 A = PInt170 (A.image (fun x => x 0))` for
  `A : Finset (Fin 1 → ℤ)` (both sides count `{(x,y,z) ∈ A³ : x+y=z+z}`
  after reading the `Fin 1` coordinate; `PInt170` is
  `∑ z ∈ S, repInt170 S (z+z)`, `repInt170 S s = #{(x,y) ∈ S² : x+y=s}`).
  Then `(1/18)·μ·|A|² ≤ |A|²/18 ≤ PInt = midCount` since `μ ≤ 1`.
* **Diagonal subcase of (b) (`μ|A| ≤ 2`): proved unconditionally**
  (`many18_of_small273`, Sub329 `many14_of_small271` at `κ = 1/4`
  weakened to `1/18`).
* **(b) `1/2 < μ ≤ 3/4`, `μ|A| > 2`: proved modulo the named inputs**
  in `hRank1High273`: (i) normalised (iii-W270) `W270Span271` for every
  finite abelian group (Sub329 form, `c₀ = 1/64`), and (ii)
  `Rank1RealizePack273` (realisation of the config in some finite
  abelian `G` with the Sub329 gain setup, β-identification `(iii-β)`
  automatic since `μ ≤ 3/4 ≤ 64/65`, (iii-Q), Bohr size bound, and
  ∀`x'` Bohr→ℤ-box packaging — the Sub333 `Rank1RealizePack272` shape
  at the high-density regime). The gain step is Sub329
  `dens_gain_of_W270271` (`∃ x', μ(1+1/64) ≤ dens127 S B' x'`) packaged
  by Sub333 `exists_step_of_abstract_gain272`. A second, interval-only
  variant `hRank1High273_of_intervalGain273` proves the same field
  modulo the explicit interval-translate gain+retention input
  `IntervalGain273`, packaged by Sub333
  `exists_step_of_interval_gain272`.
  NOT proved here: the normalised (iii-W270) (Sub332 proves only the
  explicit-`c₀` form, `c₀` may be `≤ 0` or `< 1/1024`; see report) and
  the realisation/Bohr→ℤ-box packaging (including any `Γ = ∅`,
  `ZMod p` embedding route: Sub332 `dens_gain_of_iiiW271` requires
  `0 < |Γ|`, so `Γ = ∅` does not literally apply).
* **Short-interval gain does not suffice in general** in (b):
  a length-`2` interval has density gain for periodic patterns but
  `|A'| ≤ 2 < 2^{-loss269}·|A|` once `|A|` is large
  (`no_retention_of_small_box273`); equidistributed periodic sets
  (e.g. density `2/3`, pattern `{0,1 mod 3}`) have no half-interval
  gain at all. Hence the (iii-W270) input above, not a bare
  densest-half-interval argument. Details in the report.

## κ accounting (see §6)

`κ = 1/18` vs the record `κ = 1/2` (`ManyProps269`, consumed by
`final_arith269` at `Sub322KmRecord2.lean:1213,1432-1433,1390-1395`)
and Sub329's amended `κ = 1/4` (`ManyProps271`): writing the many
factor as `2^{-e}`, `e(1/2) = 1`, `e(1/4) = 2`, `e(1/18) = log₂18 ∈ (4,5)`,
and `1/18 ≥ 2^{-5}` (`two_rpow_neg_five_le273`). In `final_arith269`
the κ-sensitive exponent term is `D + 1 ≤ 2·D^12` (`hterm2`,
`D = d0+2`) with `(2:ℝ)^(-(1:ℝ)) = 1/2` (`hhalf`); at `κ = 1/18` these
become `D + 5 ≤ 2·D^12` (`D_add_five_le273`, same coefficient `2` in
`C0total269`, so `C0total269`/`Cexpl269` constants do **not** change)
and the factor step `2^{-5} ≤ 1/18` (`manyProps273_imp273`). What is
needed for terminal consumption is the amended terminal predicate
`ManyProps273` (the `ManyProps269` shape at `1/18`); `final_arith269`
as stated consumes only the `κ = 1/2` hypothesis `hmany`. The amended
`final_arith269` proof is the same proof with `hterm2`/`hhalf`
replaced as above (stated, not reproved by copy here);
`step269_rank1_high273` gives the rank-1 branch in `ManyProps273`
form.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub254SummedIntMid
open Erdos787Analytic.Sub333Rank1Succ

namespace Erdos787Analytic.Sub340Rank1High

/-! ## §1. Rank-1 identification: `midCount261 = PInt170` of the coordinate set -/

/-- The coordinate projection `Fin 1 → ℤ` is injective (a `Fin 1`
function is determined by its value at `0`). -/
theorem coord273_inj : Function.Injective (fun x : Fin 1 → ℤ => x 0) := by
  intro a b hab
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact hab

theorem card_image_coord273 (A : Finset (Fin 1 → ℤ)) :
    (A.image (fun x => x 0)).card = A.card :=
  Finset.card_image_of_injective A coord273_inj

/-- `PInt170 S` is the sigma-card over midpoints:
`∑ z ∈ S, #{(x,y) ∈ S² : x+y = z+z}`. -/
theorem sigma_card_eq_pInt170_273 (S : Finset ℤ) :
    (S.sigma (fun z => (S ×ˢ S).filter (fun q => q.1 + q.2 = z + z))).card
      = Sub170Midpoint.PInt170 S := by
  simp [Sub170Midpoint.PInt170, Sub170Midpoint.repInt170, Finset.card_sigma]

/-- **Identification at rank 1.** For `A ⊆ (Fin 1 → ℤ)`,
`midCount261 A = PInt170 (A.image (fun x => x 0))`: both count
`{(x,y,z) ∈ A³ : x+y = z+z}` (resp. in the single `ℤ` coordinate).
`midCount261` is `(midTripleSet261 A).card` with
`midTripleSet261 A = (A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)`
(`Sub281Km6`), and `PInt170` is the sigma-count above
(`MidpointCount`, Sub170). This is the `r = 1` case of the
`PInt`-to-midpoint transfer; the ZMod-parity transfer
`PInt_le_intMid_parity254` of Sub254 is a different (cyclic) statement
and is not used here. -/
theorem midCount261_eq_pInt170_273 (A : Finset (Fin 1 → ℤ)) :
    midCount261 A
      = Sub170Midpoint.PInt170 (A.image (fun x => x 0)) := by
  classical
  rw [← sigma_card_eq_pInt170_273]
  unfold midCount261
  apply Finset.card_bij (fun t _ => (⟨t.2.2 0, (t.1 0, t.2.1 0)⟩ :
    Sigma (fun _ : ℤ => ℤ × ℤ)))
  · intro t ht
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨h1, h2, h3⟩, hsum⟩ := ht
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_image.mpr ⟨t.2.2, h3, rfl⟩, ?_⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_image.mpr ⟨t.1, h1, rfl⟩,
      Finset.mem_image.mpr ⟨t.2.1, h2, rfl⟩⟩, ?_⟩
    have h0 := congrFun hsum 0
    simpa [Pi.add_apply] using h0
  · intro t _ u _ h
    have h1 : t.1 0 = u.1 0 := congrArg Prod.fst (congrArg Sigma.snd h)
    have h2 : t.2.1 0 = u.2.1 0 := congrArg Prod.snd (congrArg Sigma.snd h)
    have h3 : t.2.2 0 = u.2.2 0 := congrArg Sigma.fst h
    have hfun : ∀ {a b : Fin 1 → ℤ}, a 0 = b 0 → a = b := by
      intro a b hab
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hab
    exact Prod.ext (hfun h1) (Prod.ext (hfun h2) (hfun h3))
  · intro q hq
    rw [Finset.mem_sigma] at hq
    obtain ⟨hq1, hq2⟩ := hq
    rw [Finset.mem_filter, Finset.mem_product] at hq2
    obtain ⟨⟨hu, hv⟩, hsum⟩ := hq2
    obtain ⟨w, u, v⟩ := q
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq1
    refine ⟨(a, b, c), ?_, ?_⟩
    · simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ha, hb, hc⟩, ?_⟩
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simpa [Pi.add_apply] using hsum
    · rfl

/-! ## §2. Case (a): `μ ≥ 3/4` — unconditional `κ = 1/18` many bound -/

/-- **Case (a), unconditional.** If `density261 A (box261 Ns) ≥ 3/4`
then `ManyPropsWeak (1/18) ⟨1, Ns, A⟩`: Sub254's
`interval_midpoint_density_ge_3q254` on the coordinate set
`S = A.image (fun x => x 0) ⊆ Icc 1 (Ns 0)`, transported by
`midCount261_eq_pInt170_273`, using `μ ≤ 1`. -/
theorem many18_of_density_ge_3q273 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hμ : (3 / 4 : ℝ) ≤ density261 A (box261 Ns)) :
    ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ := by
  have hboxcardN : (box261 Ns).card = Ns 0 := by
    rw [card_box261, Fin.prod_univ_one]
  have hNpos : 0 < Ns 0 := by
    by_contra hc
    push_neg at hc
    have hN0 : Ns 0 = 0 := Nat.eq_zero_of_le_zero hc
    have hμ0 : density261 A (box261 Ns) = 0 := by
      unfold density261
      rw [hboxcardN, hN0]
      simp
    rw [hμ0] at hμ
    norm_num at hμ
  have hSsub : A.image (fun x => x 0) ⊆ Finset.Icc (1 : ℤ) ((Ns 0 : ℕ) : ℤ) := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    have haBox := hsub ha
    rw [mem_box261] at haBox
    have h0 := haBox 0
    rw [Finset.mem_Icc]
    exact ⟨h0.1, h0.2⟩
  have hIcccard : (Finset.Icc (1 : ℤ) ((Ns 0 : ℕ) : ℤ)).card = Ns 0 := by
    rw [Int.card_Icc]
    simp
  have hdense' : (3 / 4 : ℝ)
      ≤ ((A.image (fun x => x 0)).card : ℝ)
        / ((Finset.Icc (1 : ℤ) ((Ns 0 : ℕ) : ℤ)).card : ℝ) := by
    rw [card_image_coord273, hIcccard]
    have hdens : density261 A (box261 Ns)
        = (A.card : ℝ) / ((Ns 0 : ℕ) : ℝ) := by
      unfold density261
      rw [hboxcardN]
    rw [hdens] at hμ
    exact hμ
  have hbound := Erdos787Analytic.Sub254SummedIntMid.interval_midpoint_density_ge_3q254
    hSsub (by rw [hIcccard]; exact hNpos) hdense'
  rw [card_image_coord273, ← midCount261_eq_pInt170_273] at hbound
  have hμle1 : density261 A (box261 Ns) ≤ 1 := density261_le_one hsub
  have hcardnn : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 := sq_nonneg _
  show (1 / 18 : ℝ) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
    ≤ ((midCount261 A : ℕ) : ℝ)
  calc (1 / 18 : ℝ) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
      = (1 / 18 : ℝ) * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
    _ ≤ (1 / 18 : ℝ) * (1 * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hμle1 hcardnn) (by norm_num)
    _ = (A.card : ℝ) ^ 2 / 18 := by ring
    _ ≤ ((midCount261 A : ℕ) : ℝ) := hbound

/-! ## §3. Diagonal subcase (all regimes) and the (iii-β) guard -/

/-- Diagonal regime at `κ = 1/18`: if `μ·|A| ≤ 2` then
`ManyPropsWeak (1/18)` (Sub329 `many14_of_small271` at `1/4`, weakened). -/
theorem many18_of_small273 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2) :
    ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ :=
  Erdos787Analytic.Sub329Rank1Fix.manyPropsWeak_mono271 (by norm_num) _
    (Erdos787Analytic.Sub329Rank1Fix.many14_of_small271 hsmall)

/-- **(iii-β) is automatic in case (b):** `μ ≤ 3/4` implies the
necessary guard `μ ≤ 64/65` at `c₀ = 1/64` (since `3/4 < 64/65`). -/
theorem beta_le_64_65_of_le_3q273 {μ : ℝ} (hμ : μ ≤ 3 / 4) :
    μ ≤ 64 / 65 := by linarith

/-! ## §4. Why bare short/half intervals do not close case (b) -/

/-- **Short-box retention obstruction.** If `A' ⊆ box261 tt` but
`|box261 tt| < 2^{-loss269}·|A|`, the `StepProps269` size field
`2^{-loss269}·|A| ≤ |A'|` is impossible. In particular a length-`2`
interval (density gain is easy there for periodic patterns) can never
supply the successor once `2^{-loss269}·|A| > 2`. -/
theorem no_retention_of_small_box273 {Csize C10 Cd2 Cr d0 : ℝ}
    {A A' : Finset (Fin 1 → ℤ)} {tt : Fin 1 → ℕ}
    (hA' : A' ⊆ box261 tt)
    (hbox : ((box261 tt).card : ℝ)
      < (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)) :
    ¬ (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ) := by
  intro hret
  have hle : (A'.card : ℝ) ≤ ((box261 tt).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hA'
  linarith

/-! ## §5. The high-density field, its (b) inputs, and the main theorem -/

/-- **High-density rank-1 field `Rank1High273`** (the assignment's
`hRank1High273` conclusion): for `μ > 1/2`, the `κ = 1/18` many bound
or a genuine `StepProps269` successor. -/
def Rank1High273 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    1 / 2 < density261 A (box261 Ns) →
    ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **Realisation + Bohr→ℤ-box packaging in case (b) (273 remaining
input, exact form).** The Sub333 `Rank1RealizePack272` shape with the
regime hypotheses replaced by `1/2 < μ ≤ 3/4`: every non-diagonal
rank-1 configuration there is realised in some finite abelian group
`G` with the full Sub329 gain setup `(γ, ρ, S, X, χ, τ₀)`, one floor
radius `ρ'`, β-identification `|X|/|Bohr(Γ,ρ)| = μ` (hence the
(iii-β) guard `μ ≤ 3/4 ≤ 64/65`, `beta_le_64_65_of_le_3q273`),
(iii-Q) `(1/32) ≤ (|X|/|S|)·τ₀²/2`, the Bohr size bound
`2^{-loss269}·|box261 Ns| ≤ |Bohr(Γ∪{χ},ρ')|`, and ∀`x'`
Bohr→ℤ-box packaging. This input encapsulates the `¬dom` extraction
of `χ, τ₀`, the `ZMod p` (or other) embedding of the rank-1 config,
and the packaging of the Bohr translate as a `box261 tt`; none of
that is proved here. -/
def Rank1RealizePack273 {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    1 / 2 < density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 3 / 4 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∃ (𝔊 : FinAddCommGroup272) (k : ℕ) (γ : Fin k → AddChar 𝔊.carrier ℂ)
      (ρ : ℝ) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
      (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
      (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
      (S X : Finset 𝔊.carrier) (hS : S.Nonempty) (hX : X.Nonempty)
      (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
      (χ : AddChar 𝔊.carrier ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
      (τ0 : ℝ) (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
      (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
      (hlink : ∃ x0 : 𝔊.carrier, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
        (fun b => x0 + b)).image (fun s => s - x0))
      (ρ' : ℝ) (hρ'pos : 0 < ρ')
      (hρ'ge : floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ')
      (hρ'le : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X)
      (hreg' : IsRegularBohr (insert χ (Finset.univ.image γ)) ρ')
      (hβid : (X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)
        = density261 A (box261 Ns))
      (hQ : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 / 2)
      (hBsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ)
        ≤ ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ)),
    ∀ x' : 𝔊.carrier, ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
      A' ⊆ box261 tt ∧
      (A'.card : ℝ) = ((translateBack272 S
          (bohrSet (insert χ (Finset.univ.image γ)) ρ') x').card : ℝ) ∧
      ((box261 tt).card : ℝ)
        = ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ∧
      midCount261 A' ≤ midCount261 A

/-- **Interval-translate gain input (case (b), interval form).** Every
non-diagonal rank-1 config with `1/2 < μ ≤ 3/4` has an interval
translate `s + box261 tt` whose translated-back piece has density
gain `(1+1/1024)μ` and size retention `≥ 2^{-loss269}·|A|` — exactly
the two hypotheses of Sub333 `exists_step_of_interval_gain272`. -/
def IntervalGain273 {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    1 / 2 < density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 3 / 4 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∃ (s : Fin 1 → ℤ) (tt : Fin 1 → ℕ),
      (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ density261 ((A ∩ (box261 tt).image (fun b => s + b)).image
            (fun a => a - s)) (box261 tt) ∧
      (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
        ≤ (((A ∩ (box261 tt).image (fun b => s + b)).image
            (fun a => a - s)).card : ℝ)

/-- **Sub333 interval packaging, restated** (the interval-translate
case): gain + retention on `s + box261 tt` give a `StepProps269`
successor. -/
theorem step_of_interval_gain273 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (s : Fin 1 → ℤ) (tt : Fin 1 → ℕ)
    (hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 ((A ∩ (box261 tt).image (fun b => s + b)).image
          (fun a => a - s)) (box261 tt))
    (hsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (((A ∩ (box261 tt).image (fun b => s + b)).image
          (fun a => a - s)).card : ℝ)) :
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' :=
  Erdos787Analytic.Sub333Rank1Succ.exists_step_of_interval_gain272
    hd0 s tt hgain hsize

/-- **`hRank1High273` via the interval-gain input.** Case (a)
`μ ≥ 3/4` and the diagonal subcase are unconditional; case (b)
non-diagonal is `IntervalGain273` packaged by Sub333. -/
theorem hRank1High273_of_intervalGain273 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hGain : IntervalGain273 (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)) :
    Rank1High273 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens hμgt
  by_cases hμ3q : (3 / 4 : ℝ) ≤ density261 A (box261 Ns)
  · exact Or.inl (many18_of_density_ge_3q273 hsub hμ3q)
  · have hμle34 : density261 A (box261 Ns) ≤ 3 / 4 := (not_le.mp hμ3q).le
    by_cases hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inl (many18_of_small273 hsmall)
    · obtain ⟨s, tt, hgain, hsize⟩ :=
        hGain hd0 hsub hdens hμgt hμle34 (not_le.mp hsmall)
      exact Or.inr (step_of_interval_gain273 hd0 s tt hgain hsize)

/-- **`hRank1High273` (main form, modulo (iii-W270) + realisation
in case (b) only).** Hypotheses, with exact statements:
* `hW270`: normalised (iii-W270) at `c₀ = 1/64` — Sub329
  `W270Span271` for every finite abelian group;
* `hRealize`: `Rank1RealizePack273` above.
Case (a) `μ ≥ 3/4` is `many18_of_density_ge_3q273` (unconditional,
inputs unused); the diagonal subcase of (b) is
`many18_of_small273` (unconditional); case (b) non-diagonal is
Sub329 `dens_gain_of_W270271` (`μ(1+1/64) ≤ dens127 S B' x'`, using
β-identification; (iii-β) automatic by
`beta_le_64_65_of_le_3q273`) packaged by Sub333
`exists_step_of_abstract_gain272` into one `StepProps269` successor. -/
theorem hRank1High273 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G))
    (hRealize : Rank1RealizePack273 (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)) :
    Rank1High273 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens hμgt
  by_cases hμ3q : (3 / 4 : ℝ) ≤ density261 A (box261 Ns)
  · exact Or.inl (many18_of_density_ge_3q273 hsub hμ3q)
  · have hμle34 : density261 A (box261 Ns) ≤ 3 / 4 := (not_le.mp hμ3q).le
    have _hβ64 : density261 A (box261 Ns) ≤ 64 / 65 :=
      beta_le_64_65_of_le_3q273 hμle34
    by_cases hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inl (many18_of_small273 hsmall)
    · obtain ⟨𝔊, k, γ, ρ, hρ0, hρ2, hreg, hdpos, S, X, hS, hX, hXB, χ, hχact,
          τ0, hτ0pos, hτ014, hτ0coeff, hlink, ρ', hρ'pos, hρ'ge, hρ'le, hreg',
          hβid, _hQ, hBsize, hpack⟩ :=
        hRealize hd0 hsub hdens hμgt hμle34 (not_le.mp hsmall)
      obtain ⟨x', hx'gain⟩ :=
        Erdos787Analytic.Sub329Rank1Fix.dens_gain_of_W270271
          (hW270 (G := 𝔊.carrier)) γ hρ0 hρ2 hreg hdpos hS hX hXB χ hχact
          hτ0pos hτ014 hτ0coeff hlink hρ'pos hρ'ge hρ'le hreg'
      rw [hβid] at hx'gain
      obtain ⟨tt, A', hAsub, hAcard, hboxcard, hmid⟩ := hpack x'
      have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
      have hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
        by_contra hc
        push_neg at hc
        have h0 : ((box261 Ns).card : ℝ) = 0 :=
          le_antisymm hc (Nat.cast_nonneg _)
        have hμ0 : density261 A (box261 Ns) = 0 := by
          unfold density261
          rw [h0, div_zero]
        linarith [hμpos, hμ0.le]
      have hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ) := by
        rw [hboxcard]
        exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ'pos.le⟩
      exact Or.inr (exists_step_of_abstract_gain272 hd0 hx'gain hAsub hAcard
        hboxcard hboxNs hboxTt hBsize hmid)

/-! ## §6. κ accounting against `final_arith269` -/

/-- Terminal many-progressions bound with `κ = 1/18` (the
`ManyProps269` shape at `1/18` in place of `1/2`; cf. Sub329
`ManyProps271` at `1/4`). This amended terminal predicate is what
terminal consumption of `hRank1High273` needs. -/
def ManyProps273 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (1 / 18 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

/-- At rank 1, `ManyProps273` is exactly `ManyPropsWeak (1/18)`. -/
theorem manyProps273_rank1_iff273 {Cprog : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} :
    ManyProps273 (Cprog := Cprog) ⟨1, Ns, A⟩
      ↔ ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ := by
  constructor
  · intro hh
    simpa [ManyProps273, ManyPropsWeak, density265] using hh
  · intro hh
    simpa [ManyProps273, ManyPropsWeak, density265] using hh

/-- Exact rank-1 high-density branch in amended terminal form:
`Rank1High273` gives `ManyProps273 ∨ ∃ c', StepProps269` for `μ > 1/2`. -/
theorem step269_rank1_high273 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    (hfield : Rank1High273 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμgt : (1 / 2 : ℝ) < density261 A (box261 Ns)) :
    ManyProps273 (Cprog := Cprog) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  rcases hfield hd0 hsub hdens hμgt with hm | hstep
  · exact Or.inl (manyProps273_rank1_iff273.mpr hm)
  · exact Or.inr hstep

/-- The record bound `ManyProps269` (`κ = 1/2`) implies the amended
`ManyProps273` (`κ = 1/18`): weakening the coefficient. -/
theorem manyProps273_of_manyProps269273 {Cprog : ℝ} {c : Cfg265}
    (h : ManyProps269 (Cprog := Cprog) c) :
    ManyProps273 (Cprog := Cprog) c := by
  have hμnn : 0 ≤ density265 c := density261_nonneg _ _
  have hXnn : 0 ≤ (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
      * (c.2.2.card : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hμnn)
      (sq_nonneg _)
  have hprod : 0 ≤ ((1 / 2 : ℝ) - 1 / 18)
      * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
        * (c.2.2.card : ℝ) ^ 2) :=
    mul_nonneg (by norm_num) hXnn
  unfold ManyProps269 at h
  unfold ManyProps273
  linarith [h, hprod]

/-- Sub329's amended bound `ManyProps271` (`κ = 1/4`) also implies
`ManyProps273` (`κ = 1/18`): so a uniform `κ = 1/18` terminal
predicate subsumes both the `1/2` record branch and the `1/4`
amended branch. -/
theorem manyProps273_of_manyProps271273 {Cprog : ℝ} {c : Cfg265}
    (h : Erdos787Analytic.Sub329Rank1Fix.ManyProps271 (Cprog := Cprog) c) :
    ManyProps273 (Cprog := Cprog) c := by
  have hμnn : 0 ≤ density265 c := density261_nonneg _ _
  have hXnn : 0 ≤ (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
      * (c.2.2.card : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hμnn)
      (sq_nonneg _)
  have hprod : 0 ≤ ((1 / 4 : ℝ) - 1 / 18)
      * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
        * (c.2.2.card : ℝ) ^ 2) :=
    mul_nonneg (by norm_num) hXnn
  unfold Erdos787Analytic.Sub329Rank1Fix.ManyProps271 at h
  unfold ManyProps273
  linarith [h, hprod]

/-- `1/18 = (1/2)·(1/9)`: the `κ = 1/18` factor relative to the
record `1/2`. -/
theorem kappa18_eq_half_mul_ninth273 (X : ℝ) :
    (1 / 18 : ℝ) * X = (1 / 2) * ((1 / 9) * X) := by ring

/-- `(2:ℝ)^(-(4:ℝ)) = 1/16 ≤ 1/9`: relative to `κ = 1/2`, the extra
exponent needed for `κ = 1/18` is at most `4` (since `9 ≤ 16`). -/
theorem two_rpow_neg_four_le273 : (2 : ℝ) ^ (-(4 : ℝ)) ≤ 1 / 9 := by
  have heq : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [heq]
  norm_num

/-- `(2:ℝ)^(-(5:ℝ)) = 1/32 ≤ 1/18`: `κ = 1/18 ≥ 2^{-5}`, so in
`final_arith269`-form the κ exponent is at most `5` (vs `1` at
`κ = 1/2`, `hhalf`, and `2` at `κ = 1/4`, Sub329). -/
theorem two_rpow_neg_five_le273 : (2 : ℝ) ^ (-(5 : ℝ)) ≤ 1 / 18 := by
  have heq : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [heq]
  norm_num

/-- The `κ = 1/18` exponent term of (amended) `final_arith269`:
`D + 5 ≤ 2·D^12` for `D ≥ 2`, against the same `+2` coefficient in
`C0total269` that absorbed `D + 1` at `κ = 1/2` (`hterm2`) and
`D + 2` at `κ = 1/4` (Sub329 `D_add_two_le271`). Hence no change to
`C0total269`/`Cexpl269` is needed; only the `hmany`/`hhalf` step of
`final_arith269` (which consumes exactly `κ = 1/2`) must be amended
to the `ManyProps273` form. -/
theorem D_add_five_le273 {D : ℝ} (hD : 2 ≤ D) : D + 5 ≤ 2 * D ^ 12 := by
  have h1 : D ≤ D ^ 12 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (5 : ℝ) ≤ D ^ 12 := by
    calc (5 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      _ ≤ D ^ 12 := pow_le_pow_left₀ (by norm_num) hD 12
  linarith

/-- `ManyProps273` is `2^{-5}` times the unweighted product bound:
the amended terminal bound differs from the `final_arith269`
factorisation by the exponent `5`, absorbed via `D_add_five_le273`. -/
theorem manyProps273_imp273 {Cprog : ℝ} {c : Cfg265}
    (h : ManyProps273 (Cprog := Cprog) c)
    (hXnn : 0 ≤ (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
      * (c.2.2.card : ℝ) ^ 2) :
    (2 : ℝ) ^ (-(5 : ℝ))
      * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
        * (c.2.2.card : ℝ) ^ 2)
      ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := by
  have hle := mul_le_mul_of_nonneg_right two_rpow_neg_five_le273 hXnn
  unfold ManyProps273 at h
  calc (2 : ℝ) ^ (-(5 : ℝ))
        * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
          * (c.2.2.card : ℝ) ^ 2)
      ≤ (1 / 18 : ℝ)
        * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
          * (c.2.2.card : ℝ) ^ 2) := hle
    _ = (1 / 18 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
        * (c.2.2.card : ℝ) ^ 2 := by ring
    _ ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := h

end Erdos787Analytic.Sub340Rank1High

#print axioms Erdos787Analytic.Sub340Rank1High.midCount261_eq_pInt170_273
#print axioms Erdos787Analytic.Sub340Rank1High.many18_of_density_ge_3q273
#print axioms Erdos787Analytic.Sub340Rank1High.many18_of_small273
#print axioms Erdos787Analytic.Sub340Rank1High.no_retention_of_small_box273
#print axioms Erdos787Analytic.Sub340Rank1High.step_of_interval_gain273
#print axioms Erdos787Analytic.Sub340Rank1High.hRank1High273_of_intervalGain273
#print axioms Erdos787Analytic.Sub340Rank1High.hRank1High273
#print axioms Erdos787Analytic.Sub340Rank1High.step269_rank1_high273
#print axioms Erdos787Analytic.Sub340Rank1High.D_add_five_le273
#print axioms Erdos787Analytic.Sub340Rank1High.manyProps273_imp273
