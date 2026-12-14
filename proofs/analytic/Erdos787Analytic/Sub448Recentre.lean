import Erdos787Analytic.Sub443Sampler
import Erdos787Analytic.Sub439C2Audit
import Erdos787Analytic.BohrSets
import Erdos787Analytic.Sub438Trim

/-!
# Sub448 — recentring: dens127 at a centre vs density438 at 0

Scratch only: `C:\Temp\opencode\sub448_recentre.lean`.
Namespace `Erdos787Analytic.Sub448Recentre`.
Verify with `lake env lean C:\Temp\opencode\sub448_recentre.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.  No `lake build`.

## Verbatim definitions audited

* `density438` (Sub439C2Audit.lean:217-218):
  `density438 W B = ((W ∩ B).card : ℝ) / (B.card : ℝ)` — no centre.
  `Sampler438` (Sub439C2Audit.lean:356-362) concludes
  `(1 - δs) * rowAvg438 W T x₀ ≤ density438 W (bohrSet Γ' ρ')`.
* `dens127` (MidpointCount.lean:7583-7584, namespace Sub127L2kEnergy):
  `dens127 T B x = (d127 T B x : ℝ)/(B.card : ℝ)` with
  `d127 T B x = (T ∩ B.image (fun b => x + b)).card`.
  So `dens127 W B' x' = |W ∩ (x' + B')| / |B'|`.
* `bohrSet Γ ρ` (BohrSets.lean:27-28) is centred at `0`:
  `Finset.univ.filter (fun x => ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ)`.
* Sub443 `sampler442` concludes `Gain442` (Sub443Sampler.lean:336-354):
  `density438 W (bohrSet Γ ρ) * (1 + τ^2/2) ≤ dens127 W (bohrSet (insert χ Γ) ρ') x'`
  and the quantitative form with factor `(1 + εdef*δc/(2*Llog))`.
  This is a γ-gain at an existential centre `x'`, **not** the
  rowAvg-transfer of `Sampler438`.  See §4: sampler442 ⇒ centred
  γ-gain (proved), but sampler442 does **not** imply the centred
  transfer `Sampler438c448` (numeric obstruction, proved).

## Recentring verdict

* Exact identity (common translation by `-x'`):
  `dens127 W B x' = dens127 (W.image (·-x')) B 0
   = density438 (W.image (·-x')) B = density438 W (B.image (x'+·))`.
  The literal form in the assignment,
  `dens127 W (B.image (·-x')) x' = dens127 (W.image (·-x')) B 0`,
  is **false** as stated (counterexample in the report:
  `G = ZMod 3, W = B = {0}, x' = 1` gives `1 ≠ 0`); its left side
  equals `dens127 W B 0 = density438 W B` instead
  (`dens127_image_sub_eq448`).
* `bohrSetAt448 Γ ρ c := (bohrSet Γ ρ).image (fun b => c+b)` is the
  Bohr set centred at `c`: `{y | ∀ ψ∈Γ, ‖ψ(y-c)-1‖ ≤ ρ}`, same
  cardinality as `bohrSet Γ ρ`, and
  `density438 W (bohrSetAt448 Γ ρ c) = dens127 W (bohrSet Γ ρ) c`.
  The assignment's `(bohrSet Γ ρ).image (·-x')` is
  `bohrSetAt448 Γ ρ (-x') = {y | ∀ ψ, ‖ψ(y+x')-1‖ ≤ ρ}`.
* `Sampler438c448` is `Sampler438` verbatim with the conclusion at
  an existential centre: `(1-δs)*rowAvg ≤ dens127 W (bohrSet Γ' ρ') c`.
  `Sampler438 ⇒ Sampler438c448` (centre `0`).  `gain442c448`
  (Sub444 `gain442` with `Sampler438c448` for `Sampler438`, centres
  `c'` in the C2/G2k conclusions) is proved by copying Sub444's
  generic/C2/G2k proofs; Sub444's proofs use `density438` only as
  the opaque transfer RHS — no unfold is essential.
* Iteration: no data are translated.  `W, T, X` stay in the original
  ambient; only the density form changes to
  `gamma448 W Γ ρ c := dens127 W (bohrSet Γ ρ) c`
  (= `density438 W (bohrSetAt448 Γ ρ c)`), with centre `c_j` per
  endpoint.  At `c=0` this is `density438` (initial Sub447 form).
  Per-endpoint actual translation of `W_j` by `-x'_j` would break
  the common frame for `F_ij`; it is neither needed nor performed.
  Caveat flagged in the report: `sampler442`'s hypothesis
  `W ⊆ bohrSet Γ ρ` is not preserved by its own conclusion
  (`W ⊆ bohrSet Γ' ρ'` need not hold), so reapplying `sampler442`
  verbatim is a further gap; `Sampler438c448`-modulo gains
  (`gain442c448`) need no such subset hypothesis.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub443Sampler
open Erdos787Analytic.Sub438Trim

namespace Erdos787Analytic.Sub448Recentre

set_option maxHeartbeats 800000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Verbatim audits -/

theorem density438_audit448 (W B : Finset G) :
    density438 W B = ((W ∩ B).card : ℝ) / (B.card : ℝ) := rfl

theorem dens127_audit448 (T B : Finset G) (x : G) :
    dens127 T B x =
      ((T ∩ B.image (fun b => x + b)).card : ℝ) / (B.card : ℝ) := rfl

theorem sampler438_verbatim448 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ)
    (W T X : Finset G) (δs rankBd : ℝ) :
    Sampler438 Γj ρj W T X δs rankBd ↔
      ∀ x₀ ∈ X, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 - δs) * rowAvg438 W T x₀ ≤ density438 W (bohrSet Γ' ρ') :=
  Iff.rfl

/-! ## §1. Translation identities for `dens127` / `density438` -/

theorem hinj_sub_right448 (x' : G) :
    Function.Injective (fun b : G => b - x') := by
  intro a b hab
  have h := congrArg (· + x') hab
  simpa using h

theorem hinj_add_left448 (c : G) :
    Function.Injective (fun b : G => c + b) := by
  intro a b hab
  exact add_left_cancel hab

theorem card_image_sub448 (B : Finset G) (x' : G) :
    (B.image (fun b : G => b - x')).card = B.card :=
  Finset.card_image_of_injective _ (hinj_sub_right448 x')

theorem card_image_add448 (B : Finset G) (c : G) :
    (B.image (fun b : G => c + b)).card = B.card :=
  Finset.card_image_of_injective _ (hinj_add_left448 c)

/-- **Recentred density (exact).**
`dens127 W B x' = |W ∩ (x'+B)|/|B| = |(W-x') ∩ B|/|B|
= density438 (W-x') B`: common translation by `-x'` of the pair
`(W, x'+B)`. -/
theorem dens127_eq_density438_image_sub448 (W B : Finset G) (x' : G) :
    dens127 W B x' = density438 (W.image (fun w => w - x')) B := by
  have hset : (W.image (fun w : G => w - x')) ∩ B =
      (W ∩ B.image (fun b => x' + b)).image (fun w => w - x') := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyW, hyB⟩ := Finset.mem_inter.mp hy
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hyW
      refine Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hwW, ?_⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨w - x', hyB, by abel⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hzW, hzB⟩ := Finset.mem_inter.mp hz
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hzB
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨x' + b, hzW, rfl⟩
      · have heq : (x' + b) - x' = b := by abel
        rw [heq]
        exact hbB
  unfold dens127 d127 density438
  rw [hset, Finset.card_image_of_injective _ (hinj_sub_right448 x')]

/-- **`dens127_translate448` (corrected form).**
`dens127 W B x' = dens127 (W.image (·-x')) B 0`.
(The assignment's literal LHS `dens127 W (B.image (·-x')) x'` is
the next lemma instead; the literal equality is false — see report.) -/
theorem dens127_translate448 (W B : Finset G) (x' : G) :
    dens127 W B x' = dens127 (W.image (fun w => w - x')) B 0 :=
  calc dens127 W B x' = density438 (W.image (fun w => w - x')) B :=
        dens127_eq_density438_image_sub448 W B x'
    _ = dens127 (W.image (fun w => w - x')) B 0 :=
        (dens127_zero_eq_density442 _ _).symm

/-- The assignment's literal left-hand side, correctly evaluated:
`x' + (B - x') = B`, so
`dens127 W (B.image (·-x')) x' = dens127 W B 0 = density438 W B`. -/
theorem dens127_image_sub_eq448 (W B : Finset G) (x' : G) :
    dens127 W (B.image (fun b => b - x')) x' = density438 W B := by
  have himg : (B.image (fun b : G => b - x')).image (fun b => x' + b) = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      have heq : x' + (b - x') = b := by abel
      rw [heq]
      exact hb
    · intro hy
      exact Finset.mem_image.mpr
        ⟨y - x', Finset.mem_image.mpr ⟨y, hy, rfl⟩, by abel⟩
  unfold dens127 d127 density438
  rw [himg, card_image_sub448]

/-- Density in the translate `x'+B` (centre `0` form):
`density438 W (B.image (x'+·)) = dens127 W B x'`. -/
theorem density438_image_add448 (W B : Finset G) (x' : G) :
    density438 W (B.image (fun b => x' + b)) = dens127 W B x' := by
  unfold density438 dens127 d127
  rw [card_image_add448]

/-- `density438` is invariant under a common translation of both sets. -/
theorem density438_image_sub448 (W B : Finset G) (x' : G) :
    density438 (W.image (fun w => w - x')) (B.image (fun b => b - x')) =
      density438 W B := by
  have hinj := hinj_sub_right448 x'
  have hset : (W.image (fun w : G => w - x')) ∩
        (B.image (fun b : G => b - x')) =
      (W ∩ B).image (fun w => w - x') := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyW, hyB⟩ := Finset.mem_inter.mp hy
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hyW
      obtain ⟨b, hbB, hb_eq⟩ := Finset.mem_image.mp hyB
      have hbw : b = w := by
        have h := congrArg (· + x') hb_eq
        simpa using h
      have hbB' : w ∈ B := by rw [← hbw]; exact hbB
      exact Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hwW, hbB'⟩, rfl⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hzW, hzB⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨z, hzW, rfl⟩,
         Finset.mem_image.mpr ⟨z, hzB, rfl⟩⟩
  unfold density438
  rw [hset, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]

/-- **Recentring identity `recentre448`.**  Density at centre `x'`
in the original ambient = `density438` of the `-x'`-translated
data = `density438` in the `x'`-translated Bohr set.  Exact, no loss. -/
theorem recentre448 (W B : Finset G) (x' : G) :
    dens127 W B x' = density438 (W.image (fun w => w - x')) B ∧
    dens127 W B x' = density438 W (B.image (fun b => x' + b)) :=
  ⟨dens127_eq_density438_image_sub448 W B x',
   (density438_image_add448 W B x').symm⟩

/-! ## §2. Bohr sets centred at `c`: `bohrSetAt448` -/

/-- Bohr set centred at `c`: the translate `c + Bohr(Γ,ρ)`,
`{y | ∀ ψ ∈ Γ, ‖ψ(y-c) - 1‖ ≤ ρ}`. -/
noncomputable def bohrSetAt448 (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (c : G) : Finset G :=
  (bohrSet Γ ρ).image (fun b => c + b)

theorem mem_bohrSetAt448 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {c y : G} :
    y ∈ bohrSetAt448 Γ ρ c ↔ ∀ ψ ∈ Γ, ‖ψ (y - c) - 1‖ ≤ ρ := by
  constructor
  · intro hy ψ hψ
    unfold bohrSetAt448 at hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hb1 := (mem_bohrSet.mp hb) ψ hψ
    have heq : c + b - c = b := by abel
    rw [heq]
    exact hb1
  · intro hy
    unfold bohrSetAt448
    refine Finset.mem_image.mpr ⟨y - c, ?_, by abel⟩
    rw [mem_bohrSet]
    exact hy

/-- The assignment's translate `Bohr.image (·-x')` is the Bohr set
centred at `-x'`: `bohrSetAt448 Γ ρ (-x')`. -/
theorem bohrSetAt448_neg_eq_image_sub448
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x' : G) :
    bohrSetAt448 Γ ρ (-x') = (bohrSet Γ ρ).image (fun b => b - x') := by
  ext y
  constructor
  · intro hy
    unfold bohrSetAt448 at hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨b, hb, by abel⟩
  · intro hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    unfold bohrSetAt448
    exact Finset.mem_image.mpr ⟨b, hb, by abel⟩

/-- `bohr_translate448`: `(bohrSet Γ ρ).image (·-x')`
`= {y | ∀ ψ ∈ Γ, ‖ψ(y+x') - 1‖ ≤ ρ}` (filter form). -/
theorem bohr_translate448 (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x' : G) :
    (bohrSet Γ ρ).image (fun b => b - x') =
      Finset.univ.filter (fun y => ∀ ψ ∈ Γ, ‖ψ (y + x') - 1‖ ≤ ρ) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩ ψ hψ
    have hb1 := (mem_bohrSet.mp hb) ψ hψ
    have heq : b - x' + x' = b := by abel
    rw [heq]
    exact hb1
  · intro hy
    exact ⟨y + x', mem_bohrSet.mpr hy, by abel⟩

theorem card_bohrSetAt448 (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (c : G) :
    (bohrSetAt448 Γ ρ c).card = (bohrSet Γ ρ).card := by
  unfold bohrSetAt448
  exact card_image_add448 _ _

/-- Centre-`c` density in the centred Bohr set is `dens127` at `c`. -/
theorem density438_bohrSetAt448 (W : Finset G)
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (c : G) :
    density438 W (bohrSetAt448 Γ ρ c) = dens127 W (bohrSet Γ ρ) c := by
  unfold density438 dens127 d127 bohrSetAt448
  rw [card_image_add448]

theorem bohrSetAt448_subset448 {Γ Γ' : Finset (AddChar G ℂ)} {ρ ρ' : ℝ}
    {c : G} (hΓ : Γ ⊆ Γ') (hρ : ρ' ≤ ρ) :
    bohrSetAt448 Γ' ρ' c ⊆ bohrSetAt448 Γ ρ c := by
  unfold bohrSetAt448
  exact Finset.image_subset_image (bohrSet_subset438 hΓ hρ)

/-- Bohr recentring: `dens127` at centre `x'` = recentred
`density438` = `density438` in `bohrSetAt448 Γ ρ x'`. -/
theorem dens127_bohr_recentre448 (W : Finset G)
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x' : G) :
    dens127 W (bohrSet Γ ρ) x' =
        density438 (W.image (fun w => w - x')) (bohrSet Γ ρ) ∧
    dens127 W (bohrSet Γ ρ) x' = density438 W (bohrSetAt448 Γ ρ x') :=
  ⟨dens127_eq_density438_image_sub448 W _ x',
   (density438_bohrSetAt448 W Γ ρ x').symm⟩

/-- **Corrected per-endpoint density `γ_j`.**
`gamma448 W Γ ρ c := dens127 W (bohrSet Γ ρ) c`
(= `density438 W (bohrSetAt448 Γ ρ c)`; note `bohrSet Γ ρ` is the
`dens127` argument, the counted set is its `c`-translate — using
`bohrSetAt448` as the `dens127` argument would double-translate). -/
noncomputable def gamma448 (W : Finset G) (Γ : Finset (AddChar G ℂ))
    (ρ : ℝ) (c : G) : ℝ :=
  dens127 W (bohrSet Γ ρ) c

theorem gamma448_eq448 (W : Finset G) (Γ : Finset (AddChar G ℂ))
    (ρ : ℝ) (c : G) :
    gamma448 W Γ ρ c = density438 W (bohrSetAt448 Γ ρ c) :=
  (density438_bohrSetAt448 W Γ ρ c).symm

/-- Initial centre `c = 0`: `gamma448` is `density438` at `0`
(the Sub447 `gamma442` initial form `|W_j|/|B_j|` when `W_j ⊆ B_j`). -/
theorem gamma448_zero448 (W : Finset G) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    gamma448 W Γ ρ 0 = density438 W (bohrSet Γ ρ) :=
  dens127_zero_eq_density442 W _

/-! ## §3. `Sampler438c448`: `Sampler438` at an existential centre -/

/-- **Sampler438c448.**  `Sampler438` (Sub439) verbatim, except the
transfer conclusion is `dens127` at an existential centre `c`
(equivalently `density438 W (bohrSetAt448 Γ' ρ' c)`, equivalently
the recentred `density438 (W-c) (bohrSet Γ' ρ')`).  Data
`W, T, X` are **not** translated. -/
def Sampler438c448 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ)
    (W T X : Finset G) (δs rankBd : ℝ) : Prop :=
  ∀ x₀ ∈ X, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
    Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
    bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
    ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
    (1 - δs) * rowAvg438 W T x₀ ≤ dens127 W (bohrSet Γ' ρ') c

theorem sampler438c448_of_sampler438 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs rankBd : ℝ}
    (h : Sampler438 Γj ρj W T X δs rankBd) :
    Sampler438c448 Γj ρj W T X δs rankBd := by
  intro x₀ hx₀
  obtain ⟨Γ', ρ', h1, h2, h3, h4, h5, h6, h7⟩ := h x₀ hx₀
  refine ⟨Γ', ρ', 0, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [dens127_zero_eq_density442]
  exact h7

/-- `Sampler438c448` in `bohrSetAt448`/`density438` form. -/
theorem sampler438c448_at_iff448 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs rankBd : ℝ} :
    Sampler438c448 Γj ρj W T X δs rankBd ↔
      ∀ x₀ ∈ X, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 - δs) * rowAvg438 W T x₀ ≤
          density438 W (bohrSetAt448 Γ' ρ' c) := by
  constructor
  · intro h x₀ hx₀
    obtain ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩ := h x₀ hx₀
    refine ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [density438_bohrSetAt448]
    exact h7
  · intro h x₀ hx₀
    obtain ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩ := h x₀ hx₀
    refine ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [density438_bohrSetAt448] at h7
    exact h7

/-! ## §4. What `sampler442` does and does not give at a centre -/

/-- **Centred gain form of `Gain442` (`sampler442` conclusion).**
Same regular sub-Bohr data as `Gain442`, conclusion displayed in
all three equivalent forms: `dens127` at `x'`, recentred
`density438 (W-x') B'`, and `density438 W (bohrSetAt448 Γ' ρ' x')`
(= `gamma448 W Γ' ρ' x'`).  Quantitative factor
`(1 + εdef*δc/(2*Llog))` on `density438 W (bohrSet Γ ρ)`. -/
def GainCentre448 {r : ℕ} (γc : Fin r → AddChar G ℂ) (ρ : ℝ) (W : Finset G)
    (εdef δc Llog pA5 εA5 : ℝ) (rA5 : ℕ) : Prop :=
  ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (x' : G),
    (Finset.univ.image γc) ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
    IsRegularBohr Γ' ρ' ∧
    bohrSet Γ' ρ' ⊆ bohrSet (Finset.univ.image γc) ρ ∧
    ((Γ'.card : ℝ) ≤ ((Finset.univ.image γc).card : ℝ) + 1) ∧
    ((Γ'.card : ℝ) ≤ ((Finset.univ.image γc).card : ℝ) +
      rankBd442 pA5 εA5 rA5) ∧
    density438 W (bohrSet (Finset.univ.image γc) ρ) *
        (1 + εdef * δc / (2 * Llog)) ≤
      dens127 W (bohrSet Γ' ρ') x' ∧
    density438 W (bohrSet (Finset.univ.image γc) ρ) *
        (1 + εdef * δc / (2 * Llog)) ≤
      density438 (W.image (fun w => w - x')) (bohrSet Γ' ρ') ∧
    density438 W (bohrSet (Finset.univ.image γc) ρ) *
        (1 + εdef * δc / (2 * Llog)) ≤
      density438 W (bohrSetAt448 Γ' ρ' x') ∧
    density438 W (bohrSet (Finset.univ.image γc) ρ) *
        (1 + εdef * δc / (2 * Llog)) ≤
      gamma448 W Γ' ρ' x'

theorem gain442_to_centred448 {r : ℕ} {γc : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W : Finset G} {εdef δc Llog pA5 εA5 : ℝ} {rA5 : ℕ}
    (hGain : Gain442 γc ρ W εdef δc Llog pA5 εA5 rA5) :
    GainCentre448 γc ρ W εdef δc Llog pA5 εA5 rA5 := by
  obtain ⟨χ, _τ, ρ', x', _hact, _hτpos, _hτ14, _hcoeff, _hτb, hρpos, hρle,
    _hge, _hle2, hreg, hsub, hrank1, hrankBd, _hdenseτ, hquant⟩ := hGain
  refine ⟨insert χ (Finset.univ.image γc), ρ', x',
    Finset.subset_insert χ _, hρpos, hρle, hreg, hsub, hrank1, hrankBd,
    hquant, ?_, ?_, ?_⟩
  · rw [← dens127_eq_density438_image_sub448]
    exact hquant
  · rw [density438_bohrSetAt448]
    exact hquant
  · unfold gamma448
    exact hquant

/-- **`sampler442` ⇒ centred gain, modulo `Pair442`** (Sub443
hypotheses verbatim).  This is the exact centre form of
`sampler442`'s conclusion; it is a γ-gain, not the
rowAvg-transfer `Sampler438c448` (see next theorem). -/
theorem sampler442_centred448 {r : ℕ} {γc : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γc) ρ)
    (hdpos : 0 < ((Finset.univ.image γc).card : ℝ))
    {W T X : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γc) ρ)
    {εdef δc Llog pA5 εA5 : ℝ} {rA5 : ℕ}
    (hLlog : 0 < Llog) (hpA5 : 0 ≤ pA5) (hεA5 : 0 < εA5)
    (hpair : Pair442 γc ρ W T X εdef δc Llog)
    {x₀ : G} (hx₀ : x₀ ∈ X)
    (hdefect : (1 + εdef) *
        density438 W (bohrSet (Finset.univ.image γc) ρ) ≤
      rowAvg438 W T x₀) :
    GainCentre448 γc ρ W εdef δc Llog pA5 εA5 rA5 :=
  gain442_to_centred448
    (sampler442 hρ0 hρ2 hreg hdpos hW hWsub hLlog hpA5 hεA5
      hpair hx₀ hdefect)

/-- **Obstruction: γ-gain inequalities do not imply the transfer.**
Real numbers satisfying the defect `(1+εdef)γ ≤ row`, the γ-gain
`factor·γ ≤ dens`, and ranges, but not `(1-δs)·row ≤ dens`.
Hence `sampler442`/`Gain442` alone cannot yield `Sampler438c448`
(the centred transfer) without extra input bounding `row` by
`O(γ)`; the centre mismatch is fixable definitionally, the
gain-vs-transfer mismatch is not. -/
theorem gain_inequalities_not_transfer448 :
    ∃ γ row dens δs εdef factor : ℝ,
      0 < γ ∧ γ ≤ 1 ∧ 0 ≤ row ∧ row ≤ 1 ∧ (1 + εdef) * γ ≤ row ∧
      factor * γ ≤ dens ∧ dens ≤ 1 ∧ ¬ (1 - δs) * row ≤ dens :=
  ⟨1 / 100, 1, 3 / 200, 1 / 10, 1, 3 / 2, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num⟩

/-! ## §5. Centred sampler gains modulo `Sampler438c448`

Copied from Sub444 (`sampler_gain_generic442`, `c2_gain442`,
`g2k_gain442`): Sub444 uses `density438 W (bohrSet Γ' ρ')` only as
an opaque real transferred by `Sampler438` — no unfold of
`density438` occurs in those proofs (grep: only the standalone
`density438_le_one442` unfolds it).  Replacing the transfer RHS by
`dens127 W (bohrSet Γ' ρ') c` and adding the existential centre
`c` to the conclusions therefore goes through verbatim. -/

theorem sampler_gain_generic448 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs rankBd : ℝ} {p s : ℕ}
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p) (hs : 0 < s) (hps : (p : ℝ) ≤ (s : ℝ))
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ s))
    (hsamp : Sampler438c448 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (s : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      (1 + Real.log 2 * (p : ℝ) / (16 * (s : ℝ))) * γd ≤
        dens127 W (bohrSet Γ' ρ') c := by
  obtain ⟨x₀, hx₀, hrow⟩ := exists_high_row438 hX hmom
  have hE0 : 0 ≤ rowAvg438 W T x₀ / γd :=
    div_nonneg (rowAvg438_nonneg W T x₀) hγpos.le
  have hgain := gain_root438 hp16 hs hE0 hrow
  set u : ℝ := Real.log 2 * (p : ℝ) / (8 * (s : ℝ)) with hudef
  set E : ℝ := rowAvg438 W T x₀ / γd with hEdef
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hu1 : u ≤ 1 := by
    rw [hudef, div_le_one (by positivity : (0 : ℝ) < 8 * (s : ℝ))]
    calc Real.log 2 * (p : ℝ) ≤ 1 * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hlog2le (by linarith [hpR])
      _ = (p : ℝ) := one_mul _
      _ ≤ (s : ℝ) := hps
      _ ≤ 8 * (s : ℝ) := by nlinarith [hsR.le]
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hγE : γd * (1 + u) < rowAvg438 W T x₀ := by
    have h1 : γd * (1 + u) < γd * E := mul_lt_mul_of_pos_left hgain hγpos
    have h2 : γd * E = rowAvg438 W T x₀ := by
      rw [hEdef, mul_div_cancel₀ _ hγpos.ne']
    linarith [h1, h2.le]
  obtain ⟨Γ', ρ', c, hΓsub, hρpos, hρle, hreg, hBsub, hrank, htrans⟩ :=
    hsamp x₀ hx₀
  refine ⟨Γ', ρ', c, hΓsub, hρpos, hρle, hreg, hBsub, hrank, ?_⟩
  have hδ4 : δs ≤ u / 4 := by
    have heq : Real.log 2 * (p : ℝ) / (32 * (s : ℝ)) = u / 4 := by
      rw [hudef]; field_simp [hsR.ne']; ring
    rwa [heq] at hδs
  have h1δ : (0 : ℝ) ≤ 1 - δs := by linarith [hδ4, hu1]
  have hstep : (1 - δs) * (γd * (1 + u)) ≤ dens127 W (bohrSet Γ' ρ') c :=
    le_trans (mul_le_mul_of_nonneg_left hγE.le h1δ) htrans
  have hhalf : (1 : ℝ) + u / 2 ≤ (1 - δs) * (1 + u) := by
    have hge : (1 - u / 4) * (1 + u) ≤ (1 - δs) * (1 + u) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [hu0])
      linarith [hδ4]
    refine le_trans ?_ hge
    have hprod : (0 : ℝ) ≤ u * (1 - u) / 4 :=
      div_nonneg (mul_nonneg hu0 (by linarith [hu1])) (by norm_num)
    nlinarith [hprod]
  have heq : Real.log 2 * (p : ℝ) / (16 * (s : ℝ)) = u / 2 := by
    rw [hudef]; field_simp [hsR.ne']; ring
  calc (1 + Real.log 2 * (p : ℝ) / (16 * (s : ℝ))) * γd
      = (1 + u / 2) * γd := by rw [heq]
    _ ≤ ((1 - δs) * (1 + u)) * γd :=
        mul_le_mul_of_nonneg_right hhalf hγpos.le
    _ = (1 - δs) * (γd * (1 + u)) := by ring
    _ ≤ dens127 W (bohrSet Γ' ρ') c := hstep

/-- **C2 gain at a centre modulo `Sampler438c448`**
(Sub444 `c2_gain442` with centre; factor `(1 + (log2/32)/(9216k²))`). -/
theorem c2_gain448 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs rankBd : ℝ} {p k : ℕ}
    (hk : 0 < k)
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ ((9216 * k ^ 2) * (p + 1))))
    (hsamp : Sampler438c448 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        dens127 W (bohrSet Γ' ρ') c := by
  have hdpos : 1 ≤ 9216 * k ^ 2 := by
    have h : 0 < k ^ 2 := Nat.pow_pos hk
    omega
  have hspos : 0 < (9216 * k ^ 2) * (p + 1) :=
    Nat.mul_pos (by omega) (by omega)
  have hps : (p : ℝ) ≤ (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ) := by
    have hseq : (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ) =
        (9216 * (k : ℝ) ^ 2) * ((p : ℝ) + 1) := by push_cast; ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hd1 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
      have hknn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := pow_nonneg (Nat.cast_nonneg k) 2
      nlinarith [hk1, hknn]
    have hpnn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [hseq]
    calc (p : ℝ) = 1 * (p : ℝ) := (one_mul _).symm
      _ ≤ (9216 * (k : ℝ) ^ 2) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hd1 hpnn
      _ ≤ (9216 * (k : ℝ) ^ 2) * ((p : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hpnn])
            (le_trans zero_le_one hd1)
  obtain ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩ :=
    sampler_gain_generic448 hX hT hγpos hγ1 hp16 hspos hps hmom hsamp hδs
  refine ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, ?_⟩
  have hdcast : (((9216 * k ^ 2 : ℕ) : ℝ)) = 9216 * (k : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hgd := gain_d438 (d := 9216 * k ^ 2)
    (s := (9216 * k ^ 2) * (p + 1)) (p := p) rfl hdpos (by omega)
  have hfacle : (1 : ℝ) + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2) ≤
      1 + Real.log 2 * (p : ℝ) /
        (16 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ)) := by
    have heq : (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2) =
        Real.log 2 / (32 * (((9216 * k ^ 2 : ℕ) : ℝ))) := by
      rw [hdcast, div_div]
    rw [heq]
    linarith [hgd]
  calc γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))
      = (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) * γd := by ring
    _ ≤ (1 + Real.log 2 * (p : ℝ) /
          (16 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) * γd :=
        mul_le_mul_of_nonneg_right hfacle hγpos.le
    _ ≤ dens127 W (bohrSet Γ' ρ') c := h7

/-- **G2k gain at a centre modulo `Sampler438c448`**
(Sub444 `g2k_gain442` with centre; factor `(1 + (log2/32)/k)`). -/
theorem g2k_gain448 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs rankBd : ℝ} {p k : ℕ}
    (hk : 1 ≤ k)
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ (k * p)))
    (hsamp : Sampler438c448 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * ((k * p : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        dens127 W (bohrSet Γ' ρ') c := by
  have hspos : 0 < k * p := Nat.mul_pos (by omega) (by omega)
  have hps : (p : ℝ) ≤ ((k * p : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpnn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    calc (p : ℝ) = 1 * (p : ℝ) := (one_mul _).symm
      _ ≤ (k : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hk1 hpnn
  obtain ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩ :=
    sampler_gain_generic448 hX hT hγpos hγ1 hp16 hspos hps hmom hsamp hδs
  refine ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, ?_⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have heq : Real.log 2 * (p : ℝ) / (16 * ((k * p : ℕ) : ℝ)) =
      Real.log 2 / (16 * (k : ℝ)) := by
    rw [Nat.cast_mul]
    field_simp [hkR.ne', hpR.ne']
  have hfac : (1 : ℝ) + (Real.log 2 / 32) / (k : ℝ) ≤
      1 + Real.log 2 * (p : ℝ) / (16 * ((k * p : ℕ) : ℝ)) := by
    rw [heq, div_div]
    have h16le : (16 : ℝ) * (k : ℝ) ≤ 32 * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) hkR.le
    have hle : Real.log 2 / (32 * (k : ℝ)) ≤ Real.log 2 / (16 * (k : ℝ)) :=
      div_le_div_of_nonneg_left hlog2.le (mul_pos (by norm_num) hkR) h16le
    linarith
  calc γd * (1 + (Real.log 2 / 32) / (k : ℝ))
      = (1 + (Real.log 2 / 32) / (k : ℝ)) * γd := by ring
    _ ≤ (1 + Real.log 2 * (p : ℝ) / (16 * ((k * p : ℕ) : ℝ))) * γd :=
        mul_le_mul_of_nonneg_right hfac hγpos.le
    _ ≤ dens127 W (bohrSet Γ' ρ') c := h7

/-! ## §6. Row endpoint gain (already centred in Sub444) -/

/-- **Row endpoint gain modulo `Cor438`, centred form**
(Sub444 `row_endpoint_gain442` verbatim; its conclusion was
already `dens127 … x'`, no `density438`-at-`0` use). -/
theorem row_endpoint_gain448 {ε δc : ℝ} (hCor : Cor438 (G := G) ε δc)
    {r : ℕ} (γch : Fin r → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γch) ρ)
    (hdpos : 0 < ((Finset.univ.image γch).card : ℝ))
    {W X' T C : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hC : C.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γch) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γch) ρ) (hTsub : T ⊆ C)
    {α : ℝ} (hα : 0 < α)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hε : 0 < ε) (hδcpos : 0 < δc) (hTdens : δc ≤ (T.card : ℝ) / (C.card : ℝ))
    (hDisc : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then
          (((W.card : ℝ) /
            ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε) :
    ∃ E, ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (E = W ∨ E = X') ∧ (∃ y ∈ coordKer γch, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ ε * δc ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr (insert χ (Finset.univ.image γch)) ρ' ∧
      (insert χ (Finset.univ.image γch)).card ≤
        (Finset.univ.image γch).card + 1 ∧
      α ≤ (E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ) ∧
      ((E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)) *
          (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' ∧
      α * (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' := by
  obtain ⟨E, hEcases, χ, τE, ρ', x', hact, hτpos, hτ14, _hcoeff, hτb,
    hρpos, hρle, _hρge, _hρle2, hreg', hrank, hαE, hdense1, hdense2⟩ :=
    gain438 hCor γch hρ0 hρ2 hreg hdpos hW hX' hT hC hWsub hX'sub hTsub hα
      hWdens hX'dens hε hδcpos hTdens hDisc
  have hEfacnn : (0 : ℝ) ≤ (E.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfac : (1 : ℝ) + ε * δc / 2 ≤ 1 + τE ^ 2 / 2 := by linarith [hτb]
  have hEdense : ((E.card : ℝ) /
        ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)) * (1 + ε * δc / 2) ≤
      dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' :=
    le_trans (mul_le_mul_of_nonneg_left hfac hEfacnn) hdense1
  exact ⟨E, χ, τE, ρ', x', hEcases, hact, hτpos, hτ14, hτb, hρpos, hρle,
    hreg', hrank, hαE, hEdense, hdense2⟩

/-! ## §7. `gain442c448`: Sub444 `gain442` modulo `Sampler438c448` -/

/-- **`gain442c448`.**  Sub444 `gain442` verbatim except:
`Sampler438c448` replaces `Sampler438`, and the C2/G2k conclusions
carry an existential centre `c` with `dens127 W (bohrSet Γ' ρ') c`
in place of `density438 W (bohrSet Γ' ρ')` at `0`.  Row component
unchanged (already centred).  Proof: Sub444's triple
`⟨row, c2, g2k⟩` with the §5 centred gains. -/
theorem gain442c448 {r : ℕ} (γch : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γch) ρ)
    (hdpos : 0 < ((Finset.univ.image γch).card : ℝ))
    {W X' T C : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hC : C.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γch) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γch) ρ) (hTsub : T ⊆ C)
    {α ε δc γd δs rankBd : ℝ}
    (hα : 0 < α)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hε : 0 < ε) (hδcpos : 0 < δc) (hTdens : δc ≤ (T.card : ℝ) / (C.card : ℝ))
    (hDisc : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then
          (((W.card : ℝ) /
            ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε)
    (hCor : Cor438 (G := G) ε δc)
    {k p : ℕ} (hk : 0 < k) (hp16 : 16 ≤ p)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hsamp : Sampler438c448 (Finset.univ.image γch) ρ W T C δs rankBd)
    (hmomC2 : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 C (fun x => (rowAvg438 W T x / γd) ^ ((9216 * k ^ 2) * (p + 1))))
    (hδsC2 : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ)))
    (hmomG2k : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 C (fun x => (rowAvg438 W T x / γd) ^ (k * p)))
    (hδsG2k : δs ≤ Real.log 2 * (p : ℝ) / (32 * ((k * p : ℕ) : ℝ))) :
    (∃ E, ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (E = W ∨ E = X') ∧ (∃ y ∈ coordKer γch, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ ε * δc ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr (insert χ (Finset.univ.image γch)) ρ' ∧
      (insert χ (Finset.univ.image γch)).card ≤
        (Finset.univ.image γch).card + 1 ∧
      α ≤ (E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ) ∧
      ((E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)) *
          (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' ∧
      α * (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x') ∧
    (∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Finset.univ.image γch ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet (Finset.univ.image γch) ρ ∧
      ((Γ'.card : ℝ) ≤ ((Finset.univ.image γch).card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        dens127 W (bohrSet Γ' ρ') c) ∧
    (∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Finset.univ.image γch ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet (Finset.univ.image γch) ρ ∧
      ((Γ'.card : ℝ) ≤ ((Finset.univ.image γch).card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        dens127 W (bohrSet Γ' ρ') c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact row_endpoint_gain448 hCor γch hρ0 hρ2 hreg hdpos hW hX' hT hC
      hWsub hX'sub hTsub hα hWdens hX'dens hε hδcpos hTdens hDisc
  · exact c2_gain448 hk hC hT hγpos hγ1 hp16 hmomC2 hsamp hδsC2
  · exact g2k_gain448 (by omega) hC hT hγpos hγ1 hp16 hmomG2k hsamp hδsG2k

/-- Iteration form of the C2 gain: with
`γd := gamma448 W Γj ρj cj` (centre `cj` per endpoint), the gained
density is `gamma448 W Γ' ρ' c` for the new centre `c` — the
`gamma448` form is preserved with no translation of `W`. -/
theorem gamma448_c2_gain448 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs rankBd : ℝ} {p k : ℕ} {cj : G}
    (hk : 0 < k)
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < gamma448 W Γj ρj cj) (hγ1 : gamma448 W Γj ρj cj ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / gamma448 W Γj ρj cj) ^
        ((9216 * k ^ 2) * (p + 1))))
    (hsamp : Sampler438c448 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      gamma448 W Γj ρj cj * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        gamma448 W Γ' ρ' c := by
  obtain ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩ :=
    c2_gain448 hk hX hT hγpos hγ1 hp16 hmom hsamp hδs
  refine ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, ?_⟩
  unfold gamma448
  exact h7

#print axioms dens127_translate448
#print axioms dens127_image_sub_eq448
#print axioms recentre448
#print axioms bohr_translate448
#print axioms density438_bohrSetAt448
#print axioms sampler438c448_of_sampler438
#print axioms gain442_to_centred448
#print axioms sampler442_centred448
#print axioms gain_inequalities_not_transfer448
#print axioms sampler_gain_generic448
#print axioms c2_gain448
#print axioms g2k_gain448
#print axioms row_endpoint_gain448
#print axioms gain442c448
#print axioms gamma448_c2_gain448

end Erdos787Analytic.Sub448Recentre
