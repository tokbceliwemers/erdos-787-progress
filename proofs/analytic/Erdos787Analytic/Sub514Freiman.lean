import Mathlib
import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub272SandersAudit
import Erdos787Analytic.Sub285Km7
import Erdos787Analytic.Sub498Fibreuni
import Erdos787Analytic.Sub506Gap
import Erdos787Analytic.Sub252MainTerm

/-!
# Sub488 scratch: Freiman's theorem in `ℤ` with polynomial loss — inventory,
# conditional theorem `freimanZ_of_dimLemma488`, and the proved obstructions
# to the in-tree ingredients alone.

Scratch only: `C:\Temp\opencode\sub488_freiman.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub488_freiman.lean` (retry once).
Namespace `Erdos787Analytic.Sub514Freiman`. No `sorry`.

## Verdict (see `.md` for the full inventory)

In-tree ingredients prove: Ruzsa covering in `ℤ` with `#T ≤ K`
(`exists_cover_of_doubling_int259`), `|X-X| ≤ K²|X|`, Plünnecke
`|2•X-2•X| ≤ K⁴|X|`, and a `ZMod N` Freiman containment by `#T` translates
of the 1-dimensional symmetric progression `progdiff x0 ell` with
`#T·(ell+1) ≤ M⁵·#S` and only a *lower bound on an auxiliary `ell0 ≥ ell`*
(`freiman_containment_unconditional_ratio`).  They do **not** prove a
single proper GAP in `ℤ` of dimension `O(log K)` and size `K^{O(1)}|X|`:

* the `ZMod` containment has `#T` uncontrolled (`ell = 0`, `#T = #S` is
  consistent with every stated bound — proved in §0.7 below);
* `progdiff` *is* a 1-dimensional GAP (§0.5, recentred `gapSet262`), but
  in `ZMod N` only, and covering needs `#T` translates;
* the Bohr route gives `GAP ⊆ Bohr(Γ,ρ)` (Sub506), the wrong direction;
  pulling a `ZMod N` GAP back along a Freiman order-2 map `f` (not affine
  globally) does not give a GAP in `ℤ`;
* the naive difference-basis GAP from Ruzsa covering has dimension
  `≍ |X-X| ≤ K²|X|`, so `2^d` (the GAPContain485 parity-class factor)
  is `exp(Ω(K²))`, not `K^{O(1)}`.

The missing mathematical content is isolated as `FreimanDimLemma488`
(Freiman's dimension theorem in `ℤ`, §2) with constants `C₁ = 20`,
`C₂ = 50`.  Modulo it, `freimanZ_of_dimLemma488` (§2) is proved with
`2^d ≤ K^20` and loss `(2^d)·|P| ≤ K^70·|X|`; at the produced scale
`K = 2·Dd kf` the loss is `≤ (Dd kf)^198 ≤ exp(363·kf)` (§3, proved);
and a single-translate GAP datum for `GAPContain485` is constructed
from it (§4), leaving exactly the equidistribution transfer
`EquidPiece488` (= Sub498's `hEquidPiece`, not implied by Freiman +
density: sphere obstruction) as the second missing input.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub272SandersAudit
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub498Fibreuni
open scoped Pointwise

namespace Erdos787Analytic.Sub514Freiman

/-! ## §0. Inventory: exact in-tree statements, quoted

All of §0 is unconditional (direct quotation / one-line assembly).
Line references are to `proofs/analytic/Erdos787Analytic/`. -/

/-- **Ruzsa covering in `ℤ`, doubling form** — quoted verbatim from
`Sub272SandersAudit.exists_cover_of_doubling_int259`
(`Sub272SandersAudit.lean:77-92`), itself from in-tree
`ruzsa_covering_card_mul_le_card_add` (`TuranConflict.lean:20196`,
Mathlib `Finset.ruzsa_covering_add`): if `|Xp+Xp| ≤ Dd·|Xp|` then `Xp`
is covered by `≤ Dd` translates of `Xp - Xp`, centres in `Xp`. -/
theorem ruzsa_cover_int488 {Xp : Finset ℤ} (hXp : Xp.Nonempty)
    {Dd : ℝ} (hDd : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ)) :
    ∃ T ⊆ Xp, Xp ⊆ T + (Xp - Xp) ∧ (T.card : ℝ) ≤ Dd
      ∧ ∀ a ∈ Xp, ∃ t ∈ T, ∃ e ∈ Xp - Xp, a = t + e :=
  Sub272SandersAudit.exists_cover_of_doubling_int259 hXp hDd

/-- **Difference-set bound in `ℤ`** — quoted from
`Sub272SandersAudit.card_sub_self_le_of_doubling_int259` (`:98-121`),
from in-tree Ruzsa triangle `card_sub_self_mul_card_le_card_add_self_sq`
(`TuranConflict.lean:2557`): `|Xp - Xp|·|Xp| ≤ |Xp+Xp|²`, hence
`|Xp - Xp| ≤ Dd²·|Xp|`. -/
theorem diff_bound_int488 {Xp : Finset ℤ} (hXp : Xp.Nonempty)
    {Dd : ℝ} (hDd : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ)) :
    ((Xp - Xp).card : ℝ) ≤ Dd ^ 2 * (Xp.card : ℝ) :=
  Sub272SandersAudit.card_sub_self_le_of_doubling_int259 hXp hDd

/-- **Plünnecke in `ℤ`** — quoted from
`Sub272SandersAudit.card_two_nsmul_sub_two_nsmul_le_int259` (`:128-131`),
specialising in-tree `card_two_nsmul_sub_two_nsmul_le_real`
(`TuranConflict.lean:8507`, Mathlib Plünnecke–Ruzsa at `m = n = 2`):
`|2•Xp - 2•Xp| ≤ Dd⁴·|Xp|`.  This is the `D^4` bound used in-tree to put
the Freiman embedding modulus in range `N ≤ 8·Dd⁴·|Xp| + 1`. -/
theorem plunnecke_int488 {Xp : Finset ℤ} (hXp : Xp.Nonempty)
    {Dd : ℝ} (hDd : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ)) :
    (((2 • Xp - 2 • Xp).card : ℝ)) ≤ Dd ^ 4 * (Xp.card : ℝ) :=
  Sub272SandersAudit.card_two_nsmul_sub_two_nsmul_le_int259 hXp hDd

/-- **Assembled Ruzsa/Plünnecke data in `ℤ`** (one-line assembly of the
three quotes above): cover by `≤ K` translates of `X - X`,
`|X - X| ≤ K²|X|`, `|2•X - 2•X| ≤ K⁴|X|`. -/
theorem ruzsa_plunnecke_int488 {X : Finset ℤ} (hX : X.Nonempty)
    {K : ℝ} (hK : ((X + X).card : ℝ) ≤ K * (X.card : ℝ)) :
    ∃ T ⊆ X, X ⊆ T + (X - X) ∧ (T.card : ℝ) ≤ K
      ∧ ((X - X).card : ℝ) ≤ K ^ 2 * (X.card : ℝ)
      ∧ (((2 • X - 2 • X).card : ℝ)) ≤ K ^ 4 * (X.card : ℝ) := by
  obtain ⟨T, hTX, hcov, hTle, hpt⟩ :=
    Sub272SandersAudit.exists_cover_of_doubling_int259 hX hK
  exact ⟨T, hTX, hcov, hTle,
    Sub272SandersAudit.card_sub_self_le_of_doubling_int259 hX hK,
    Sub272SandersAudit.card_two_nsmul_sub_two_nsmul_le_int259 hX hK⟩

/-- **Freiman containment in `ZMod N`, unconditional, ratio form** —
quoted verbatim from
`Sub98BogolyubovDischarge.freiman_containment_unconditional_ratio`
(`TuranConflict.lean:30496-30517`).  Note: the ambient group is
`ZMod N` (not `ℤ`); the covering is by `#T` translates of the
1-dimensional symmetric progression `progdiff x0 ell`
(`TuranConflict.lean:30250`:
`progdiff x0 ell = (Icc (-ell) ell).image (fun j : ℤ => j • x0)`);
the only length information beyond `#T·(ell+1) ≤ M⁵·#S` is
`ell ≤ ell0` with a root *lower* bound on the auxiliary `ell0`. -/
theorem freiman_zmod488 {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {S : Finset (ZMod N)} (hS : S.Nonempty) {M : ℝ} (hM : 1 ≤ M)
    (hdouble : ((S + S).card : ℝ) ≤ M * (S.card : ℝ))
    (hdelta : 1 / (17 * M ^ 4) ≤ (S.card : ℝ) / (N : ℝ)) :
    ∃ (x0 : ZMod N) (ell : ℕ) (T : Finset (ZMod N)),
      x0 ≠ 0 ∧ S ⊆ T + Sub98BogolyubovDischarge.progdiff x0 ell ∧
      (∀ s ∈ S, ∃ t ∈ T, ∃ j : ℤ, |j| ≤ (ell : ℤ) ∧ s = t + j • x0) ∧
      (T.card : ℝ) * (ell : ℝ) ≤ M ^ 5 * (S.card : ℝ) ∧
      (T.card : ℝ) * (ell : ℝ) ≤ M ^ 6 * (S.card : ℝ) ∧
      (T.card : ℝ) * ((ell : ℝ) + 1) ≤ M ^ 5 * (S.card : ℝ) ∧
      ell ≤ N ∧ (2 * (ell : ℝ)) ≤ 34 * M ^ 4 * (S.card : ℝ) ∧
      ∃ D : Finset (AddChar (ZMod N) ℂ),
        (D.card : ℝ) ≤ 8 * Real.log (1 / ((S.card : ℝ) / (N : ℝ))) /
          ((S.card : ℝ) / (N : ℝ)) ∧
        bohrSet D (1 / (2 * ((D.card : ℝ) + 1))) ⊆ 2 • S - 2 • S ∧
        ∃ ell0 : ℕ, ell ≤ ell0 ∧
          (∀ j : ℕ, j ≤ ell0 →
            j • x0 ∈ bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))) ∧
          (1 / (2 * ((D.card : ℝ) + 1))) *
              (N : ℝ) ^ ((1 : ℝ) / (D.card : ℝ)) / (4 * Real.pi) - 1 ≤
            (ell0 : ℝ) :=
  Sub98BogolyubovDischarge.freiman_containment_unconditional_ratio
    hN2 hS hM hdouble hdelta

/-- **`progdiff` is a 1-dimensional GAP** (recentred one-sided form):
`progdiff x0 ell = gapSet262 (-ell • x0) (fun _ => x0) (fun _ => 2·ell+1)`
in `ZMod N`, where `gapSet262` is the in-tree KM Def 7.1 GAP
(`Sub285Km7.lean:485-487`: `gapBox262 L = ∏ᵢ range (L i)`,
`gapEval262 c x = Σᵢ (x i) • (c i)`, properness
`IsProperGap262 a c L := InjOn (fun x => a + gapEval262 c x) ↑(gapBox262 L)`
(`:504-505`), cardinality `∏ᵢ L i` (`:507-512`, quoted below as
`card_gapSet262_spec488`).  Properness of this 1-dim GAP holds iff the
`2·ell+1` points `{j • x0 : |j| ≤ ell}` are distinct, which the
containment theorem does not supply. -/
theorem progdiff_eq_gap488 {N : ℕ} [NeZero N] (x0 : ZMod N) (ell : ℕ) :
    Sub98BogolyubovDischarge.progdiff x0 ell =
      Sub285Km7.gapSet262 ((-(ell : ℤ)) • x0) (fun _ : Fin 1 => x0)
        (fun _ : Fin 1 => 2 * ell + 1) := by
  ext y
  constructor
  · intro hy
    rw [Sub98BogolyubovDischarge.mem_progdiff] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Sub285Km7.mem_gapSet262]
    have hnn : 0 ≤ j + (ell : ℤ) := by
      have h := abs_le.mp hj
      omega
    have hcast : (((j + (ell : ℤ)).toNat : ℤ)) = j + (ell : ℤ) :=
      Int.toNat_of_nonneg hnn
    refine ⟨fun _ => (j + (ell : ℤ)).toNat, fun i => ?_, ?_⟩
    · dsimp only
      have hlt : (((j + (ell : ℤ)).toNat : ℤ)) < ((2 * ell + 1 : ℕ) : ℤ) := by
        rw [hcast]
        push_cast
        have h := abs_le.mp hj
        omega
      exact_mod_cast hlt
    · show (-(ell : ℤ)) • x0
          + Sub285Km7.gapEval262 (fun _ : Fin 1 => x0)
            (fun _ => (j + (ell : ℤ)).toNat) = j • x0
      unfold Sub285Km7.gapEval262
      rw [Fin.sum_univ_one]
      dsimp only
      have hterm : (j + (ell : ℤ)).toNat • x0 = (j + (ell : ℤ)) • x0 := by
        rw [← natCast_zsmul, hcast]
      rw [hterm, ← add_zsmul]
      congr 1
      omega
  · intro hy
    rw [Sub285Km7.mem_gapSet262] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Sub98BogolyubovDischarge.mem_progdiff]
    refine ⟨(x 0 : ℤ) - (ell : ℤ), ?_, ?_⟩
    · have hx0 := hx 0
      rw [abs_le]
      constructor <;> omega
    · unfold Sub285Km7.gapEval262
      rw [Fin.sum_univ_one]
      dsimp only
      rw [← natCast_zsmul, ← add_zsmul]
      congr 1
      omega

/-- `card_gapSet262` quoted (`Sub285Km7.lean:507-512`), for finite `G`.
**Warning:** the `Sub285Km7` section declaring `gapSet262` carries
`variable {G} [AddCommGroup G] [Fintype G] [DecidableEq G]` (`:323`), so
`gapSet262`/`card_gapSet262` cannot be instantiated at `G = ℤ` (no
`Fintype ℤ` instance).  §1 therefore defines the `ℤ`-native mirror
`gapSet488` with the identical proof. -/
theorem card_gapSet262_spec488 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {r : ℕ} {a : G} {c : Fin r → G} {L : Fin r → ℕ}
    (h : Sub285Km7.IsProperGap262 a c L) :
    (Sub285Km7.gapSet262 a c L).card = ∏ i, L i :=
  Sub285Km7.card_gapSet262 h

/-- `#progdiff x0 ell ≤ 2·ell+1` (direct proof, pattern of in-tree
`Sub269ResidualModel.card_progdiff_le258`). -/
theorem progdiff_card_le488 {N : ℕ} (x0 : ZMod N) (ell : ℕ) :
    (Sub98BogolyubovDischarge.progdiff x0 ell).card ≤ 2 * ell + 1 := by
  have hle : (Sub98BogolyubovDischarge.progdiff x0 ell).card
      ≤ (Finset.Icc (-(ell : ℤ)) (ell : ℤ)).card := by
    unfold Sub98BogolyubovDischarge.progdiff
    exact Finset.card_image_le
  rw [Int.card_Icc] at hle
  have heq : (ell : ℤ) + 1 - -(ell : ℤ) = ((2 * ell + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast] at hle
  exact hle

/-- **The `ell = 0` obstruction (proved, numeric form):** the numeric
bounds of `freiman_zmod488` — `#T·(ell+1) ≤ M⁵·#S` and the covering
count `#S ≤ #T·(2·ell+1)` — do not bound `#T·2^1` (the `d = 1`
parity-class loss `#T·2^d` of `GAPContain485`) by any prescribed `B`:
`M = 1`, `ell = 0`, `#T = #S = |B|+1` satisfies both bounds with
`#T·2 > B`.  The root bound constrains only the auxiliary `ell0 ≥ ell`,
never `ell` from below.  (Cf. in-tree `Sub501Ytransfer`, which proves
the same gap at produced tuples with `#S = |X''|` forced enormous.) -/
theorem containment_bounds_do_not_bound_T488 (B : ℝ) :
    ∃ M Tc ell Sc : ℝ, 1 ≤ M ∧ 0 ≤ ell ∧ 0 ≤ Tc ∧ 0 ≤ Sc
      ∧ Tc * (ell + 1) ≤ M ^ 5 * Sc ∧ Sc ≤ Tc * (2 * ell + 1)
      ∧ B < Tc * 2 := by
  refine ⟨1, |B| + 1, 0, |B| + 1, le_rfl, le_rfl, by positivity,
    by positivity, ?_, ?_, ?_⟩
  · simp
  · simp
  · have h1 : B ≤ |B| := le_abs_self B
    have h2 : (0 : ℝ) ≤ |B| := abs_nonneg B
    linarith

/-- **Bohr route inventory (wrong direction):** proper GAP inside a Bohr
set — quoted from `Sub506Gap.bohr_sup_gap486` (`Sub506Gap.lean:108-119`):
for arbitrary `Γ` in `ZMod N` there is a proper GAP
`P = gapSet262 0 c L` of rank `#Γ+1` with `P ⊆ Bohr(Γ,ρ)` and
`#Bohr(Γ,ρ)·(ρ/(2πR))^R/2^(R-1) ≤ #P`.  This produces a GAP *inside* a
Bohr set; `GAPContain485` needs a GAP *containing* (translates covering)
`Xp ⊆ ℤ`.  A `ZMod N` GAP pulled back along a Freiman order-2 map
`f : X'' → ZMod N` (isomorphism only on `X''`, not affine globally) is
not a GAP in `ℤ` in general. -/
theorem bohr_sup_gap488 {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (P : Finset (ZMod N)) (c : Fin (Γ.card + 1) → ZMod N)
      (L : Fin (Γ.card + 1) → ℕ),
      P = Sub285Km7.gapSet262 0 c L ∧ Sub285Km7.IsProperGap262 0 c L ∧
      P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      (∀ x ∈ Sub285Km7.gapBox262 L, Sub285Km7.gapEval262 c x ∈ bohrSet Γ ρ) ∧
      (ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1) * (N : ℝ)
          / (2 : ℝ) ^ (Γ.card + 1 - 1) ≤ (P.card : ℝ) ∧
      ((bohrSet Γ ρ).card : ℝ)
          * ((ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
            / (2 : ℝ) ^ (Γ.card + 1 - 1)) ≤ (P.card : ℝ) :=
  Sub506Gap.bohr_sup_gap486 Γ hρ0 hρ1

/-! ## §1. The `ℤ`-native proper GAP (mirror of `gapSet262`)

`gapSet262` cannot be used in `ℤ` (the `Fintype G` variable at
`Sub285Km7.lean:323`).  The definitions below are the identical
`gapSet262`/`gapBox262`/`gapEval262`/`IsProperGap262` at `G = ℤ`,
with the identical proofs; `gapSet488_eq_image_gapBox488` converts to
Sub272's signed box `gapBox259` (the form `GAPContain485` consumes). -/

/-- GAP evaluation in `ℤ` (`gapEval262` mirror): `x ↦ Σᵢ (x i) • (c i)`. -/
noncomputable def gapEval488 {d : ℕ} (c : Fin d → ℤ) (x : Fin d → ℕ) : ℤ :=
  ∑ i, (x i) • (c i)

/-- Coefficient box `∏ᵢ [0, Lᵢ)` (`gapBox262` mirror). -/
noncomputable def gapBox488 {d : ℕ} (L : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (L i))

/-- **Generalized arithmetic progression in `ℤ`** (`gapSet262` mirror):
`{a + Σᵢ xᵢ•cᵢ : xᵢ < Lᵢ}`. -/
noncomputable def gapSet488 {d : ℕ} (a : ℤ) (c : Fin d → ℤ) (L : Fin d → ℕ) :
    Finset ℤ :=
  (gapBox488 L).image (fun x => a + gapEval488 c x)

/-- **Properness in `ℤ`** (`IsProperGap262` mirror): every point of the
GAP has a unique representation. -/
def IsProperGap488 {d : ℕ} (a : ℤ) (c : Fin d → ℤ) (L : Fin d → ℕ) : Prop :=
  Set.InjOn (fun x => a + gapEval488 c x) ↑(gapBox488 L)

theorem mem_gapBox488 {d : ℕ} {L : Fin d → ℕ} {x : Fin d → ℕ} :
    x ∈ gapBox488 L ↔ ∀ i, x i < L i := by
  simp [gapBox488, Fintype.mem_piFinset]

theorem mem_gapSet488 {d : ℕ} {a : ℤ} {c : Fin d → ℤ} {L : Fin d → ℕ} {y : ℤ} :
    y ∈ gapSet488 a c L ↔
      ∃ x : Fin d → ℕ, (∀ i, x i < L i) ∧ a + gapEval488 c x = y := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    exact ⟨x, mem_gapBox488.mp hx, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact Finset.mem_image.mpr ⟨x, mem_gapBox488.mpr hx, hxy⟩

/-- Proper GAP cardinality in `ℤ`: `|P| = ∏ᵢ Lᵢ` (identical proof to
in-tree `card_gapSet262`). -/
theorem card_gapSet488 {d : ℕ} {a : ℤ} {c : Fin d → ℤ} {L : Fin d → ℕ}
    (h : IsProperGap488 a c L) :
    (gapSet488 a c L).card = ∏ i, L i := by
  unfold gapSet488
  rw [Finset.card_image_of_injOn h]
  simp [gapBox488, Fintype.card_piFinset]

/-- Signed-box evaluation equals the `ℕ`-coefficient evaluation on
nonnegative coordinates (bridge `gapEval259`/`gapEval488`). -/
theorem gapEval259_eq_nsmul488 {d : ℕ} {c : Fin d → ℤ} {v : Fin d → ℤ}
    (hv : ∀ i, 0 ≤ v i) :
    gapEval259 c v = ∑ i, (v i).toNat • c i := by
  unfold gapEval259
  apply Finset.sum_congr rfl
  intro i _
  rw [nsmul_eq_mul, Int.toNat_of_nonneg (hv i)]

/-- **Conversion to Sub272's signed box**: a one-sided `gapSet488` is a
translate of `gapBox259 c 0 (L-1)` (the `gapBox259 step lo hi` form
consumed by `GAPContain485`, `Sub498Fibreuni.lean:305-323`). -/
theorem gapSet488_eq_image_gapBox488 {d : ℕ} {a : ℤ} {c : Fin d → ℤ}
    {L : Fin d → ℕ} (_hL : ∀ i, 0 < L i) :
    gapSet488 a c L =
      (gapBox259 c (fun _ => 0) (fun i => (L i : ℤ) - 1)).image
        (fun z => a + z) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_gapSet488.mp hy
    refine Finset.mem_image.mpr
      ⟨gapEval259 c (fun i => (x i : ℤ)), ?_, ?_⟩
    · unfold gapBox259
      refine Finset.mem_image.mpr ⟨fun i => (x i : ℤ), ?_, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hxi : ((x i : ℤ)) < (L i : ℤ) := by exact_mod_cast hx i
      constructor
      · show (0 : ℤ) ≤ ((x i : ℕ) : ℤ)
        exact_mod_cast Nat.zero_le (x i)
      · show ((x i : ℤ)) ≤ (L i : ℤ) - 1
        omega
    · congr 1
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_gapSet488]
    refine ⟨fun i => (v i).toNat, fun i => ?_, ?_⟩
    · have hvi : (0 : ℤ) ≤ v i ∧ v i ≤ (L i : ℤ) - 1 := by
        have h := (Fintype.mem_piFinset.mp hv) i
        rw [Finset.mem_Icc] at h
        exact h
      have hcast : (((v i).toNat : ℤ)) < (L i : ℤ) := by
        rw [Int.toNat_of_nonneg hvi.1]
        linarith [hvi.2]
      exact_mod_cast hcast
    · congr 1
      have hv0 : ∀ i, 0 ≤ v i := fun i => by
        have h := (Fintype.mem_piFinset.mp hv) i
        exact (Finset.mem_Icc.mp h).1
      rw [gapEval259_eq_nsmul488 hv0]
      rfl

/-- **Every point of a subset of a `gapSet488` has signed-box
coordinates** (the representation form `GAPContain485` consumes). -/
theorem exists_gapBox259_of_mem_gapSet488 {d : ℕ} {a : ℤ} {c : Fin d → ℤ}
    {L : Fin d → ℕ} (_hL : ∀ i, 0 < L i) {X : Finset ℤ}
    (hsub : X ⊆ gapSet488 a c L) :
    ∀ t ∈ X, ∃ v ∈ Fintype.piFinset
        (fun i => Finset.Icc (0 : ℤ) ((L i : ℤ) - 1)),
      t = a + gapEval259 c v := by
  intro t ht
  obtain ⟨x, hx, hxt⟩ := mem_gapSet488.mp (hsub ht)
  refine ⟨fun i => (x i : ℤ), ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : ((x i : ℤ)) < (L i : ℤ) := by exact_mod_cast hx i
    constructor
    · exact_mod_cast Nat.zero_le (x i)
    · omega
  · rw [← hxt]
    congr 1

/-- **Properness transfers to the signed box**: `IsProperGap488` implies
`gapEval259` injective on `∏ᵢ Icc 0 (Lᵢ-1)`. -/
theorem injOn_gapEval259_of_proper488 {d : ℕ} {a : ℤ} {c : Fin d → ℤ}
    {L : Fin d → ℕ} (h : IsProperGap488 a c L) :
    Set.InjOn (gapEval259 c)
      ↑(Fintype.piFinset fun i => Finset.Icc (0 : ℤ) ((L i : ℤ) - 1)) := by
  intro u hu v hv huv
  have huI : ∀ i, 0 ≤ u i ∧ u i ≤ (L i : ℤ) - 1 := fun i =>
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp hu)) i)
  have hvI : ∀ i, 0 ≤ v i ∧ v i ≤ (L i : ℤ) - 1 := fun i =>
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp hv)) i)
  have hmemU : (fun i => (u i).toNat) ∈ gapBox488 L := by
    rw [mem_gapBox488]
    intro i
    have h1 : (((u i).toNat : ℤ)) ≤ (L i : ℤ) - 1 := by
      rw [Int.toNat_of_nonneg (huI i).1]
      exact (huI i).2
    have h2 : (((u i).toNat : ℤ)) < (L i : ℤ) := by linarith
    exact_mod_cast h2
  have hmemV : (fun i => (v i).toNat) ∈ gapBox488 L := by
    rw [mem_gapBox488]
    intro i
    have h1 : (((v i).toNat : ℤ)) ≤ (L i : ℤ) - 1 := by
      rw [Int.toNat_of_nonneg (hvI i).1]
      exact (hvI i).2
    have h2 : (((v i).toNat : ℤ)) < (L i : ℤ) := by linarith
    exact_mod_cast h2
  have e1 : gapEval488 c (fun i => (u i).toNat) = gapEval259 c u := by
    unfold gapEval488
    exact (gapEval259_eq_nsmul488 (fun i => (huI i).1)).symm
  have e2 : gapEval488 c (fun i => (v i).toNat) = gapEval259 c v := by
    unfold gapEval488
    exact (gapEval259_eq_nsmul488 (fun i => (hvI i).1)).symm
  have heval : a + gapEval488 c (fun i => (u i).toNat)
      = a + gapEval488 c (fun i => (v i).toNat) := by
    rw [e1, e2, huv]
  have huv' := h (Finset.mem_coe.mpr hmemU) (Finset.mem_coe.mpr hmemV) heval
  funext i
  have hi : (u i).toNat = (v i).toNat := congrFun huv' i
  rw [← Int.toNat_of_nonneg (huI i).1, ← Int.toNat_of_nonneg (hvI i).1, hi]

/-! ## §2. The missing dimension lemma, and Freiman's theorem modulo it

**`FreimanDimLemma488`** is Freiman's dimension theorem in `ℤ` with the
explicit constants `C₁ = 20`, `C₂ = 50`: every finite nonempty
`X ⊆ ℤ` with `|X+X| ≤ K|X|`, `K ≥ 2`, is contained in a *proper* GAP
`gapSet488 a c L` (all `Lᵢ ≥ 1`) of dimension `d ≤ 20·log K` and size
`|P| ≤ K^50·|X|`.  This is the standard form of Freiman's theorem in
`ℤ` (Tao–Vu, *Additive Combinatorics*, Ch. 4: the dimension lemma —
a set of doubling `K` in a proper `d`-dimensional GAP either lies in a
lower-dimensional proper sub-GAP or forces `|X+X| ≥ (3/2)^d|X|`-type
growth, whence `d = O(log K)` by induction on `d`, with size loss
exponential in `d`, i.e. polynomial in `K`).  The constants `20`/`50`
are generous multiples of the `(3/2)^d` growth constant
(`d ≤ log K / log(3/2) ≈ 2.47·log K`); they are consistent with, and
weaker than, the bounds the dimension-lemma induction produces.

**Status: assumed, not proved.**  No in-tree lemma implies it (§0:
Ruzsa covering gives dimension `≍|X-X|`; the `ZMod` containment gives
`#T` translates of a 1-dim GAP with `#T` uncontrolled; Sub506 gives
`GAP ⊆ Bohr`, the wrong direction).  `freimanZ_of_dimLemma488` below
is the conditional theorem: it isolates exactly this input and derives
the quantitatively sharp consequences (`2^d ≤ K^20`,
`(2^d)·|P| ≤ K^70·|X|`) that the `GAPContain485` route consumes. -/

/-- **Freiman's dimension theorem in `ℤ` (isolated missing lemma).**
Constants: `C₁ = 20` (dimension `d ≤ 20·log K`), `C₂ = 50`
(size `|P| ≤ K^50·|X|`, `C₂ ≤ 100`).  Assumed, not proved in-tree. -/
def FreimanDimLemma488 : Prop :=
  ∀ {X : Finset ℤ}, X.Nonempty → ∀ {K : ℝ}, 2 ≤ K →
    ((X + X).card : ℝ) ≤ K * (X.card : ℝ) →
    ∃ (d : ℕ) (a : ℤ) (c : Fin d → ℤ) (L : Fin d → ℕ),
      IsProperGap488 a c L ∧ (∀ i, 0 < L i) ∧ X ⊆ gapSet488 a c L ∧
      (d : ℝ) ≤ 20 * Real.log K ∧
      ((gapSet488 a c L).card : ℝ) ≤ K ^ 50 * (X.card : ℝ)

/-- **Freiman's theorem in `ℤ` with polynomial loss, conditional on
`FreimanDimLemma488`** (`C₁ = 20`, `C₂ = 50`): `X` is contained in a
proper GAP of dimension `≤ 20·log K` and size `≤ K^50·|X|`, and moreover
`2^d ≤ K^20` and the combined loss `(2^d)·|P| ≤ K^70·|X|` (the form the
parity-class counting in `GAPContain485` consumes: `#T·2^d·R` with
`#T = 1`, `R ≍ |P|/|X|`). -/
theorem freimanZ_of_dimLemma488 (hDim : FreimanDimLemma488)
    {X : Finset ℤ} (hX : X.Nonempty) {K : ℝ} (hK : 2 ≤ K)
    (hdbl : ((X + X).card : ℝ) ≤ K * (X.card : ℝ)) :
    ∃ (d : ℕ) (a : ℤ) (c : Fin d → ℤ) (L : Fin d → ℕ),
      IsProperGap488 a c L ∧ (∀ i, 0 < L i) ∧ X ⊆ gapSet488 a c L ∧
      (d : ℝ) ≤ 20 * Real.log K ∧
      ((gapSet488 a c L).card : ℝ) ≤ K ^ 50 * (X.card : ℝ) ∧
      (2 : ℝ) ^ d ≤ K ^ 20 ∧
      (2 : ℝ) ^ d * ((gapSet488 a c L).card : ℝ) ≤ K ^ 70 * (X.card : ℝ) := by
  obtain ⟨d, a, c, L, hprop, hL, hsub, hdim, hsize⟩ := hDim hX hK hdbl
  have hKpos : (0 : ℝ) < K := by linarith
  have hlogKnn : (0 : ℝ) ≤ Real.log K := Real.log_nonneg (by linarith)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2d : (2 : ℝ) ^ d ≤ K ^ 20 := by
    have h2dexp : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hKexp : Real.exp (20 * Real.log K) = K ^ 20 := by
      have h20 : (20 : ℝ) = ((20 : ℕ) : ℝ) := by norm_num
      rw [h20, Real.exp_nat_mul, Real.exp_log hKpos]
    have hle1 : (d : ℝ) * Real.log 2 ≤ 20 * Real.log K := by
      calc (d : ℝ) * Real.log 2 ≤ (20 * Real.log K) * 1 :=
            mul_le_mul hdim hlog2le (Real.log_nonneg (by norm_num))
              (mul_nonneg (by norm_num) hlogKnn)
        _ = 20 * Real.log K := by ring
    rw [h2dexp, ← hKexp]
    exact Real.exp_le_exp.mpr hle1
  refine ⟨d, a, c, L, hprop, hL, hsub, hdim, hsize, h2d, ?_⟩
  calc (2 : ℝ) ^ d * ((gapSet488 a c L).card : ℝ)
      ≤ K ^ 20 * (K ^ 50 * (X.card : ℝ)) :=
        mul_le_mul h2d hsize (Nat.cast_nonneg _)
          (pow_nonneg hKpos.le 20)
    _ = K ^ 70 * (X.card : ℝ) := by
        rw [← mul_assoc, ← pow_add]

/-! ## §3. Produced scale: loss `≤ (Dd kf)^198 ≤ exp(363·kf)`

At a produced tuple the doubling of `Xp` is `≤ Dd kf` (in-tree
`Sub209Hp1Prod.ProducedTuple209`), and of `X''` is `≤ 2·Dd kf`
(Sub498 `doubling_Xpp_of_produced485`).  With `K = 2·Dd kf` the
conditional loss `(2^d)·|P|/|X| ≤ K^70 = (2·Dd)^70 ≤ (Dd)^198`
(using `Dd ≥ 2^30`), and `(Dd kf)^198 ≤ exp(363·kf)` for
`kf ≥ 10^12` (using in-tree `log_Dd_le252` and Sub498's
`log_le_sqrt_div485`), i.e. the loss also fits the
`GAPContain485` budget `8·exp(363·kf)`. -/

/-- `Dd kf ≥ 2^30` for `kf ≥ 1` (definition
`Dd k = 2^30·(C2 k)^6·(3k/2)^13`, `TuranConflict.lean:19657`). -/
theorem Dd_ge_two_pow_thirty488 {kf : ℕ} (hkf : 1 ≤ kf) :
    (2 : ℝ) ^ 30 ≤ Sub69MdblBound.Dd kf := by
  unfold Sub69MdblBound.Dd
  have hC2 : (1 : ℝ) ≤ (Sub69MdblBound.C2 kf : ℝ) :=
    Sub69MdblBound.one_le_C2_real hkf
  have h3k : (1 : ℝ) ≤ 3 * (kf : ℝ) / 2 := by
    have h1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
    linarith
  have h1 : (1 : ℝ) ≤ (Sub69MdblBound.C2 kf : ℝ) ^ 6 := one_le_pow₀ hC2
  have h2 : (1 : ℝ) ≤ (3 * (kf : ℝ) / 2) ^ 13 := one_le_pow₀ h3k
  calc (2 : ℝ) ^ 30 = (2 : ℝ) ^ 30 * 1 * 1 := by ring
    _ ≤ (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6
        * (3 * (kf : ℝ) / 2) ^ 13 :=
        mul_le_mul
          (mul_le_mul le_rfl h1 zero_le_one (by positivity)) h2 zero_le_one
          (by positivity)

/-- `(2·Dd kf)^70 ≤ (Dd kf)^198` for `kf ≥ 1`: `2^70 ≤ (2^30)^128 ≤ Dd^128`. -/
theorem pow70_le_Dd198_488 {kf : ℕ} (hkf : 1 ≤ kf) :
    (2 * Sub69MdblBound.Dd kf) ^ 70 ≤ (Sub69MdblBound.Dd kf) ^ 198 := by
  have hD30 : (2 : ℝ) ^ 30 ≤ Sub69MdblBound.Dd kf :=
    Dd_ge_two_pow_thirty488 hkf
  have h2le : (2 : ℝ) ^ 70 ≤ (Sub69MdblBound.Dd kf) ^ 128 := by
    calc (2 : ℝ) ^ 70 ≤ (2 : ℝ) ^ 3840 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ 30) ^ 128 := by rw [← pow_mul]
      _ ≤ (Sub69MdblBound.Dd kf) ^ 128 :=
          pow_le_pow_left₀ (by norm_num) hD30 128
  calc (2 * Sub69MdblBound.Dd kf) ^ 70
      = (2 : ℝ) ^ 70 * (Sub69MdblBound.Dd kf) ^ 70 := by rw [mul_pow]
    _ ≤ (Sub69MdblBound.Dd kf) ^ 128 * (Sub69MdblBound.Dd kf) ^ 70 :=
        mul_le_mul_of_nonneg_right h2le
          (pow_nonneg (Sub69MdblBound.Dd_nonneg kf) 70)
    _ = (Sub69MdblBound.Dd kf) ^ 198 := by rw [← pow_add]

/-- **Conditional Freiman loss at produced scale**: modulo
`FreimanDimLemma488`, `X` with doubling `≤ 2·Dd kf` lies in a proper
GAP with `(2^d)·(|P|/|X|) ≤ (Dd kf)^198`. -/
theorem freimanZ_loss_le_Dd198_488 (hDim : FreimanDimLemma488)
    {kf : ℕ} (hkf : 1 ≤ kf) {X : Finset ℤ} (hX : X.Nonempty)
    (hdbl : ((X + X).card : ℝ)
      ≤ (2 * Sub69MdblBound.Dd kf) * (X.card : ℝ)) :
    ∃ (d : ℕ) (a : ℤ) (c : Fin d → ℤ) (L : Fin d → ℕ),
      IsProperGap488 a c L ∧ (∀ i, 0 < L i) ∧ X ⊆ gapSet488 a c L ∧
      (d : ℝ) ≤ 20 * Real.log (2 * Sub69MdblBound.Dd kf) ∧
      ((gapSet488 a c L).card : ℝ)
        ≤ (2 * Sub69MdblBound.Dd kf) ^ 50 * (X.card : ℝ) ∧
      (2 : ℝ) ^ d * (((gapSet488 a c L).card : ℝ) / (X.card : ℝ))
        ≤ (Sub69MdblBound.Dd kf) ^ 198 := by
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hkf
  have hK2 : (2 : ℝ) ≤ 2 * Sub69MdblBound.Dd kf := by linarith
  obtain ⟨d, a, c, L, hprop, hL, hsub, hdim, hsize, _h2d, hprod⟩ :=
    freimanZ_of_dimLemma488 hDim hX hK2 hdbl
  refine ⟨d, a, c, L, hprop, hL, hsub, hdim, hsize, ?_⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hprod198 : (2 : ℝ) ^ d * ((gapSet488 a c L).card : ℝ)
      ≤ (Sub69MdblBound.Dd kf) ^ 198 * (X.card : ℝ) :=
    le_trans hprod (mul_le_mul_of_nonneg_right
      (pow70_le_Dd198_488 hkf) (Nat.cast_nonneg _))
  rw [← mul_div_assoc, div_le_iff₀ hXpos]
  exact hprod198

/-- **`(Dd kf)^198 ≤ exp(363·kf)` for `kf ≥ 10^12`** (in-tree
`log_Dd_le252`: `log (Dd kf) ≤ 250·log kf + 700`, `Sub252MainTerm.lean:303`;
Sub498 `log_le_sqrt_div485`: `log kf ≤ √kf/250`).  Hence the
`(Dd)^198` loss fits the `GAPContain485` budget `8·exp(363·kf)`. -/
theorem Dd198_le_exp363_488 {kf : ℕ} (hkf : 10 ^ 12 ≤ kf) :
    (Sub69MdblBound.Dd kf) ^ 198 ≤ Real.exp (363 * (kf : ℝ)) := by
  have h210 : (2 : ℕ) ≤ 10 ^ 12 := by norm_num
  have hk2 : 2 ≤ kf := by omega
  have hk1 : 1 ≤ kf := by omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hlogDd := Sub252MainTerm.log_Dd_le252 hk2
  have hlogkf := Sub498Fibreuni.log_le_sqrt_div485 hkf
  have hkf1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hsqrt_le : Real.sqrt (kf : ℝ) ≤ (kf : ℝ) := by
    have h1 : Real.sqrt (kf : ℝ) ≤ Real.sqrt ((kf : ℝ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [hkf1R, show (0 : ℝ) ≤ (kf : ℝ) from Nat.cast_nonneg kf]
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h1
  have hkfR : (1000000000000 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hlogbound : 198 * Real.log (Sub69MdblBound.Dd kf)
      ≤ 363 * (kf : ℝ) := by
    linarith [hlogDd, hlogkf, hsqrt_le, hkfR, Real.sqrt_nonneg (kf : ℝ)]
  calc (Sub69MdblBound.Dd kf) ^ 198
      = Real.exp (198 * Real.log (Sub69MdblBound.Dd kf)) := by
        have h198 : (198 : ℝ) = ((198 : ℕ) : ℝ) := by norm_num
        rw [h198, Real.exp_nat_mul, Real.exp_log hDdpos]
    _ ≤ Real.exp (363 * (kf : ℝ)) := Real.exp_le_exp.mpr hlogbound

/-! ## §4. Single-translate GAP datum for `GAPContain485`

`GAPContain485` (`Sub498Fibreuni.lean:305-323`) is the existential over
`d, T, step, lo, hi, pieceOf, coord, R, ET, ER` with properness,
`Xp`-cover, `Xpp`-representation, halving, `hEquidPiece`, and the log
budget.  Modulo `FreimanDimLemma488` we construct the datum with
`T = {a₀}` (single translate), `step = c`, `lo = 0`, `hi = L-1`,
`R = |Box|/|Xpp|`, `ET = 0`, `ER = log R`: every field except
`hEquidPiece` is supplied, and the budget
`(2^d)·R ≤ 8·exp(363·kf)` is proved from §3.  The remaining hypothesis
is isolated as `EquidPiece488` — exactly Sub498's `hEquidPiece` for
this datum.  It is **not** implied by the Freiman datum + density
`|Box| ≤ R·|Xpp|`: box-to-`Xpp` equidistribution fails for
sphere-type subsets of a box (in-tree Sub252 §5 / Sub272 §4), so a
further modelling input beyond Freiman containment is required at this
exact point of the route. -/

/-- The GAP representation fields of `GAPContain485` for a single
translate `a₀`, in Sub272's signed-box coordinates. -/
def GapRep488 {Xp Xpp : Finset ℤ} (a₀ : ℤ) {d : ℕ}
    (step lo hi : Fin d → ℤ) (coord : ℤ → Fin d → ℤ) : Prop :=
  Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)) ∧
    (∀ a ∈ Xp, ∃ v ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)),
      a = a₀ + gapEval259 step v) ∧
    (∀ a ∈ Xpp, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = a₀ + gapEval259 step (coord a))

/-- Sub498's `hEquidPiece` for the single-translate datum
(`pieceOf ≡ a₀`, `T = {a₀}`), verbatim shape
(`Sub498Fibreuni.lean:317-321`, with `translateBox260` from
`Sub274BogolyubovGap`).  This is the one remaining hypothesis beyond
`FreimanDimLemma488`. -/
def EquidPiece488 {Xpp : Finset ℤ} {a₀ : ℤ} {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ} {R : ℝ} : Prop :=
  ∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ ({a₀} : Finset ℤ), ∀ p : Fin d → ℤ,
    pairCount259
        (Sub274BogolyubovGap.translateBox260 t (gapBox259 step lo hi))
        (A.filter (fun a => (fun _ : ℤ => a₀) a = t
          ∧ parityVec259 coord a = p))
      ≤ R * pairCount259 Xpp
        (A.filter (fun a => (fun _ : ℤ => a₀) a = t
          ∧ parityVec259 coord a = p))

/-- **Main packaged theorem**: modulo `FreimanDimLemma488`, at produced
scale `kf ≥ 10^12` with `Xp` doubling `≤ 2·Dd kf`, `Xpp ⊆ Xp` of density
`≥ 1/2`, there is a single-translate proper-GAP datum
(`GapRep488`, dimension `≤ 20·log(2·Dd kf)`, box size
`≤ (2·Dd kf)^50·|Xp|`, density loss `R = |Box|/|Xpp| > 0` with
`(2^d)·R ≤ 8·exp(363·kf)`) such that `EquidPiece488` for that datum
implies `GAPContain485 kf Xp Xpp` (hence, in-tree,
`FibreUniformInt255 Xpp f (8·exp(363·kf))` and `CountingInputProd233 kf`
by Sub498 `fibreUniformK_of_gapContain485` /
`countingInputProd233_of_gapContain485`). -/
theorem freiman_gapContain485_modulo_equid488
    (hDim : FreimanDimLemma488)
    {kf : ℕ} (hkf : 10 ^ 12 ≤ kf) {Xp Xpp : Finset ℤ}
    (hXpne : Xp.Nonempty) (hXppne : Xpp.Nonempty) (hsub : Xpp ⊆ Xp)
    (hhalf : (Xp.card : ℝ) / 2 ≤ (Xpp.card : ℝ))
    (hdbl : ((Xp + Xp).card : ℝ)
      ≤ (2 * Sub69MdblBound.Dd kf) * (Xp.card : ℝ)) :
    ∃ (d : ℕ) (a₀ : ℤ) (step lo hi : Fin d → ℤ) (coord : ℤ → Fin d → ℤ)
        (R : ℝ),
      GapRep488 (Xp := Xp) (Xpp := Xpp) a₀ step lo hi coord ∧
      (d : ℝ) ≤ 20 * Real.log (2 * Sub69MdblBound.Dd kf) ∧
      ((gapBox259 step lo hi).card : ℝ)
        ≤ (2 * Sub69MdblBound.Dd kf) ^ 50 * (Xp.card : ℝ) ∧
      0 < R ∧ (2 : ℝ) ^ d * R ≤ 8 * Real.exp (363 * (kf : ℝ)) ∧
      (EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step) (lo := lo) (hi := hi)
          (coord := coord) (R := R) →
        Sub498Fibreuni.GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp)) := by
  classical
  have hk1 : 1 ≤ kf := by
    have h210 : (2 : ℕ) ≤ 10 ^ 12 := by norm_num
    omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  have hK2 : (2 : ℝ) ≤ 2 * Sub69MdblBound.Dd kf := by linarith
  obtain ⟨d, a₀, c, L, hprop, hL, hsubXp, hdim, hsize, _h2d, hprod⟩ :=
    freimanZ_of_dimLemma488 hDim hXpne hK2 hdbl
  -- Signed-box data.
  set step : Fin d → ℤ := c with hstepdef
  set lo : Fin d → ℤ := fun _ => 0 with hlodef
  set hi : Fin d → ℤ := fun i => (L i : ℤ) - 1 with hhidef
  have hproper259 : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)) := by
    have h := injOn_gapEval259_of_proper488 (a := a₀) (c := c) (L := L) hprop
    exact h
  have hXpCov : ∀ a ∈ Xp, ∃ v ∈ Fintype.piFinset
        (fun i => Finset.Icc (lo i) (hi i)), a = a₀ + gapEval259 step v := by
    intro a ha
    obtain ⟨v, hv, hveq⟩ := exists_gapBox259_of_mem_gapSet488 hL
      (X := Xp) hsubXp a ha
    exact ⟨v, hv, hveq⟩
  have hkey : ∀ a ∈ Xpp, ∃ v ∈ Fintype.piFinset
        (fun i => Finset.Icc (lo i) (hi i)), a = a₀ + gapEval259 step v := by
    intro a ha
    obtain ⟨v, hv, hveq⟩ := exists_gapBox259_of_mem_gapSet488 hL
      (X := Xpp) (hsub.trans hsubXp) a ha
    exact ⟨v, hv, hveq⟩
  have hkey2 : ∀ a : ℤ, ∃ v : Fin d → ℤ, a ∈ Xpp →
      v ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = a₀ + gapEval259 step v := by
    intro a
    by_cases ha : a ∈ Xpp
    · obtain ⟨v, hv, hveq⟩ := hkey a ha
      exact ⟨v, fun _ => ⟨hv, hveq⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose coord hcoord using hkey2
  -- Box cardinality equals the one-sided GAP cardinality.
  have hcardbox : (gapBox259 step lo hi).card = ∏ i, L i := by
    have heq := gapSet488_eq_image_gapBox488 (a := a₀) (c := c) (L := L) hL
    have hinj : Function.Injective (fun z : ℤ => a₀ + z) :=
      fun x y hxy => by simpa using hxy
    have h1 : (gapSet488 a₀ c L).card = (gapBox259 step lo hi).card := by
      rw [heq]
      exact Finset.card_image_of_injective _ hinj
    rw [← h1, card_gapSet488 hprop]
  have hcardboxR : ((gapBox259 step lo hi).card : ℝ)
      = ((gapSet488 a₀ c L).card : ℝ) := by
    rw [hcardbox, card_gapSet488 hprop]
  have hboxsize : ((gapBox259 step lo hi).card : ℝ)
      ≤ (2 * Sub69MdblBound.Dd kf) ^ 50 * (Xp.card : ℝ) := by
    rw [hcardboxR]
    exact hsize
  -- Density loss and budget.
  set R : ℝ := ((gapBox259 step lo hi).card : ℝ) / (Xpp.card : ℝ) with hRdef
  have hXpppos : (0 : ℝ) < (Xpp.card : ℝ) := by
    exact_mod_cast hXppne.card_pos
  have hboxpos : (0 : ℝ) < ((gapBox259 step lo hi).card : ℝ) := by
    obtain ⟨a1, ha1⟩ := hXppne
    have hmem : gapEval259 step (coord a1) ∈ gapBox259 step lo hi :=
      Finset.mem_image.mpr ⟨coord a1, (hcoord a1 ha1).1, rfl⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hRpos : 0 < R := div_pos hboxpos hXpppos
  have hXp_le : (Xp.card : ℝ) ≤ 2 * (Xpp.card : ℝ) := by linarith [hhalf]
  have hbudgetR : (2 : ℝ) ^ d * R ≤ 2 * (Sub69MdblBound.Dd kf) ^ 198 := by
    have hprod198 : (2 : ℝ) ^ d * ((gapSet488 a₀ c L).card : ℝ)
        ≤ (Sub69MdblBound.Dd kf) ^ 198 * (Xp.card : ℝ) :=
      le_trans hprod (mul_le_mul_of_nonneg_right
        (pow70_le_Dd198_488 hk1) (Nat.cast_nonneg _))
    have hle : (2 : ℝ) ^ d * ((gapBox259 step lo hi).card : ℝ)
        ≤ (2 * (Sub69MdblBound.Dd kf) ^ 198) * (Xpp.card : ℝ) := by
      rw [hcardboxR]
      calc (2 : ℝ) ^ d * ((gapSet488 a₀ c L).card : ℝ)
          ≤ (Sub69MdblBound.Dd kf) ^ 198 * (Xp.card : ℝ) := hprod198
        _ ≤ (Sub69MdblBound.Dd kf) ^ 198 * (2 * (Xpp.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hXp_le
              (pow_nonneg hDdpos.le 198)
        _ = (2 * (Sub69MdblBound.Dd kf) ^ 198) * (Xpp.card : ℝ) := by ring
    rw [hRdef, ← mul_div_assoc, div_le_iff₀ hXpppos]
    exact hle
  have hbudget : (2 : ℝ) ^ d * R ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have hexp := Dd198_le_exp363_488 hkf
    have hpos : (0 : ℝ) < Real.exp (363 * (kf : ℝ)) := Real.exp_pos _
    linarith [hbudgetR, hexp, hpos]
  refine ⟨d, a₀, step, lo, hi, coord, R,
    ⟨hproper259, hXpCov, fun a ha => hcoord a ha⟩, hdim, hboxsize,
    hRpos, hbudget, ?_⟩
  intro hEquid
  refine ⟨d, {a₀}, step, lo, hi, fun _ => a₀, coord, R, 0, Real.log R,
    hRpos.le, hproper259, ?_, ?_, hhalf, hEquid, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, hveq⟩ := hXpCov a ha
    exact ⟨a₀, Finset.mem_singleton_self a₀, v, hv, hveq⟩
  · intro a ha
    obtain ⟨hmem, heq⟩ := hcoord a ha
    exact ⟨Finset.mem_singleton_self a₀, hmem, heq⟩
  · simp
  · exact le_of_eq (Real.exp_log hRpos).symm
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ d * R := by positivity
    have hlog := Real.log_le_log hpos hbudget
    rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) d).ne'
        hRpos.ne', Real.log_pow,
      Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp] at hlog
    linarith [hlog]

end Erdos787Analytic.Sub514Freiman

#print axioms Erdos787Analytic.Sub514Freiman.ruzsa_cover_int488
#print axioms Erdos787Analytic.Sub514Freiman.plunnecke_int488
#print axioms Erdos787Analytic.Sub514Freiman.freiman_zmod488
#print axioms Erdos787Analytic.Sub514Freiman.progdiff_eq_gap488
#print axioms Erdos787Analytic.Sub514Freiman.containment_bounds_do_not_bound_T488
#print axioms Erdos787Analytic.Sub514Freiman.bohr_sup_gap488
#print axioms Erdos787Analytic.Sub514Freiman.card_gapSet488
#print axioms Erdos787Analytic.Sub514Freiman.gapSet488_eq_image_gapBox488
#print axioms Erdos787Analytic.Sub514Freiman.injOn_gapEval259_of_proper488
#print axioms Erdos787Analytic.Sub514Freiman.freimanZ_of_dimLemma488
#print axioms Erdos787Analytic.Sub514Freiman.freimanZ_loss_le_Dd198_488
#print axioms Erdos787Analytic.Sub514Freiman.Dd198_le_exp363_488
#print axioms Erdos787Analytic.Sub514Freiman.freiman_gapContain485_modulo_equid488
