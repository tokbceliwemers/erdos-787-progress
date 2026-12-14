import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.BohrRegular
import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.GraphCount
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Sub497 — Row gain via carrier dichotomy + Bohr-translate averaging: exact verdict

Scratch only: `C:\Temp\opencode\sub497_rowcarrier.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub562Rowcarrier`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub497_rowcarrier.lean`. No `sorry`.
Never edit `proofs/`.

## Verdict (proved below)

1. **Trim dichotomy, exact form** (`trim_dichotomy497`, §1). With
   `d = 9216k²`, `ε = 1/d`, frozen targets `X'_j` and kernel value
   `1_{W_j}(x+y)/γ_j`, `γ_j = |W_j|/|B_j|`: for every `i` either the
   kept set `kept497 i = {x ∈ X'_i : ∀ j > i, discNorm442 B_j W_j X'_j {x}
   ≥ 1-ε}` has mass `≥ (1 - 1/(10000d))|X'_i|`, or there are `j > i` and a
   carrier `C = bad497 i j` with `|C| ≥ (1/(10000·d·k))|X'_i|`
   (`= |X'_i|/(92160000 k³)`, `carrier_frac497`), every carrier row
   `< 1-ε`, and double average `discNorm442 B_j W_j X'_j C ≤ 1-ε`
   (`disc_le_of_rows_le497`). This is `Sub438Trim.trim438_spec438`
   transcribed to finsets in `G` (note the `1/k` pigeonhole factor in
   the carrier mass — the brief's `η|X'_i|` without `/k` is not the
   trim438 form). Kept rows pass the `two_sided438` Row test over the
   frozen targets (`kept_row497`, via `disc_eq_weighted497`:
   `discNorm442 … {x} = weightedExpect uniformWeight (kernel455 … x)`);
   the self-referential trimmed-target form is Sub547's nesting chain.
   **In the kept branch no gain is needed and none is claimed.**

2. **β-centering obstruction** (§2, Sub555 §1 recalled): `discNorm442`
   is centred at `β = |B|/|G|`, not at `1` (`disc_chi0_497`: χ = 0 term
   is `β`). `RowFail` (`disc ≤ 1-ε`) is compatible with `disc = β`
   (`rowFail_not_deviation497`), so it gives no deviation from `β` and
   no KM trigger; Sub555 `knorm_two_gt_gamma496` then bounds the knorm
   excess by `εu⁴γ²δB²/4 < 1/4`. Direct deviation fails; the in-tree
   matching-trigger route is Sub454/Sub463 (`row_gain452`,
   `tauE460_unscaled`) with weak factor `1+δ496`, `δ496 ≤ εdev²αδB/8`.

3. **Bohr-translate averaging: the true statement is partition-form**
   (`exists_piece_gain497`, `row_gain497_pair`, `row_gain497`, §3).
   If `B0` is partitioned (sum identities `hsumW`, `hsumCard`) into
   pieces `P t`, a subfamily `TU` of total mass `R < |B0|` is
   carrier-low (`∑_{TU}|W∩P| ≤ γ(1-ε)R`, as supplied per-piece by the
   carrier rows, `row_low_card497`), then some complementary piece has
   `dens_W(P t) ≥ γ(1 + εR/(|B0|-R))`. With carrier translates
   `x+X'_j` (`x ∈ C'`, `|TU| ≥ 1`, `R = |TU|·|X'_j|`) this is
   `γ'_j ≥ γ_j(1 + α_j/d) ≥ γ_j(1 + α_jγ_j/d²)`, `α_j = |X'_j|/|B_j|`,
   on a complementary piece which may be taken to be a same-Γ Bohr
   translate `ctr + Bohr(Γ,ρ')` (`row_gain497`: `γ'` update form,
   `γ'_l ≥ γ_l ∀l`, `X'' ⊆ S`, `W''` doubles-from-`S` preserved, rank
   cost `0` — same `Γ`, radius `ρ' ∈ [0,2]` regular by hypothesis,
   existence of a regular `ρ' ∈ [ρ/2,ρ]` is
   `exists_regular_subradius497` from `BohrRegular`; volume
   `|B'| ≥ (ρ'/10)^{|Γ|}|G| ≥ (ρ'/10)^{|Γ|}|B_j|` from
   `pow_card_mul_le_card_bohrSet`).
   **The partition/measurability package (`hsumW`, `hsumCard`,
   carrier pieces inside the partition) is an explicit hypothesis —
   it is not supplied by trim + Bohr regularity (§4).**

4. **Same-Γ averaging gain is false in general, at every scale**
   (`no_sameGamma_gain497`, `countermodel_carrier497`, §4). On
   `G = ZMod 2 × ZMod 4` with `Γ = {χ}` depending only on the second
   coordinate, `B0 = Bohr(Γ,ρ0)`, `W = X'_j = {0}×I`, `X'_i = C =
   {1}×I`: `γ = α_j = 1/2`, every carrier row is `0 < 1-ε` (carrier
   fraction `1`), yet **every** same-Γ Bohr translate piece
   `t + Bohr(Γ,ρ')` (any `ρ' ≥ 0`, any centre `t`) has
   `dens_W ≤ γ`. So no factor `1+δ`, `δ > 0`, is forced — neither
   `1 + c/(9216k²)` (Gain438 absolute), nor the α-form `1 + αγ/d²`,
   nor `1 + α/d`. The deficit is parity-shaped: it is invisible to
   same-Γ translates and visible only after adjoining the parity
   character (rank `+1`: `dens = 1 = 2γ` on `Bohr(Γ∪{χ_par},3/2)`,
   `rankOne_gain497`) — i.e. the Sub454/Sub463 Fourier/dens127
   mechanism, not same-Γ averaging. The partition hypothesis of §3
   fails in the model for same Γ (carrier translates are not unions
   of same-Γ pieces) and holds for the enlarged Γ.

5. **Ledger** (§5). *If* an absolute gain `1 + 1/(9216k²)²` per Row
   step were available (it is not, by §4, unconditionally), then
   `steps ≤ 2(9216k²)²·5000kH ≈ 8.5·10¹¹k⁵H` (`steps_le_gain_sq497`,
   `steps_le_gain_sq_5000k497`, via Sub440 `ledger438` and
   `log αmin⁻¹ ≤ 5000kH`), and with Sub553's per-step loss
   `≤ 10¹¹⁶kH¹¹` (same-Γ step: rank unchanged, so Sub553's rank
   hypothesis `r ≤ 10⁶⁸kH⁹` is preserved) the total loss is
   `≤ 10¹³⁰k¹⁰H⁷` (`total_loss_le_C1_497`, using `H⁵ ≤ k⁴` for
   `k ≥ 9216`, `H_pow_five497`) — i.e. `C1 = 10¹³⁰` of Sub553
   suffices at `c = 1`. The α-form gains actually proved in §3
   (`δ = α_j/d` resp. `α_jγ_j/d²` with `α_j ≳ e^{-4000H}`) give
   steps `≳ d·e^{4000H}`-scale — the Sub555/Sub481 ledger-fatal
   regime (exponent `e ≫ 13`); see `.md`.

**Bottom line:** Gain438's Row factor `1 + c/(9216k²)` (a fortiori
`1 + c/(9216k²)²`) does **not** follow from the trim carrier +
Bohr regularity by same-Γ translate averaging. The averaging gain
is exactly the partition-form factor above; its hypotheses are the
missing measurability, and the countermodel shows they cannot be
removed. The in-tree route that does fire on RowFail-plus-deviation
is Sub555's `row_gain496` at the weak `αδB` factor.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales

namespace Erdos787Analytic.Sub562Rowcarrier

noncomputable section

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Scales, densities, row means -/

/-- `d = 9216k²`, the Row tolerance denominator of `two_sided438`. -/
abbrev d497 (k : ℕ) : ℝ := 9216 * (k : ℝ) ^ 2

/-- Row tolerance `ε = 1/d`. -/
abbrev eps497 (k : ℕ) : ℝ := 1 / d497 k

/-- `γ`-density `|W|/|B|` (Sub440Config:70). -/
abbrev gamma497 (W B : Finset G) : ℝ := (W.card : ℝ) / (B.card : ℝ)

/-- Piece density `α = |X|/|B|`. -/
abbrev alpha497 (X B : Finset G) : ℝ := (X.card : ℝ) / (B.card : ℝ)

/-- Translate piece `ctr + Q` as a finset image. -/
noncomputable def piece497 (ctr : G) (Q : Finset G) : Finset G :=
  Q.image (fun q => ctr + q)

/-- Density of `W` in a piece `P`: `|W ∩ P| / |P|`. -/
noncomputable def dens497 (W P : Finset G) : ℝ :=
  ((W ∩ P).card : ℝ) / ((P.card : ℝ))

theorem d497_pos497 {k : ℕ} (hk : 0 < k) : 0 < d497 k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

theorem eps497_pos497 {k : ℕ} (hk : 0 < k) : 0 < eps497 k :=
  div_pos one_pos (d497_pos497 hk)

theorem eps497_nonneg497 (k : ℕ) : 0 ≤ eps497 k :=
  div_nonneg zero_le_one (by positivity)

theorem one_le_d497497 {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ d497 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  calc (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by nlinarith [hk2]
    _ = d497 k := rfl

theorem eps497_lt_one497 {k : ℕ} (hk : 1 ≤ k) : eps497 k < 1 := by
  have h1 : (1 : ℝ) < d497 k := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
    calc (1 : ℝ) < 9216 * (k : ℝ) ^ 2 := by nlinarith [hk2]
      _ = d497 k := rfl
  exact (div_lt_one (d497_pos497 (by omega))).mpr h1

theorem gamma497_nonneg497 (W B : Finset G) : 0 ≤ gamma497 W B :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem gamma497_pos497 {W B : Finset G} (hW : W.Nonempty) (hB : B.Nonempty) :
    0 < gamma497 W B :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr hW)
    (by exact_mod_cast Finset.card_pos.mpr hB)

theorem gamma497_le_one497 {W B : Finset G} (hB : B.Nonempty) (hWB : W ⊆ B) :
    gamma497 W B ≤ 1 := by
  rw [div_le_one (by exact_mod_cast Finset.card_pos.mpr hB :
    (0 : ℝ) < (B.card : ℝ))]
  exact_mod_cast Finset.card_le_card hWB

theorem gamma497_mul_card497 {W B : Finset G} (hB : B.Nonempty) :
    gamma497 W B * (B.card : ℝ) = (W.card : ℝ) :=
  div_mul_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hB).ne')

theorem card_piece497 (ctr : G) (Q : Finset G) :
    (piece497 ctr Q).card = Q.card := by
  unfold piece497
  exact Finset.card_image_of_injective Q (fun a b hab => add_left_cancel hab)

theorem piece497_card_real497 (ctr : G) (Q : Finset G) :
    ((piece497 ctr Q).card : ℝ) = (Q.card : ℝ) := by
  rw [card_piece497]

/-- Singleton carrier = row mean over the target piece (Sub555
`disc_singleton496` form). -/
theorem disc_singleton497 {B W X' : Finset G} (x : G) :
    discNorm442 B W X' {x} =
      (∑ y ∈ X', if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        ((X'.card : ℝ)) := by
  simp [discNorm442]

/-- Carrier double average from bad rows (Sub555
`disc_le_of_rows_le496` form). -/
theorem disc_le_of_rows_le497 {B W X' T : Finset G} {ε : ℝ}
    (hX' : X'.Nonempty) (hT : T.Nonempty)
    (hrows : ∀ x ∈ T, discNorm442 B W X' {x} ≤ 1 - ε) :
    discNorm442 B W X' T ≤ 1 - ε := by
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hinner : ∀ x ∈ T,
      (∑ y ∈ X', if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) ≤
        (1 - ε) * (X'.card : ℝ) := by
    intro x hx
    have h := hrows x hx
    rw [disc_singleton497] at h
    exact (div_le_iff₀ hX'pos).mp h
  unfold discNorm442
  rw [div_le_iff₀ (mul_pos hTpos hX'pos)]
  calc (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0)
      ≤ ∑ _x ∈ T, (1 - ε) * (X'.card : ℝ) :=
        Finset.sum_le_sum hinner
    _ = (1 - ε) * ((T.card : ℝ) * (X'.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Row mean in `two_sided438` form: `discNorm442 … {x}` is the
uniform expectation over the subtype target `↥X'` of the
`kernel455` value `1_{W}(x+y)/γ`. -/
theorem disc_eq_weighted497 {B W X' : Finset G} (x : G) :
    discNorm442 B W X' {x} =
      weightedExpect uniformWeight
        (fun y : ↥X' => if x + (y : G) ∈ W then (gamma497 W B)⁻¹ else 0) := by
  rw [disc_singleton497]
  unfold weightedExpect uniformWeight
  rw [Fintype.card_coe, ← Finset.mul_sum]
  have hsum := Finset.sum_coe_sort X'
    (fun z : G => if x + z ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0)
  have heqsum : (∑ y ∈ X', if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) =
      ∑ y ∈ X', (fun z : G => if x + z ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) y :=
    rfl
  rw [heqsum, ← hsum]
  rw [div_eq_mul_inv, one_div, mul_comm]

/-! ## §1. Trim dichotomy in disc form; kept rows pass Row -/

/-- Kept rows at `i`: every row mean against every frozen later
target `X'_j` (`j > i`) is `≥ 1 - ε`. -/
noncomputable def kept497 {k : ℕ} (X' W Bv : Fin k → Finset G) (i : Fin k) :
    Finset G :=
  @Finset.filter G
    (fun x => ∀ j, i < j → 1 - eps497 k ≤ discNorm442 (Bv j) (W j) (X' j) {x})
    (fun x => Classical.propDecidable _) (X' i)

/-- Bad rows at `i` for one frozen target `j`: row mean `< 1 - ε`. -/
noncomputable def bad497 {k : ℕ} (X' W Bv : Fin k → Finset G) (i j : Fin k) :
    Finset G :=
  @Finset.filter G
    (fun x => discNorm442 (Bv j) (W j) (X' j) {x} < 1 - eps497 k)
    (fun x => Classical.propDecidable _) (X' i)

theorem mem_kept497 {k : ℕ} {X' W Bv : Fin k → Finset G} {i : Fin k} {x : G} :
    x ∈ kept497 X' W Bv i ↔
      x ∈ X' i ∧ ∀ j, i < j → 1 - eps497 k ≤ discNorm442 (Bv j) (W j) (X' j) {x} := by
  simp [kept497]

theorem mem_bad497 {k : ℕ} {X' W Bv : Fin k → Finset G} {i j : Fin k} {x : G} :
    x ∈ bad497 X' W Bv i j ↔
      x ∈ X' i ∧ discNorm442 (Bv j) (W j) (X' j) {x} < 1 - eps497 k := by
  simp [bad497]

theorem kept497_subset {k : ℕ} (X' W Bv : Fin k → Finset G) (i : Fin k) :
    kept497 X' W Bv i ⊆ X' i :=
  fun _ hx => (mem_kept497.mp hx).1

theorem bad497_subset {k : ℕ} (X' W Bv : Fin k → Finset G) (i j : Fin k) :
    bad497 X' W Bv i j ⊆ X' i :=
  fun _ hx => (mem_bad497.mp hx).1

/-- Carrier relative mass at `d = 9216k²`: `1/(10000·d·k) =
1/(92160000·k³)` (Sub438Trim `carrier_density438`). -/
theorem carrier_frac497 {k : ℕ} :
    1 / (10000 * d497 k * (k : ℝ)) = 1 / (92160000 * (k : ℝ) ^ 3) := by
  show (1 : ℝ) / (10000 * (9216 * (k : ℝ) ^ 2) * (k : ℝ)) =
    1 / (92160000 * (k : ℝ) ^ 3)
  congr 1
  ring

/-- **Trim dichotomy, disc form** (`trim_dichotomy497`): the
`Sub438Trim.trim438_spec438` alternative transcribed to finsets in
`G` with `F_ij(x,y) = 1_{W_j}(x+y)/γ_j`, `d = 9216k²`. Either kept
mass `≥ (1 - 1/(10000d))|X'_i|`, or a bad carrier `bad497 i j` with
`|C| ≥ (1/(10000dk))|X'_i|`, every row `< 1-ε`, double average
`≤ 1-ε`. -/
theorem trim_dichotomy497 {k : ℕ} (hk : 0 < k)
    {X' W Bv : Fin k → Finset G} (hX' : ∀ j, (X' j).Nonempty) (i : Fin k) :
    ((1 - 1 / (10000 * d497 k)) * ((X' i).card : ℝ) ≤
        ((kept497 X' W Bv i).card : ℝ)) ∨
      ∃ j, i < j ∧ (1 / (10000 * d497 k * (k : ℝ))) * ((X' i).card : ℝ) ≤
          ((bad497 X' W Bv i j).card : ℝ) ∧
        discNorm442 (Bv j) (W j) (X' j) (bad497 X' W Bv i j) ≤ 1 - eps497 k ∧
        ∀ x ∈ bad497 X' W Bv i j,
          discNorm442 (Bv j) (W j) (X' j) {x} < 1 - eps497 k := by
  classical
  set η : ℝ := 1 / (10000 * d497 k) with hηdef
  have hdpos : 0 < d497 k := d497_pos497 hk
  have hηpos : 0 < η := div_pos one_pos (mul_pos (by norm_num) hdpos)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hX'posR : (0 : ℝ) < ((X' i).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (hX' i)
  by_cases hmass : (1 - η) * ((X' i).card : ℝ) ≤
      ((kept497 X' W Bv i).card : ℝ)
  · exact Or.inl hmass
  · push_neg at hmass
    have hsub : kept497 X' W Bv i ⊆ X' i := kept497_subset X' W Bv i
    have hcardNat : ((X' i).card : ℝ) =
        (((X' i) \ kept497 X' W Bv i).card : ℝ) +
          ((kept497 X' W Bv i).card : ℝ) := by
      have h1 : ((X' i) \ kept497 X' W Bv i).card +
          (kept497 X' W Bv i).card = (X' i).card := by
        have hle : (kept497 X' W Bv i).card ≤ (X' i).card :=
          Finset.card_le_card hsub
        have hinter : kept497 X' W Bv i ∩ X' i = kept497 X' W Bv i :=
          Finset.inter_eq_left.mpr hsub
        rw [Finset.card_sdiff, hinter]
        omega
      exact_mod_cast h1.symm
    have hDcardR : η * ((X' i).card : ℝ) <
        (((X' i) \ kept497 X' W Bv i).card : ℝ) := by linarith [hmass, hcardNat]
    have hDsub : (X' i) \ kept497 X' W Bv i ⊆
        (Finset.univ.filter (fun j : Fin k => i < j)).biUnion
          (fun j => bad497 X' W Bv i j) := by
      intro x hx
      have hxX : x ∈ X' i := (Finset.mem_sdiff.mp hx).1
      have hxnot : x ∉ kept497 X' W Bv i := (Finset.mem_sdiff.mp hx).2
      rw [mem_kept497] at hxnot
      push_neg at hxnot
      obtain ⟨j, hij, hlt⟩ := hxnot hxX
      exact Finset.mem_biUnion.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩,
        mem_bad497.mpr ⟨hxX, hlt⟩⟩
    have hcardle : ((((X' i) \ kept497 X' W Bv i).card) : ℝ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((bad497 X' W Bv i j).card : ℝ) := by
      have h1 := Finset.card_le_card hDsub
      have h2 := Finset.card_biUnion_le
        (s := Finset.univ.filter (fun j : Fin k => i < j))
        (t := fun j => bad497 X' W Bv i j)
      have h12 := le_trans h1 h2
      exact_mod_cast h12
    by_cases hcar : ∃ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (η / (k : ℝ)) * ((X' i).card : ℝ) ≤
          ((bad497 X' W Bv i j).card : ℝ)
    · obtain ⟨j, hjt, hjcard⟩ := hcar
      have hij : i < j := (Finset.mem_filter.mp hjt).2
      have hrows : ∀ x ∈ bad497 X' W Bv i j,
          discNorm442 (Bv j) (W j) (X' j) {x} < 1 - eps497 k :=
        fun x hx => (mem_bad497.mp hx).2
      have hCposR : (0 : ℝ) < ((bad497 X' W Bv i j).card : ℝ) :=
        lt_of_lt_of_le (mul_pos (div_pos hηpos hkR) hX'posR) hjcard
      have hCne : (bad497 X' W Bv i j).Nonempty :=
        Finset.card_pos.mp (by exact_mod_cast hCposR)
      have hdisc : discNorm442 (Bv j) (W j) (X' j) (bad497 X' W Bv i j) ≤
          1 - eps497 k :=
        disc_le_of_rows_le497 (hX' j) hCne (fun x hx => (hrows x hx).le)
      refine Or.inr ⟨j, hij, ?_, hdisc, hrows⟩
      have heq : η / (k : ℝ) = 1 / (10000 * d497 k * (k : ℝ)) := by
        rw [hηdef, div_div]
      rwa [heq] at hjcard
    · push_neg at hcar
      exfalso
      have hsumle : (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            ((bad497 X' W Bv i j).card : ℝ)) ≤
          ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
            ((η / (k : ℝ)) * ((X' i).card : ℝ)) := by
        calc (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
              ((bad497 X' W Bv i j).card : ℝ))
            ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k => i < j),
                (η / (k : ℝ)) * ((X' i).card : ℝ) :=
              Finset.sum_le_sum fun j hj => (hcar j hj).le
          _ = ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
                ((η / (k : ℝ)) * ((X' i).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have htcardR : ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) ≤
          (k : ℝ) := by
        have hle : (Finset.univ.filter (fun j : Fin k => i < j)).card ≤ k := by
          refine le_trans (Finset.card_filter_le Finset.univ
            (fun j : Fin k => i < j)) ?_
          simp
        exact_mod_cast hle
      have hcoefnn : (0 : ℝ) ≤
          (η / (k : ℝ)) * ((X' i).card : ℝ) :=
        mul_nonneg (div_nonneg hηpos.le hkR.le) (Nat.cast_nonneg _)
      have hbound : ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
            ((η / (k : ℝ)) * ((X' i).card : ℝ)) ≤
          η * ((X' i).card : ℝ) := by
        calc ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
              ((η / (k : ℝ)) * ((X' i).card : ℝ))
            ≤ (k : ℝ) * ((η / (k : ℝ)) * ((X' i).card : ℝ)) :=
              mul_le_mul_of_nonneg_right htcardR hcoefnn
          _ = η * ((X' i).card : ℝ) := by
              field_simp
      linarith [hDcardR, hcardle, hsumle, hbound]

/-- **Kept branch passes Row over frozen targets** (`kept_row497`):
for `x ∈ kept497 i` and `i < j`, the `two_sided438` Row expectation
over the frozen target `↥(X'_j)` is `≥ 1 - ε`. No gain is needed in
this branch. (The consumed form with trimmed targets is Sub547's
nesting chain; see `.md`.) -/
theorem kept_row497 {k : ℕ} {X' W Bv : Fin k → Finset G}
    {i j : Fin k} (hij : i < j) {x : G} (hx : x ∈ kept497 X' W Bv i) :
    1 - eps497 k ≤ weightedExpect uniformWeight
      (fun y : ↥(X' j) => if x + (y : G) ∈ W j then (gamma497 (W j) (Bv j))⁻¹ else 0) := by
  rw [← disc_eq_weighted497]
  exact (mem_kept497.mp hx).2 j hij

/-! ## §2. β-centering: why direct deviation fails -/

/-- `discNorm442` at β-centring: the χ = 0 term is `β = |B|/|G|`,
not `1` (Sub446 `discNorm442_eq442`; Sub555 §1). -/
theorem disc_chi0_497 {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty) :
    ((discNorm442 B W X' T : ℝ) : ℂ) =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        (1 + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          Erdos787Analytic.Sub296SandersRel.relCoeff264 W ψ *
            (starRingEnd ℂ)
              (Erdos787Analytic.Sub296SandersRel.relCoeff264 T ψ) *
            (starRingEnd ℂ)
              (Erdos787Analytic.Sub296SandersRel.relCoeff264 X' ψ)) := by
  have hterm0 : Erdos787Analytic.Sub296SandersRel.relCoeff264 W (0 : AddChar G ℂ) *
      (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 T 0) *
        (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 X' 0) = 1 := by
    rw [Erdos787Analytic.Sub296SandersRel.relCoeff264_zero hW,
      Erdos787Analytic.Sub296SandersRel.relCoeff264_zero hT,
      Erdos787Analytic.Sub296SandersRel.relCoeff264_zero hX']
    simp
  have hsplit : (∑ ψ, Erdos787Analytic.Sub296SandersRel.relCoeff264 W ψ *
        (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 T ψ) *
          (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 X' ψ)) =
      1 + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        Erdos787Analytic.Sub296SandersRel.relCoeff264 W ψ *
          (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 T ψ) *
            (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 X' ψ) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun ψ => Erdos787Analytic.Sub296SandersRel.relCoeff264 W ψ *
        (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 T ψ) *
          (starRingEnd ℂ) (Erdos787Analytic.Sub296SandersRel.relCoeff264 X' ψ))
      (Finset.mem_univ (0 : AddChar G ℂ))
    rw [hterm0] at h
    exact h.symm
  rw [Erdos787Analytic.Sub446Cor.discNorm442_eq442 hB hW hX' hT, hsplit]

/-- **β-centering obstruction** (Sub555 `rowFail_not_deviation496`
form): `D ≤ 1-ε` with `D = β` gives `|D-β| = 0`; RowFail alone
supplies no deviation from β and hence no KM/Sub334 trigger. -/
theorem rowFail_not_deviation497 :
    ∃ D β ε : ℝ, 0 < ε ∧ 0 ≤ β ∧ β ≤ 1 ∧ D ≤ 1 - ε ∧ ¬ ε ≤ |D - β| :=
  ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-! ## §3. Partition-form Bohr-translate averaging -/

/-- Pigeonhole: some score is at least the average. -/
theorem exists_score_ge497 {ι : Type*} [DecidableEq ι] {T : Finset ι}
    (hT : T.Nonempty) {f : ι → ℝ} {A : ℝ}
    (h : (T.card : ℝ) * A ≤ ∑ t ∈ T, f t) : ∃ t ∈ T, A ≤ f t := by
  by_contra hc
  push_neg at hc
  obtain ⟨t0, ht0⟩ := hT
  have hlt : (∑ t ∈ T, f t) < ∑ _t ∈ T, A :=
    Finset.sum_lt_sum (fun t ht => (hc t ht).le) ⟨t0, ht0, hc t0 ht0⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith [h, hlt]

/-- **Partition averaging** (`exists_piece_gain497`). `B0` is
partitioned by pieces `P t` (`t ∈ Tpc`, sum identities `hsumW`,
`hsumCard`); a subfamily `TU` of total mass `R < |B0|` is
carrier-low (`hTUlow`). Then some complementary piece has density
`≥ γ(1 + εR/(|B0|-R))`. The partition package is the hypothesis —
see §4 for its failure for same-Γ Bohr pieces. -/
theorem exists_piece_gain497 {B0 W : Finset G} {ε R : ℝ}
    {ι : Type*} [DecidableEq ι] {Tpc TU : Finset ι} {P : ι → Finset G}
    (hTU : TU ⊆ Tpc) (hB0pos : (0 : ℝ) < (B0.card : ℝ))
    (hRlt : R < (B0.card : ℝ)) (hRnn : 0 ≤ R) (hε0 : 0 ≤ ε)
    (hsumW : ∑ t ∈ Tpc, ((W ∩ P t).card : ℝ) = (W.card : ℝ))
    (hsumCard : ∑ t ∈ Tpc, ((P t).card : ℝ) = (B0.card : ℝ))
    (hTUcard : ∑ t ∈ TU, ((P t).card : ℝ) = R)
    (hγB : gamma497 W B0 * (B0.card : ℝ) = (W.card : ℝ))
    (hTUlow : ∑ t ∈ TU, ((W ∩ P t).card : ℝ) ≤ gamma497 W B0 * (1 - ε) * R) :
    ∃ t ∈ Tpc, t ∉ TU ∧
      gamma497 W B0 * (1 + ε * R / ((B0.card : ℝ) - R)) ≤ dens497 W (P t) := by
  classical
  set Tc : Finset ι := Tpc \ TU with hTcdef
  have hγnn : 0 ≤ gamma497 W B0 := gamma497_nonneg497 W B0
  have hdiffpos : (0 : ℝ) < (B0.card : ℝ) - R := sub_pos.mpr hRlt
  have hsumCcard : ∑ t ∈ Tc, ((P t).card : ℝ) = (B0.card : ℝ) - R := by
    have h := Finset.sum_sdiff hTU (f := fun t => ((P t).card : ℝ))
    rw [hsumCard, hTUcard] at h
    linarith [h]
  have hTcne : Tc.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsumCcard
    linarith [hsumCcard, hdiffpos]
  have hsumCWge : gamma497 W B0 * ((B0.card : ℝ) - R) + gamma497 W B0 * ε * R ≤
      ∑ t ∈ Tc, ((W ∩ P t).card : ℝ) := by
    have h := Finset.sum_sdiff hTU (f := fun t => ((W ∩ P t).card : ℝ))
    rw [hsumW] at h
    have hTUle := hTUlow
    have hγB' : (W.card : ℝ) = gamma497 W B0 * (B0.card : ℝ) := hγB.symm
    linarith [h, hTUle, hγB']
  set fac : ℝ := gamma497 W B0 * (1 + ε * R / ((B0.card : ℝ) - R)) with hfacdef
  have hfacnn : 0 ≤ fac := by
    rw [hfacdef]
    exact mul_nonneg hγnn (by positivity)
  have hfacmul : fac * ((B0.card : ℝ) - R) =
      gamma497 W B0 * ((B0.card : ℝ) - R) + gamma497 W B0 * ε * R := by
    rw [hfacdef]
    field_simp [hdiffpos.ne']
  by_contra hcon
  push_neg at hcon
  have hpt : ∀ t ∈ Tc, ((W ∩ P t).card : ℝ) ≤ fac * ((P t).card : ℝ) := by
    intro t ht
    rcases Nat.eq_zero_or_pos (P t).card with hpc | hpc
    · have hwc : ((W ∩ P t).card : ℝ) = 0 := by
        have hle : (W ∩ P t).card ≤ (P t).card :=
          Finset.card_le_card Finset.inter_subset_right
        rw [hpc] at hle
        simp [Nat.eq_zero_of_le_zero hle]
      rw [hwc, hpc]
      simp
    · have hpcR : (0 : ℝ) < ((P t).card : ℝ) := by exact_mod_cast hpc
      have htT : t ∈ Tpc := (Finset.mem_sdiff.mp ht).1
      have htnot : t ∉ TU := (Finset.mem_sdiff.mp ht).2
      have hlt := hcon t htT htnot
      unfold dens497 at hlt
      have hlt2 : ((W ∩ P t).card : ℝ) < fac * ((P t).card : ℝ) :=
        (div_lt_iff₀ hpcR).mp hlt
      exact hlt2.le
  have hexstrict : ∃ t ∈ Tc, ((W ∩ P t).card : ℝ) < fac * ((P t).card : ℝ) := by
    have hexpos : ∃ t ∈ Tc, (0 : ℝ) < ((P t).card : ℝ) := by
      by_contra hne
      push_neg at hne
      have hzero : ∀ t ∈ Tc, ((P t).card : ℝ) = 0 :=
        fun t ht => le_antisymm (hne t ht) (Nat.cast_nonneg _)
      rw [Finset.sum_congr rfl (fun t ht => hzero t ht), Finset.sum_const_zero] at hsumCcard
      linarith [hsumCcard, hdiffpos]
    obtain ⟨t0, ht0, hpos0⟩ := hexpos
    refine ⟨t0, ht0, ?_⟩
    have htT : t0 ∈ Tpc := (Finset.mem_sdiff.mp ht0).1
    have htnot : t0 ∉ TU := (Finset.mem_sdiff.mp ht0).2
    have hlt := hcon t0 htT htnot
    unfold dens497 at hlt
    exact (div_lt_iff₀ hpos0).mp hlt
  have hsumlt : (∑ t ∈ Tc, ((W ∩ P t).card : ℝ)) <
      ∑ t ∈ Tc, fac * ((P t).card : ℝ) :=
    Finset.sum_lt_sum hpt hexstrict
  rw [← Finset.mul_sum, hsumCcard, hfacmul] at hsumlt
  linarith [hsumlt, hsumCWge]

/-- Row count identity: the disc singleton sum is the translate
intersection count times `γ⁻¹`. -/
theorem sum_row_eq_card497 {B W X' : Finset G} (x : G) :
    (∑ y ∈ X', if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) =
      ((W ∩ piece497 x X').card : ℝ) * ((W.card : ℝ) / (B.card : ℝ))⁻¹ := by
  have hpiece : W ∩ piece497 x X' =
      (X'.filter (fun y => x + y ∈ W)).image (fun y => x + y) := by
    ext z
    simp only [piece497, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hzW, y, hyX, rfl⟩
      exact ⟨y, ⟨hyX, hzW⟩, rfl⟩
    · rintro ⟨y, ⟨hyX, hzW⟩, rfl⟩
      exact ⟨hzW, y, hyX, rfl⟩
  have hcard : ((W ∩ piece497 x X').card : ℝ) =
      ((X'.filter (fun y => x + y ∈ W)).card : ℝ) := by
    rw [hpiece, Finset.card_image_of_injective _
      (fun a b hab => add_left_cancel hab)]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, ← hcard]

/-- `discNorm442 … {x}` in count form. -/
theorem disc_eq_div497 {B W X' : Finset G} (x : G) :
    discNorm442 B W X' {x} =
      ((W ∩ piece497 x X').card : ℝ) / (gamma497 W B * (X'.card : ℝ)) := by
  rw [disc_singleton497, sum_row_eq_card497]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Carrier row ⇒ low translate** (`row_low_card497`): a bad row
at `x` bounds `|W ∩ (x+X')| ≤ γ(1-ε)|X'|`. -/
theorem row_low_card497 {B W X' : Finset G} {ε : ℝ}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty) {x : G}
    (hrow : discNorm442 B W X' {x} < 1 - ε) :
    ((W ∩ piece497 x X').card : ℝ) ≤ gamma497 W B * (1 - ε) * (X'.card : ℝ) := by
  have hγpos : 0 < gamma497 W B := gamma497_pos497 hW hB
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  rw [disc_eq_div497] at hrow
  have h := (div_lt_iff₀ (mul_pos hγpos hX'pos)).mp hrow
  calc ((W ∩ piece497 x X').card : ℝ) ≤ (1 - ε) * (gamma497 W B * (X'.card : ℝ)) :=
        h.le
    _ = gamma497 W B * (1 - ε) * (X'.card : ℝ) := by ring

/-- **Carrier gain, partition form** (`row_gain497_pair`). Carrier
translates `x+X'` for `x ∈ C'` (every row `< 1-ε`) form the low
subfamily `TU` of a partition of `B0` by pieces `P t`; then some
complementary piece gains `γ(1 + α_j/d)` and a fortiori
`γ(1 + α_jγ_j/d²)`, `d = 9216k²`, `γ = γ_j`, `α_j = |X'|/|B0|`. -/
theorem row_gain497_pair {k : ℕ} (hk : 1 ≤ k)
    {B0 W Xj : Finset G}
    (hB0 : B0.Nonempty) (hW : W.Nonempty) (hXj : Xj.Nonempty) (hWB : W ⊆ B0)
    {C' : Finset G}
    (hC'low : ∀ x ∈ C', discNorm442 B0 W Xj {x} < 1 - eps497 k)
    {ι : Type*} [DecidableEq ι] {Tpc TU : Finset ι} {P : ι → Finset G}
    (hTUsub : TU ⊆ Tpc) (hTUne : TU.Nonempty)
    (hTUcarrier : ∀ t ∈ TU, ∃ x ∈ C', P t = piece497 x Xj)
    (hsumW : ∑ t ∈ Tpc, ((W ∩ P t).card : ℝ) = (W.card : ℝ))
    (hsumCard : ∑ t ∈ Tpc, ((P t).card : ℝ) = (B0.card : ℝ))
    (hRlt : (TU.card : ℝ) * (Xj.card : ℝ) < (B0.card : ℝ)) :
    ∃ t ∈ Tpc, t ∉ TU ∧
      gamma497 W B0 * (1 + alpha497 Xj B0 / d497 k) ≤ dens497 W (P t) ∧
      gamma497 W B0 * (1 + alpha497 Xj B0 * gamma497 W B0 / (d497 k) ^ 2) ≤
        dens497 W (P t) := by
  classical
  set R : ℝ := (TU.card : ℝ) * (Xj.card : ℝ) with hRdef
  have hB0pos : (0 : ℝ) < (B0.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB0
  have hXjpos : (0 : ℝ) < (Xj.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hXj
  have hTUcard1 : (1 : ℝ) ≤ (TU.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTUne
  have hTUcard : ∑ t ∈ TU, ((P t).card : ℝ) = R := by
    have h1 : ∀ t ∈ TU, ((P t).card : ℝ) = (Xj.card : ℝ) := by
      intro t ht
      obtain ⟨x, _hx, hPt⟩ := hTUcarrier t ht
      rw [hPt, piece497_card_real497]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hRdef]
  have hTUlow : ∑ t ∈ TU, ((W ∩ P t).card : ℝ) ≤
      gamma497 W B0 * (1 - eps497 k) * R := by
    have h1 : ∀ t ∈ TU, ((W ∩ P t).card : ℝ) ≤
        gamma497 W B0 * (1 - eps497 k) * (Xj.card : ℝ) := by
      intro t ht
      obtain ⟨x, hxC, hPt⟩ := hTUcarrier t ht
      rw [hPt]
      exact row_low_card497 hB0 hW hXj (hC'low x hxC)
    calc (∑ t ∈ TU, ((W ∩ P t).card : ℝ))
        ≤ ∑ _t ∈ TU, gamma497 W B0 * (1 - eps497 k) * (Xj.card : ℝ) :=
          Finset.sum_le_sum h1
      _ = gamma497 W B0 * (1 - eps497 k) * R := by
          rw [Finset.sum_const, nsmul_eq_mul, hRdef]; ring
  obtain ⟨t, htT, htnot, ht⟩ :=
    exists_piece_gain497 hTUsub hB0pos hRlt (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) (eps497_nonneg497 k) hsumW hsumCard hTUcard
      (gamma497_mul_card497 hB0) hTUlow
  refine ⟨t, htT, htnot, ?_, ?_⟩
  · -- factor comparison: εR/(B0-R) ≥ α_j/d
    have hγnn : 0 ≤ gamma497 W B0 := gamma497_nonneg497 W B0
    have hRge : (Xj.card : ℝ) ≤ R := by
      rw [hRdef]
      calc (Xj.card : ℝ) = 1 * (Xj.card : ℝ) := (one_mul _).symm
        _ ≤ (TU.card : ℝ) * (Xj.card : ℝ) :=
            mul_le_mul_of_nonneg_right hTUcard1 hXjpos.le
    have hdiffpos : (0 : ℝ) < (B0.card : ℝ) - R := sub_pos.mpr hRlt
    have hstep1 : eps497 k * ((Xj.card : ℝ) / (B0.card : ℝ)) ≤
        eps497 k * R / ((B0.card : ℝ) - R) := by
      have hεnn : 0 ≤ eps497 k := eps497_nonneg497 k
      have ha : eps497 k * R / (B0.card : ℝ) ≤ eps497 k * R / ((B0.card : ℝ) - R) := by
        by_cases hεR : eps497 k * R = 0
        · rw [hεR]; simp [hB0pos.ne', hdiffpos.ne']
        · have hpos : 0 < eps497 k * R := lt_of_le_of_ne
            (mul_nonneg hεnn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (Ne.symm hεR)
          exact div_le_div_of_nonneg_left hpos.le hdiffpos
            (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      have hb : eps497 k * ((Xj.card : ℝ) / (B0.card : ℝ)) ≤
          eps497 k * R / (B0.card : ℝ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRge hεnn) hB0pos.le
      exact le_trans hb ha
    have hstep2 : alpha497 Xj B0 / d497 k ≤
        eps497 k * R / ((B0.card : ℝ) - R) := by
      have heq : alpha497 Xj B0 / d497 k =
          eps497 k * ((Xj.card : ℝ) / (B0.card : ℝ)) := by
        show ((Xj.card : ℝ) / (B0.card : ℝ)) / d497 k =
          (1 / d497 k) * ((Xj.card : ℝ) / (B0.card : ℝ))
        rw [div_eq_mul_one_div, one_div, mul_comm]
      rw [heq]
      exact hstep1
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hstep2] :
      (1 : ℝ) + alpha497 Xj B0 / d497 k ≤
        1 + eps497 k * R / ((B0.card : ℝ) - R)) hγnn) ht
  · -- weaker α-form: α γ_j / d² ≤ α / d
    have hγnn : 0 ≤ gamma497 W B0 := gamma497_nonneg497 W B0
    have hαnn : 0 ≤ alpha497 Xj B0 :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hdpos : 0 < d497 k := d497_pos497 (by omega)
    have hγd : gamma497 W B0 ≤ d497 k :=
      le_trans (gamma497_le_one497 hB0 hWB) (one_le_d497497 hk)
    have hle : alpha497 Xj B0 * gamma497 W B0 / (d497 k) ^ 2 ≤
        alpha497 Xj B0 / d497 k := by
      have heq : alpha497 Xj B0 * gamma497 W B0 / (d497 k) ^ 2 =
          (alpha497 Xj B0 / d497 k) * (gamma497 W B0 / d497 k) := by
        rw [pow_two]
        exact (div_mul_div_comm _ _ _ _).symm
      rw [heq]
      calc (alpha497 Xj B0 / d497 k) * (gamma497 W B0 / d497 k)
          ≤ (alpha497 Xj B0 / d497 k) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hdpos).mpr hγd)
              (div_nonneg hαnn hdpos.le)
        _ = alpha497 Xj B0 / d497 k := mul_one _
    have hfirst : gamma497 W B0 * (1 + alpha497 Xj B0 / d497 k) ≤ dens497 W (P t) := by
      -- reuse previous bullet's bound via ht and factor comparison
      have hγnn' : 0 ≤ gamma497 W B0 := hγnn
      have hRge : (Xj.card : ℝ) ≤ R := by
        rw [hRdef]
        calc (Xj.card : ℝ) = 1 * (Xj.card : ℝ) := (one_mul _).symm
          _ ≤ (TU.card : ℝ) * (Xj.card : ℝ) :=
              mul_le_mul_of_nonneg_right hTUcard1 hXjpos.le
      have hdiffpos : (0 : ℝ) < (B0.card : ℝ) - R := sub_pos.mpr hRlt
      have hstep1 : eps497 k * ((Xj.card : ℝ) / (B0.card : ℝ)) ≤
          eps497 k * R / ((B0.card : ℝ) - R) := by
        have hεnn : 0 ≤ eps497 k := eps497_nonneg497 k
        have ha : eps497 k * R / (B0.card : ℝ) ≤
            eps497 k * R / ((B0.card : ℝ) - R) := by
          by_cases hεR : eps497 k * R = 0
          · rw [hεR]; simp [hB0pos.ne', hdiffpos.ne']
          · have hpos : 0 < eps497 k * R := lt_of_le_of_ne
              (mul_nonneg hεnn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (Ne.symm hεR)
            exact div_le_div_of_nonneg_left hpos.le hdiffpos
              (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        have hb : eps497 k * ((Xj.card : ℝ) / (B0.card : ℝ)) ≤
            eps497 k * R / (B0.card : ℝ) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRge hεnn) hB0pos.le
        exact le_trans hb ha
      have heq : alpha497 Xj B0 / d497 k =
          eps497 k * ((Xj.card : ℝ) / (B0.card : ℝ)) := by
        show ((Xj.card : ℝ) / (B0.card : ℝ)) / d497 k =
          (1 / d497 k) * ((Xj.card : ℝ) / (B0.card : ℝ))
        rw [div_eq_mul_one_div, one_div, mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hstep1, heq.le] :
        (1 : ℝ) + alpha497 Xj B0 / d497 k ≤
          1 + eps497 k * R / ((B0.card : ℝ) - R)) hγnn') ht
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hle] :
      (1 : ℝ) + alpha497 Xj B0 * gamma497 W B0 / (d497 k) ^ 2 ≤
        1 + alpha497 Xj B0 / d497 k) hγnn) hfirst

/-- Volume of a same-Γ Bohr piece (SubSets `pow_card_mul_le_card_bohrSet`). -/
theorem vol_bohr_piece497 {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    (hρ'0 : 0 ≤ ρ') (hρ'2 : ρ' ≤ 2) (ctr : G) :
    ((ρ' / 10) ^ Γ.card) * (Fintype.card G : ℝ) ≤
      ((piece497 ctr (bohrSet Γ ρ')).card : ℝ) := by
  rw [piece497_card_real497]
  exact pow_card_mul_le_card_bohrSet hρ'0 hρ'2

/-- Relative volume form: `|B'| ≥ (ρ'/10)^{|Γ|}·|B_j|`. -/
theorem vol_bohr_piece_rel497 {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    (hρ'0 : 0 ≤ ρ') (hρ'2 : ρ' ≤ 2) {Bj : Finset G} (ctr : G) :
    ((ρ' / 10) ^ Γ.card) * (Bj.card : ℝ) ≤
      ((piece497 ctr (bohrSet Γ ρ')).card : ℝ) := by
  have hnn : (0 : ℝ) ≤ (ρ' / 10) ^ Γ.card :=
    pow_nonneg (div_nonneg hρ'0 (by norm_num)) _
  have hBjle : (Bj.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    have h : Bj.card ≤ Fintype.card G := by
      have h2 := Finset.card_le_univ Bj
      simpa using h2
    exact_mod_cast h
  exact le_trans (mul_le_mul_of_nonneg_left hBjle hnn)
    (vol_bohr_piece497 hρ'0 hρ'2 ctr)

/-- Regular subradius existence (BohrRegular `exists_isRegularBohr_dilate`):
some `ρ' ∈ [ρ/2, ρ]` is regular — rank cost applies to Γ, not ρ'. -/
theorem exists_regular_subradius497 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr Γ ρ' ∧ 0 < ρ' := by
  obtain ⟨ρ', h1, h2, h3⟩ :=
    Erdos787Analytic.exists_isRegularBohr_dilate (Γ := Γ) hρ0 hρ2
  exact ⟨ρ', h1, h2, h3, lt_of_lt_of_le (by linarith [hρ0]) h1⟩

/-- **Row gain at a step, partition package form** (`row_gain497`):
carrier branch at `(i0,j0)` + partition of `B_{j0}` whose low
subfamily is the carrier translates and whose complementary pieces
are same-Γ Bohr translates `ctr + Bohr(Γ,ρ')` (regular `ρ'` by
hypothesis; existence in §3) ⇒ specified successor `γ' = update γ j0
(dens)`, `γ'_l ≥ γ_l`, `γ_{j0}(1+α_j/d) ≤ γ'_{j0}` (a fortiori the
`αγ/d²` form), `X'' ⊆ S`, `W''` doubles preserved, volume bound,
rank of the new Bohr set `= |Γ|` (cost 0). -/
theorem row_gain497 {k : ℕ} (hk : 1 ≤ k)
    {X' W Bv : Fin k → Finset G} {γ : Fin k → ℝ} {S : Finset G}
    {i0 j0 : Fin k}
    (hγ : ∀ j, γ j = gamma497 (W j) (Bv j))
    (hγpos : ∀ j, 0 < γ j) (hγle1 : ∀ j, γ j ≤ 1)
    (hXS : ∀ l, X' l ⊆ S)
    (hWdouble : ∀ l, ∀ w ∈ W l, ∃ z ∈ S, w = z + z)
    (hX'ne : ∀ j, (X' j).Nonempty) (hWne : ∀ j, (W j).Nonempty)
    (hBvne : ∀ j, (Bv j).Nonempty)
    (hWsub : ∀ j, W j ⊆ Bv j)
    {C' : Finset G}
    (hC'sub : C' ⊆ bad497 X' W Bv i0 j0) (hC'ne : C'.Nonempty)
    {ι : Type*} [DecidableEq ι] {Tpc TU : Finset ι} {P : ι → Finset G}
    (hTUsub : TU ⊆ Tpc) (hTUne : TU.Nonempty)
    (hTUcarrier : ∀ t ∈ TU, ∃ x ∈ C', P t = piece497 x (X' j0))
    (hsumW : ∑ t ∈ Tpc, ((W j0 ∩ P t).card : ℝ) = ((W j0).card : ℝ))
    (hsumCard : ∑ t ∈ Tpc, ((P t).card : ℝ) = ((Bv j0).card : ℝ))
    (hRlt : (TU.card : ℝ) * ((X' j0).card : ℝ) < ((Bv j0).card : ℝ))
    {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    (hρ'0 : 0 ≤ ρ') (hρ'2 : ρ' ≤ 2) (_hreg' : IsRegularBohr Γ ρ')
    (hBohr : ∀ t ∈ Tpc, t ∉ TU → ∃ ctr : G, P t = piece497 ctr (bohrSet Γ ρ')) :
    ∃ (γ' : Fin k → ℝ) (X'' W'' : Fin k → Finset G) (t : ι) (ctr : G),
      P t = piece497 ctr (bohrSet Γ ρ') ∧
      (∀ l, γ l ≤ γ' l) ∧
      γ j0 * (1 + alpha497 (X' j0) (Bv j0) / d497 k) ≤ γ' j0 ∧
      γ j0 * (1 + alpha497 (X' j0) (Bv j0) * γ j0 / (d497 k) ^ 2) ≤ γ' j0 ∧
      γ' j0 = dens497 (W j0) (piece497 ctr (bohrSet Γ ρ')) ∧
      (∀ l, X'' l ⊆ S) ∧
      (∀ l, ∀ w ∈ W'' l, ∃ z ∈ S, w = z + z) ∧
      W'' j0 ⊆ W j0 ∧ X'' j0 ⊆ X' j0 ∧
      ((W'' j0).card : ℝ) =
        γ' j0 * ((piece497 ctr (bohrSet Γ ρ')).card : ℝ) ∧
      ((ρ' / 10) ^ Γ.card) * (Fintype.card G : ℝ) ≤
        ((piece497 ctr (bohrSet Γ ρ')).card : ℝ) := by
  classical
  have hC'low : ∀ x ∈ C', discNorm442 (Bv j0) (W j0) (X' j0) {x} < 1 - eps497 k :=
    fun x hx => (mem_bad497.mp (hC'sub hx)).2
  obtain ⟨t, htT, htTU, hgain1, hgain2⟩ :=
    row_gain497_pair hk (hBvne j0) (hWne j0) (hX'ne j0) (hWsub j0)
      hC'low hTUsub hTUne hTUcarrier hsumW hsumCard hRlt
  obtain ⟨ctr, hctr⟩ := hBohr t htT htTU
  set B' : Finset G := piece497 ctr (bohrSet Γ ρ') with hB'def
  set γ' : Fin k → ℝ := Function.update γ j0 (dens497 (W j0) B') with hγ'def
  set X'' : Fin k → Finset G :=
    Function.update X' j0 (X' j0 ∩ B') with hX''def
  set W'' : Fin k → Finset G :=
    Function.update W j0 (W j0 ∩ B') with hW''def
  have hγ'j0 : γ' j0 = dens497 (W j0) B' := by
    rw [hγ'def, Function.update_self]
  have hgain1' : γ j0 * (1 + alpha497 (X' j0) (Bv j0) / d497 k) ≤ γ' j0 := by
    rw [hγ'j0, hγ j0, ← hctr]
    exact hgain1
  have hgain2' : γ j0 * (1 + alpha497 (X' j0) (Bv j0) * γ j0 / (d497 k) ^ 2) ≤
      γ' j0 := by
    rw [hγ'j0, hγ j0, ← hctr]
    exact hgain2
  have hmono : ∀ l, γ l ≤ γ' l := by
    intro l
    by_cases hl : l = j0
    · rw [hl]
      have hαnn : 0 ≤ alpha497 (X' j0) (Bv j0) / d497 k :=
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (d497_pos497 (by omega)).le
      calc γ j0 = γ j0 * 1 := (mul_one _).symm
        _ ≤ γ j0 * (1 + alpha497 (X' j0) (Bv j0) / d497 k) :=
            mul_le_mul_of_nonneg_left (by linarith [hαnn]) (hγpos j0).le
        _ ≤ γ' j0 := hgain1'
    · have heq : γ' l = γ l := by rw [hγ'def, Function.update_of_ne hl]
      rw [heq]
  have hX''j0 : X'' j0 = X' j0 ∩ B' := by rw [hX''def, Function.update_self]
  have hW''j0 : W'' j0 = W j0 ∩ B' := by rw [hW''def, Function.update_self]
  have hB'pos : (0 : ℝ) < (B'.card : ℝ) := by
    have hne : (bohrSet Γ ρ').Nonempty := ⟨0, zero_mem_bohrSet hρ'0⟩
    have hcard : (B'.card : ℝ) = ((bohrSet Γ ρ').card : ℝ) := by
      rw [hB'def, piece497_card_real497]
    rw [hcard]
    exact_mod_cast Finset.card_pos.mpr hne
  have hcardW : ((W'' j0).card : ℝ) = γ' j0 * (B'.card : ℝ) := by
    rw [hW''j0, hγ'j0]
    unfold dens497
    field_simp [hB'pos.ne']
  refine ⟨γ', X'', W'', t, ctr, hctr, hmono, hgain1', hgain2', hγ'j0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = j0
    · rw [hl, hX''j0]
      exact Finset.Subset.trans Finset.inter_subset_left (hXS j0)
    · have heq : X'' l = X' l := by rw [hX''def, Function.update_of_ne hl]
      rw [heq]
      exact hXS l
  · intro l w hw
    by_cases hl : l = j0
    · rw [hl] at hw
      rw [hW''j0] at hw
      exact hWdouble j0 w (Finset.mem_of_mem_inter_left hw)
    · have heq : W'' l = W l := by rw [hW''def, Function.update_of_ne hl]
      rw [heq] at hw
      exact hWdouble l w hw
  · rw [hW''j0]; exact Finset.inter_subset_left
  · rw [hX''j0]; exact Finset.inter_subset_left
  · exact hcardW
  · rw [← hB'def]
    exact vol_bohr_piece497 hρ'0 hρ'2 ctr

/-! ## §4. Countermodel: same-Γ averaging gain is false -/

section Countermodel497

/-- Second-coordinate character on `ZMod 2 × ZMod 4`. -/
noncomputable def chi2nd497 : AddChar (ZMod 2 × ZMod 4) ℂ :=
  (AddChar.zmodChar 4 (show (Complex.I) ^ 4 = 1 by norm_num [pow_succ])).compAddMonoidHom
    (AddMonoidHom.snd (ZMod 2) (ZMod 4))

/-- First-coordinate (parity) character. -/
noncomputable def chi1st497 : AddChar (ZMod 2 × ZMod 4) ℂ :=
  (AddChar.zmodChar 2 (show (-1 : ℂ) ^ 2 = 1 by norm_num)).compAddMonoidHom
    (AddMonoidHom.fst (ZMod 2) (ZMod 4))

theorem chi2nd497_apply (p : ZMod 2 × ZMod 4) :
    chi2nd497 p = (Complex.I) ^ (p.2).val := by
  simp [chi2nd497, AddChar.zmodChar_apply]

theorem chi1st497_apply (p : ZMod 2 × ZMod 4) :
    chi1st497 p = (-1 : ℂ) ^ (p.1).val := by
  simp [chi1st497, AddChar.zmodChar_apply]

/-- Interval in the second coordinate cut out by `χ₂nd`. -/
noncomputable def I497 (ρ : ℝ) : Finset (ZMod 4) :=
  Finset.univ.filter (fun b => ‖(Complex.I) ^ (b.val) - 1‖ ≤ ρ)

/-- `Γ = {χ₂nd}`. -/
noncomputable def Gamma497 : Finset (AddChar (ZMod 2 × ZMod 4) ℂ) := {chi2nd497}

/-- `Γ' = {χ₂nd, χ₁st}` (rank +1). -/
noncomputable def Gamma'497 : Finset (AddChar (ZMod 2 × ZMod 4) ℂ) :=
  {chi2nd497, chi1st497}

/-- The model Bohr set `B0 = Bohr(Γ,ρ) = ZMod2 × I_ρ`. -/
noncomputable def B497 (ρ : ℝ) : Finset (ZMod 2 × ZMod 4) := bohrSet Gamma497 ρ

/-- `W = X'_j = {0} × I_ρ` (even parity fibre). -/
noncomputable def W497 (ρ : ℝ) : Finset (ZMod 2 × ZMod 4) := {0} ×ˢ I497 ρ

/-- `X'_i = carrier = {1} × I_ρ` (odd parity fibre). -/
noncomputable def Xi497 (ρ : ℝ) : Finset (ZMod 2 × ZMod 4) := {1} ×ˢ I497 ρ

theorem bohr497_eq (ρ : ℝ) : B497 ρ = Finset.univ ×ˢ I497 ρ := by
  ext p
  simp [B497, Gamma497, mem_bohrSet, I497, chi2nd497_apply, Finset.mem_product,
    and_comm]

theorem I497_pos497 {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < (I497 ρ).card := by
  apply Finset.card_pos.mpr
  refine ⟨0, ?_⟩
  simp [I497, hρ]

theorem card_B497 (ρ : ℝ) : (B497 ρ).card = 2 * (I497 ρ).card := by
  rw [bohr497_eq, Finset.card_product, Finset.card_univ, ZMod.card 2]

theorem card_W497 (ρ : ℝ) : (W497 ρ).card = (I497 ρ).card := by
  rw [W497, Finset.card_product, Finset.card_singleton, one_mul]

theorem gamma_counter497 {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gamma497 (W497 ρ) (B497 ρ) = 1 / 2 := by
  have hI : (0 : ℝ) < ((I497 ρ).card : ℝ) := by
    exact_mod_cast I497_pos497 hρ
  show ((W497 ρ).card : ℝ) / ((B497 ρ).card : ℝ) = 1 / 2
  rw [card_W497, card_B497]
  push_cast
  field_simp [hI.ne']

theorem alpha_counter497 {ρ : ℝ} (hρ : 0 ≤ ρ) :
    alpha497 (W497 ρ) (B497 ρ) = 1 / 2 := gamma_counter497 hρ

theorem zmod2_cases497 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  have hcast : ((a.val : ℕ) : ZMod 2) = a := ZMod.natCast_zmod_val a
  rcases hval with h | h
  · left
    rw [← hcast, h]
    simp
  · right
    rw [← hcast, h]
    simp

/-- Every carrier row in the model is `0`: odd + even is odd, hence
outside `W`. -/
theorem disc_counter497 {ρ : ℝ} {x : ZMod 2 × ZMod 4} (hx : x ∈ Xi497 ρ) :
    discNorm442 (B497 ρ) (W497 ρ) (W497 ρ) {x} = 0 := by
  have hx1 : x.1 = 1 := by
    have h := (Finset.mem_product.mp hx).1
    exact Finset.mem_singleton.mp h
  rw [disc_singleton497]
  have hsum : (∑ y ∈ W497 ρ,
      if x + y ∈ W497 ρ then (((W497 ρ).card : ℝ) / ((B497 ρ).card : ℝ))⁻¹ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have hy1 : y.1 = 0 := by
      have h := (Finset.mem_product.mp hy).1
      exact Finset.mem_singleton.mp h
    have hxy1 : (x + y).1 = 1 := by
      have h : (x + y).1 = x.1 + y.1 := rfl
      rw [h, hx1, hy1, add_zero]
    have hnot : x + y ∉ W497 ρ := by
      intro hm
      have h0 : (x + y).1 = 0 :=
        Finset.mem_singleton.mp (Finset.mem_product.mp hm).1
      rw [hxy1] at h0
      exact one_ne_zero h0
    rw [if_neg hnot]
  rw [hsum, zero_div]

/-- Every same-Γ Bohr translate piece in the model has density
`≤ γ = 1/2`: the piece is parity-full in the first coordinate, so
`W ∩ piece` injects into `{0} × I'`. -/
theorem dens_le_half497 {ρ0 ρ' : ℝ} (hρ0 : 0 ≤ ρ0) (hρ' : 0 ≤ ρ')
    (t : ZMod 2 × ZMod 4) :
    dens497 (W497 ρ0) (piece497 t (B497 ρ')) ≤ 1 / 2 := by
  have hI'posR : (0 : ℝ) < ((I497 ρ').card : ℝ) := by
    exact_mod_cast I497_pos497 hρ'
  have hpiececard : ((piece497 t (B497 ρ')).card : ℝ) =
      2 * ((I497 ρ').card : ℝ) := by
    rw [piece497_card_real497, card_B497]
    push_cast
    ring
  have hsub : W497 ρ0 ∩ piece497 t (B497 ρ') ⊆
      {0} ×ˢ (I497 ρ').image (fun b => t.2 + b) := by
    intro p hp
    obtain ⟨hpW, hppiece⟩ := Finset.mem_inter.mp hp
    have hp1 : p.1 = 0 :=
      Finset.mem_singleton.mp (Finset.mem_product.mp hpW).1
    have hppiece' : p ∈ (B497 ρ').image (fun q => t + q) := hppiece
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hppiece'
    have hq2 : q.2 ∈ I497 ρ' := by
      rw [bohr497_eq] at hq
      exact (Finset.mem_product.mp hq).2
    have hp2 : p.2 ∈ (I497 ρ').image (fun b => t.2 + b) := by
      refine Finset.mem_image.mpr ⟨q.2, hq2, ?_⟩
      exact congrArg Prod.snd hqp
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp1, hp2⟩
  have hcardle : ((W497 ρ0 ∩ piece497 t (B497 ρ')).card : ℝ) ≤
      ((I497 ρ').card : ℝ) := by
    have hn : (W497 ρ0 ∩ piece497 t (B497 ρ')).card ≤
        ({(0 : ZMod 2)} ×ˢ (I497 ρ').image (fun b => t.2 + b)).card :=
      Finset.card_le_card hsub
    have heq : ({(0 : ZMod 2)} ×ˢ (I497 ρ').image (fun b => t.2 + b)).card =
        (I497 ρ').card := by
      rw [Finset.card_product, Finset.card_singleton,
        Finset.card_image_of_injective _
          (fun a b hab => add_left_cancel hab), one_mul]
    rw [heq] at hn
    exact_mod_cast hn
  unfold dens497
  rw [hpiececard]
  calc ((W497 ρ0 ∩ piece497 t (B497 ρ')).card : ℝ) /
        (2 * ((I497 ρ').card : ℝ))
      ≤ ((I497 ρ').card : ℝ) / (2 * ((I497 ρ').card : ℝ)) :=
        div_le_div_of_nonneg_right hcardle (by linarith [hI'posR])
    _ = 1 / 2 := by field_simp [hI'posR.ne']

/-- **No same-Γ gain in the model** (`no_sameGamma_gain497`): for
every `δ > 0`, every radius `ρ' ≥ 0` and every centre `t`,
`γ(1+δ) ≤ dens` fails. This kills Gain438's absolute Row factor,
the `αγ/d²` α-form, and `α/d` alike, for same-Γ translate
averaging — despite carrier fraction `1`, `α = γ = 1/2`, row `0`. -/
theorem no_sameGamma_gain497 {ρ0 : ℝ} (hρ0 : 0 ≤ ρ0) {δ : ℝ} (hδ : 0 < δ)
    {ρ' : ℝ} (hρ' : 0 ≤ ρ') (t : ZMod 2 × ZMod 4) :
    ¬ gamma497 (W497 ρ0) (B497 ρ0) * (1 + δ) ≤
      dens497 (W497 ρ0) (piece497 t (B497 ρ')) := by
  intro h
  have hle := dens_le_half497 hρ0 hρ' t
  rw [gamma_counter497 hρ0] at h
  linarith [h, hle, hδ]

/-- The enlarged-Γ Bohr set in the model is exactly `W`:
`Bohr({χ₂nd,χ₁st}, 3/2) = {0} × I_{3/2}`. -/
theorem bohr_pair497 : bohrSet Gamma'497 (3 / 2) = W497 (3 / 2) := by
  ext p
  rw [mem_bohrSet]
  constructor
  · intro hp
    have h2 : ‖chi2nd497 p - 1‖ ≤ 3 / 2 :=
      hp chi2nd497 (by simp [Gamma'497])
    have h1 : ‖chi1st497 p - 1‖ ≤ 3 / 2 :=
      hp chi1st497 (by simp [Gamma'497])
    have hp2 : p.2 ∈ I497 (3 / 2) := by
      rw [chi2nd497_apply] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hp1 : p.1 = 0 := by
      by_contra hne
      have hp1' : p.1 = 1 := by
        rcases zmod2_cases497 p.1 with h0 | h0
        · exact absurd h0 hne
        · exact h0
      rw [chi1st497_apply, hp1'] at h1
      have hv : ((1 : ZMod 2).val) = 1 := by decide
      rw [hv, pow_one] at h1
      have hnorm : ‖(-1 : ℂ) - 1‖ = 2 := by
        rw [show (-1 : ℂ) - 1 = (((-2 : ℝ)) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [hnorm] at h1
      norm_num at h1
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp1, hp2⟩
  · intro hp
    have hp1 : p.1 = 0 :=
      Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have hp2 : p.2 ∈ I497 (3 / 2) := (Finset.mem_product.mp hp).2
    intro γ hγ
    simp only [Gamma'497, Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl
    · rw [chi2nd497_apply]
      exact (Finset.mem_filter.mp hp2).2
    · rw [chi1st497_apply, hp1]
      simp
      norm_num

/-- Density `1` (factor `2` gain) on the rank+1 piece. -/
theorem dens_rankOne497 :
    dens497 (W497 (3 / 2)) (bohrSet Gamma'497 (3 / 2)) = 1 := by
  rw [bohr_pair497]
  unfold dens497
  rw [Finset.inter_self]
  have hpos : (0 : ℝ) < ((W497 (3 / 2)).card : ℝ) := by
    rw [card_W497]
    exact_mod_cast I497_pos497 (by norm_num)
  exact div_self hpos.ne'

/-- **Rank+1 gain in the model** (`rankOne_gain497`): adjoining the
parity character (rank `+1`, same radius `3/2`) gives density
`1 = 2γ`. The gain mechanism is a new character — the
Sub454/Sub463 dens127 route — not same-Γ averaging. -/
theorem rankOne_gain497 :
    gamma497 (W497 (3 / 2)) (B497 (3 / 2)) * (1 + 1) ≤
      dens497 (W497 (3 / 2)) (bohrSet Gamma'497 (3 / 2)) ∧
    Gamma'497.card ≤ Gamma497.card + 1 := by
  constructor
  · rw [gamma_counter497 (by norm_num), dens_rankOne497]
    norm_num
  · have hG : Gamma497.card = 1 := Finset.card_singleton _
    have hG' : Gamma'497.card ≤ 2 := by
      unfold Gamma'497
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    omega

/-- **Bundled countermodel** (`countermodel_carrier497`): carrier
fraction `1`, `α = γ = 1/2`, every carrier row `< 1 - 1/(9216k²)`,
yet no same-Γ Bohr translate piece gains any factor `1+δ`, `δ > 0`. -/
theorem countermodel_carrier497 {k : ℕ} (hk : 1 ≤ k) {ρ0 : ℝ} (hρ0 : 0 ≤ ρ0) :
    (∀ x ∈ Xi497 ρ0,
      discNorm442 (B497 ρ0) (W497 ρ0) (W497 ρ0) {x} < 1 - eps497 k) ∧
    alpha497 (W497 ρ0) (B497 ρ0) = 1 / 2 ∧
    gamma497 (W497 ρ0) (B497 ρ0) = 1 / 2 ∧
    (∀ δ : ℝ, 0 < δ → ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ t : ZMod 2 × ZMod 4,
      ¬ gamma497 (W497 ρ0) (B497 ρ0) * (1 + δ) ≤
        dens497 (W497 ρ0) (piece497 t (B497 ρ'))) :=
  ⟨fun x hx => by
      rw [disc_counter497 hx]
      have hε := eps497_lt_one497 hk
      linarith,
    alpha_counter497 hρ0, gamma_counter497 hρ0,
    fun δ hδ ρ' hρ' t => no_sameGamma_gain497 hρ0 hδ hρ' t⟩

end Countermodel497

/-! ## §5. Ledger arithmetic -/

/-- `H442 k = log(2k)+1 ≤ 5√k`, hence `H⁵ ≤ k⁴` for `k ≥ 9216`. -/
theorem H_pow_five497 {k : ℕ} (hk : 9216 ≤ k) : (H442 k) ^ 5 ≤ (k : ℝ) ^ 4 := by
  have hkR : (9216 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  set s : ℝ := Real.sqrt (k : ℝ) with hsdef
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ s := by
    rw [hsdef]
    exact Real.one_le_sqrt.mpr hk1
  have hs2 : s ^ 2 = (k : ℝ) := by
    rw [hsdef]
    exact Real.sq_sqrt (by positivity)
  have hslek : s ≤ (k : ℝ) := by
    calc s = s * 1 := by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_left hs1 hsnn
      _ = s ^ 2 := by ring
      _ = (k : ℝ) := hs2
  have hsqrt2le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2k : Real.sqrt (2 * (k : ℝ)) ≤ 2 * s := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul hsqrt2le le_rfl (Real.sqrt_nonneg _) (by norm_num)
  have hlogle : Real.log (2 * (k : ℝ)) ≤ 4 * s := by
    have hpos : (0 : ℝ) < Real.sqrt (2 * (k : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 := Real.log_sqrt (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
    linarith [h1, h2, hsqrt2k]
  have hH : H442 k ≤ 5 * s := by
    have hdef : H442 k = Real.log (2 * (k : ℝ)) + 1 := rfl
    rw [hdef]
    linarith [hlogle, hs1]
  have hs5 : s ^ 5 = (k : ℝ) ^ 2 * s := by
    have h : s ^ 5 = (s ^ 2) ^ 2 * s := by ring
    rw [h, hs2]
  calc (H442 k) ^ 5 ≤ (5 * s) ^ 5 :=
        pow_le_pow_left₀ (H442_pos k).le hH 5
    _ = 3125 * ((k : ℝ) ^ 2 * s) := by rw [← hs5]; ring
    _ ≤ 3125 * ((k : ℝ) ^ 2 * (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hslek (by positivity)
    _ ≤ (k : ℝ) * ((k : ℝ) ^ 2 * (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [hkR]
    _ = (k : ℝ) ^ 4 := by ring

/-- Steps bound at hypothetical absolute gain `1 + 1/(9216k²)²`
(Sub440 `ledger438` at `δ = (9216k²)⁻²`). -/
theorem steps_le_gain_sq497 {k : ℕ} (hk : 1 ≤ k)
    {γseq : ℕ → Fin k → ℝ} {αmin Clog : ℝ}
    (hαpos : 0 < αmin) (hα0 : αmin ≤ ∏ j, γseq 0 j)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hstep : ∀ n, (∏ j, γseq n j) * (1 + 1 / (9216 * (k : ℝ) ^ 2) ^ 2) ≤
      ∏ j, γseq (n + 1) j)
    (hlogαmin : Real.log αmin⁻¹ ≤ Clog * H442 k) :
    ∀ n : ℕ, (n : ℝ) ≤ (2 * (9216 * (k : ℝ) ^ 2) ^ 2) * Clog * H442 k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set δ : ℝ := 1 / (9216 * (k : ℝ) ^ 2) ^ 2 with hδdef
  have hX : (0 : ℝ) < (9216 * (k : ℝ) ^ 2) ^ 2 := by positivity
  have hδpos : 0 < δ := div_pos one_pos hX
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one hX]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    have hbase : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by nlinarith [hk2]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (9216 * (k : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hbase 2
  have hled := ledger438 (γseq := γseq) (rankseq := fun _ => 0)
    (δ := δ) (αmin := αmin) (R438 := 0)
    hδpos hδ1 hαpos hα0 hpos hle1 hstep (fun _ => le_rfl)
  intro n
  have hn : (n : ℝ) ≤ (2 / δ) * Real.log αmin⁻¹ := (hled n).2.1
  have h2δ : (2 : ℝ) / δ = 2 * (9216 * (k : ℝ) ^ 2) ^ 2 := by
    rw [hδdef, div_div_eq_mul_div, div_one]
  calc (n : ℝ) ≤ (2 / δ) * Real.log αmin⁻¹ := hn
    _ ≤ (2 * (9216 * (k : ℝ) ^ 2) ^ 2) * (Clog * H442 k) := by
        rw [h2δ]
        exact mul_le_mul_of_nonneg_left hlogαmin (by positivity)
    _ = (2 * (9216 * (k : ℝ) ^ 2) ^ 2) * Clog * H442 k := by ring

/-- Steps at `log αmin⁻¹ ≤ 5000kH` (Sub553 `γ0_j ≥ exp(-5000H)` form):
`steps ≤ 10000·9216²·k⁵H`. -/
theorem steps_le_gain_sq_5000k497 {k : ℕ} (hk : 1 ≤ k)
    {γseq : ℕ → Fin k → ℝ} {αmin : ℝ}
    (hαpos : 0 < αmin) (hα0 : αmin ≤ ∏ j, γseq 0 j)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hstep : ∀ n, (∏ j, γseq n j) * (1 + 1 / (9216 * (k : ℝ) ^ 2) ^ 2) ≤
      ∏ j, γseq (n + 1) j)
    (hlogαmin : Real.log αmin⁻¹ ≤ 5000 * (k : ℝ) * H442 k) :
    ∀ n : ℕ, (n : ℝ) ≤ 10000 * (9216 : ℝ) ^ 2 * (k : ℝ) ^ 5 * H442 k := by
  intro n
  have h := steps_le_gain_sq497 hk hαpos hα0 hpos hle1 hstep hlogαmin n
  calc (n : ℝ) ≤ (2 * (9216 * (k : ℝ) ^ 2) ^ 2) * (5000 * (k : ℝ)) * H442 k := h
    _ = 10000 * (9216 : ℝ) ^ 2 * (k : ℝ) ^ 5 * H442 k := by ring

/-- **Total-loss bound at `C1 = 10¹³⁰`** (`total_loss_le_C1_497`):
hypothetical `1+(9216k²)⁻²` steps (`≤ 10000·9216²k⁵H`) times
Sub553 per-step loss `≤ 10¹¹⁶kH¹¹` is `≤ 10¹³⁰k¹⁰H⁷` for
`k ≥ 9216` (via `H⁵ ≤ k⁴`). So the absolute-gain ledger would
close at Sub553's `C1_496 = 10¹³⁰` — the obstruction is the gain
itself (§4), not the ledger. -/
theorem total_loss_le_C1_497 {k : ℕ} (hk : 9216 ≤ k) {S L : ℝ}
    (hS0 : 0 ≤ S)
    (hS : S ≤ 10000 * (9216 : ℝ) ^ 2 * (k : ℝ) ^ 5 * H442 k)
    (hL0 : 0 ≤ L) (hL : L ≤ (10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11) :
    S * L ≤ (10 : ℝ) ^ 130 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hH5 : (H442 k) ^ 5 ≤ (k : ℝ) ^ 4 := H_pow_five497 hk
  have hcoefle : (10000 : ℝ) * (9216 : ℝ) ^ 2 * (10 : ℝ) ^ 116 ≤ (10 : ℝ) ^ 128 := by
    have h1 : (10000 : ℝ) * (9216 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 12 := by norm_num
    calc (10000 : ℝ) * (9216 : ℝ) ^ 2 * (10 : ℝ) ^ 116
        = ((10000 : ℝ) * (9216 : ℝ) ^ 2) * (10 : ℝ) ^ 116 := by ring
      _ ≤ (10 : ℝ) ^ 12 * (10 : ℝ) ^ 116 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (10 : ℝ) ^ 128 := by rw [← pow_add]
  have hcoefH5 : ((10000 : ℝ) * (9216 : ℝ) ^ 2 * (10 : ℝ) ^ 116) * (H442 k) ^ 5 ≤
      (10 : ℝ) ^ 130 * (k : ℝ) ^ 4 := by
    calc ((10000 : ℝ) * (9216 : ℝ) ^ 2 * (10 : ℝ) ^ 116) * (H442 k) ^ 5
        ≤ (10 : ℝ) ^ 128 * (k : ℝ) ^ 4 :=
          mul_le_mul hcoefle hH5 (pow_nonneg hHnn 5) (by positivity)
      _ ≤ (10 : ℝ) ^ 130 * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)
  calc S * L ≤ (10000 * (9216 : ℝ) ^ 2 * (k : ℝ) ^ 5 * H442 k) *
        ((10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11) :=
        mul_le_mul hS hL hL0 (le_trans hS0 hS)
    _ = ((10000 * (9216 : ℝ) ^ 2 * (10 : ℝ) ^ 116) * (H442 k) ^ 5) *
        ((k : ℝ) ^ 6 * (H442 k) ^ 7) := by ring
    _ ≤ ((10 : ℝ) ^ 130 * (k : ℝ) ^ 4) * ((k : ℝ) ^ 6 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_right hcoefH5 (by positivity)
    _ = (10 : ℝ) ^ 130 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring

end

end Erdos787Analytic.Sub562Rowcarrier
