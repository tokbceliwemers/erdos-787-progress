import Erdos787Analytic.Sub547Rowkept

/-!
# Sub497 — maximal-shift backup Dom route: verdict

Scratch only: `C:\Temp\opencode\sub497_maxshift.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub560Maxshift`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub497_maxshift.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Task

Prove `Sub545Dom.RowKept494` (Sub545Dom:152-159) at a maximal good shift,
bypassing `ThetaInt495` (false as a universal interface, Sub554Thetafalse)
via carrier averaging + maximality.  The sibling `Sub497_rowcarrier`
was not present in `C:\Temp\opencode` at the time of writing, so the
carrier-averaging gain is stated here as the explicit parametric
interface `CarrierAvg497` (the form the maximality argument consumes),
its bare form is refuted by a finite countermodel, and the exact
constant it would need is computed.

## Exact forms read in tree

* `Sub545Dom.RowKept494` (:152-159): `∃ X'`, `X' i ⊆ X0`,
  `(1-eta494 k)|X0| ≤ |X' i|`, Row only for `i < j` over later trimmed
  targets `Xp494 X' j`.  Consumed by `sameCentre_dom494` (:639ff).
  `eta494 k = 1/(10000·9216k²)` (:115).
* `Sub547Rowkept.chain495` (:101-104): `S₀=X0`,
  `S_{m+1}={x∈S_m : rowMeanOver495 W0 γ0 S_m x ≥ 1-1/d}`,
  `d=9216k²`; `X' i = S_{k-1-i}` gives RowKept from the chain
  (`rowKept494_of_theta495`, :323) — nesting kills the off-by-one, and
  the mass budget is `k·d²θ ≤ η` at the diagonal `θ`-interface, i.e.
  per-step loss `≤ η/k` on the nose.
* `Sub515Dom.good488` (:122-124): centres `t` with
  `dens488 S B t ≥ α/2`; `sum_dens488` (:376-385): `∑_t dens = |S|`.
  `Sub538Dens489.good488_hits_card493` (:620-638): `≥|S|/2` such centres.
* `Sub554Thetafalse`: `ThetaInt495` false (digit cube, both
  normalisations); RowKept494 itself not refuted at produced scale.

## What is proved here

1. **Maximal shift (§1).**  Finite max over centres at fixed radius
   (`exists_max_shift497`), and `α ≤ dens` at the maximiser
   (`exists_max_shift_ge_alpha497`, stronger than the good-shift
   `α/2`: the average of `dens_S(t+B)` over `t` is exactly `α`).
   Maximality over a whole finite Bohr-piece family `ℬ`
   (`exists_max_densPiece497`, `alpha_le_densPiece_max497`): this is
   the fix for the radius problem — a gain piece at radius `ρ/2`
   only contradicts maximality if the family ranges over all radii
   above the floor.  `ρ/2 ≥ floor265` in tree (`floor265 ≤ ρ/2`,
   Sub300RelTransfer:256; `≤ ρ/32`, Sub310FibreLemma2:66-70), so the
   `ρ/2` piece is above the floor; the family is finite
   (centres × discretised radii), so the max exists.
2. **Carrier averaging, unconditional (§2).**  For a carrier
   `C` (every row `< 1-1/d` over target `T`):
   `∑_{x∈C} rowCount(x) < |C|·γ(1-1/d)|T|`
   (`carrier_rowCount_sum_lt497`), i.e.
   `∑_{x∈C} dens_W(x+T) ≤ |C|γ(1-1/d)`.  Double counting
   `∑ rowCount = ∑_{w∈W} r_{C,T}(w)` with the trivial fiber bound
   `r(w) ≤ min(|C|,|T|)` (`fiber_card_le497`) gives no Bohr-piece
   gain: both are upper bounds on the same sum, so they cannot be
   chained into any comparison of `|T|` with `|B|`, and the high
   level sets of `r` are arbitrary finsets, not Bohr pieces.  The
   true unconditional
   averaging gain is the high-row lemma (§3): if the disc over `U`
   is `≥1`, some `x₀ ∉ C` has
   `R_T(x₀) ≥ 1 + |C|/(d(|U|-|C|))`, hence a translate piece
   `x₀+T` with `dens_W ≥ γ(1+|C|/(d(|U|-|C|)))`
   (`exists_densPiece_gain_of_disc497`).  The piece is a translate
   of the *target* `T`, not a Bohr sub-piece, and the density is
   `dens_W`, not `dens_S`: neither matches Bohr-family maximality
   for `S`.  This is exactly the `CarrierAvg497` gap.
3. **Parametric interface + maximality contra (§4).**
   `CarrierAvg497 ℬ c d`: a carrier in `A` yields `P ∈ ℬ` with
   `dens_A(P) ≥ dens_A(P₀)(1 + c·(|C|/|A|)/d)`.  Granted it, maximality
   of `γ₀=dens_S(P₀)` over `ℬ` + `dens_A(P₀) ≥ (1-η)γ₀` gives
   (`bad_card_le_of_maximal497`)
   `|C| ≤ L·|A|`, `L = dη/(c(1-η))`.
4. **Chain (§5).**  `chain495_mass_of_cond497` +
   `rowKept494_of_chain_mass497` + `rowKept494_of_maximal_carrier497`:
   RowKept494 follows from the maximality per-step bound iff the
   accumulated loss `(k-1)L ≤ η`.  Arithmetic
   (`carrier_c_ge_of_chain_budget497`, `chain_loss_gt_eta497`):
   this needs `c ≥ d(k-1)/(1-η) ≈ 9216k³`.  Averaging gains have
   `c = O(1)` (the high-row lemma has coefficient `1/(1-μ)≈1`);
   at `c≤1`, `k≥9216` the loss `(k-1)L ≥ 9215/10000 ≫ η`.  The
   maximality route fails by a factor `≈ d·k`: it gives per-step
   bad mass `≈ η·d/c`, and the chain needs `η/k`.
5. **Finite countermodels (§6).**  In `ZMod 25` with
   `X0fin={0,1,2,5,6,7,10,11,12}`, `W0fin=2·X0fin`, `γ₀=9/25`
   (`=gamma0of univ X0fin`, `B0=univ`, Bohr `Γ=∅`):
   row counts `4,2,4,2,1,2,4,2,4`, bad row at `x=1` has
   `R=50/81 < 1-1/d` for every `k≥1`; the mass condition forces
   `X' i = X0` (since `(1-η)·9 > 8`), so
   `¬RowKept494 k X0fin W0fin (9/25)` for `k≥2`
   (`not_rowKept494_finite497`).  The same data refutes bare
   `CarrierAvg497 {univ} c (9216·2²)` for every `c>0`
   (`not_carrierAvg497_univ`): the only Bohr piece is `univ`, of
   density exactly `γ₀`.  Caveat, plainly: `N=25` is far below the
   produced threshold and `Γ=∅`; this refutes the universal
   interfaces, not RowKept494 at produced tuples (§7 of the `.md`).

## Verdict

**The maximal-shift backup route is dead as stated.**  Maximality
over all Bohr radii is necessary (§1) but not sufficient: the needed
carrier→Bohr-piece gain (`CarrierAvg497`) is false for bare finite
data (§6), and even granting it with the averaging constant `c=O(1)`
the `k-1`-step chain loses `(k-1)·dη/c ≈ k/(10000c) ≫ η`
(`chain_loss_gt_eta497`).  RowKept494 at a maximal shift would need
either `c ≥ d(k-1)/(1-η)` from averaging (the deficit is only `1/d`,
so `c≈1`) or produced-scale equidistribution hypotheses that the
maximal shift alone does not supply.  What survives unconditionally:
the maximal-shift existence with `γ≥α` (§1), the carrier sum bound
and the high-row translate gain (§§2-3, reusable by an iterator whose
successor is the thin translate `x₀+T`, not by Bohr maximality).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub545Dom
open Erdos787Analytic.Sub547Rowkept

namespace Erdos787Analytic.Sub560Maxshift

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Definitions: piece density, translates, row counts -/

/-- Density of `S` in a piece `P`: `|S∩P|/|P|`. -/
noncomputable def densPiece497 {N : ℕ} (S P : Finset (ZMod N)) : ℝ :=
  ((S ∩ P).card : ℝ) / ((P.card : ℝ))

/-- Translate of a Bohr carrier: `t + B` as an image finset. -/
def translatePiece497 {N : ℕ} (B : Finset (ZMod N)) (t : ZMod N) :
    Finset (ZMod N) :=
  B.image (fun b => t + b)

/-- Row count `#{y ∈ T : x + y ∈ W}` (Sub547 `rowMeanOver495` numerator). -/
def rowCount497 {N : ℕ} (W T : Finset (ZMod N)) (x : ZMod N) : ℕ :=
  (T.filter (fun y => x + y ∈ W)).card

theorem translatePiece497_card {N : ℕ} (B : Finset (ZMod N)) (t : ZMod N) :
    (translatePiece497 B t).card = B.card := by
  unfold translatePiece497
  apply Finset.card_image_of_injective
  intro a b h
  have h2 := congrArg (fun z => z - t) h
  simpa using h2

/-- `S ∩ (t+B)` is the Sub515 piece `piece488 S B t`. -/
theorem inter_translatePiece497 {N : ℕ} (S B : Finset (ZMod N)) (t : ZMod N) :
    S ∩ translatePiece497 B t = piece488 S B t := by
  ext s
  simp only [translatePiece497, Finset.mem_inter, Finset.mem_image, piece488,
    Finset.mem_filter]
  constructor
  · rintro ⟨hsS, b, hbB, rfl⟩
    exact ⟨hsS, by simpa using hbB⟩
  · rintro ⟨hsS, hb⟩
    exact ⟨hsS, s - t, hb, by rw [add_comm, sub_add_cancel]⟩

theorem dens488_eq_densPiece497 {N : ℕ} (S B : Finset (ZMod N)) (t : ZMod N) :
    dens488 S B t = densPiece497 S (translatePiece497 B t) := by
  unfold dens488 densPiece497
  rw [inter_translatePiece497, translatePiece497_card]

/-- Piece density is monotone in the left set. -/
theorem densPiece497_mono_left {N : ℕ} {A S P : Finset (ZMod N)}
    (hA : A ⊆ S) : densPiece497 A P ≤ densPiece497 S P := by
  by_cases hP : P.card = 0
  · have hPe : P = ∅ := Finset.card_eq_zero.mp hP
    simp [densPiece497, hPe]
  · have hc : (0 : ℝ) < (P.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hP
    unfold densPiece497
    rw [div_le_div_iff_of_pos_right hc]
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter hA (Finset.Subset.refl P))

/-! ## §1. Maximal shift: fixed radius, then over a Bohr-piece family -/

/-- A density-maximising centre at fixed radius `B` exists (finite max). -/
theorem exists_max_shift497 {N : ℕ} [NeZero N] (S B : Finset (ZMod N)) :
    ∃ x0 : ZMod N, ∀ t : ZMod N, dens488 S B t ≤ dens488 S B x0 := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ (dens488 S B)
    ⟨0, Finset.mem_univ 0⟩
  exact ⟨x0, fun t => hx0 t (Finset.mem_univ t)⟩

/-- At a maximising centre the density is `≥ α` (the average over centres
is exactly `α`, by `sum_dens488`) — stronger than the good-shift `α/2`. -/
theorem alpha_le_dens488_of_max497 {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hBne : B.Nonempty) {x0 : ZMod N}
    (hx0 : ∀ t : ZMod N, dens488 S B t ≤ dens488 S B x0) :
    alpha488 S ≤ dens488 S B x0 := by
  by_contra hlt
  push_neg at hlt
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsum := sum_dens488 (S := S) (B := B) hBne
  have hle : (∑ t : ZMod N, dens488 S B t) ≤
      ∑ _t : ZMod N, dens488 S B x0 :=
    Finset.sum_le_sum fun t _ => hx0 t
  have hconst : (∑ _t : ZMod N, dens488 S B x0) = (N : ℝ) * dens488 S B x0 := by
    simp [Finset.sum_const, nsmul_eq_mul, ZMod.card N]
  have hαN : (N : ℝ) * alpha488 S = (S.card : ℝ) := by
    rw [mul_comm]; exact alpha488_mul_N S
  have hltN : (N : ℝ) * dens488 S B x0 < (N : ℝ) * alpha488 S :=
    mul_lt_mul_of_pos_left hlt hNpos
  linarith [hsum, hle, hconst, hαN, hltN]

/-- **Maximal good shift**: `x0` with `dens_S(x0+B) ≥ α` and maximal. -/
theorem exists_max_shift_ge_alpha497 {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hBne : B.Nonempty) :
    ∃ x0 : ZMod N, alpha488 S ≤ dens488 S B x0 ∧
      ∀ t : ZMod N, dens488 S B t ≤ dens488 S B x0 := by
  obtain ⟨x0, hx0⟩ := exists_max_shift497 S B
  exact ⟨x0, alpha_le_dens488_of_max497 hBne hx0, hx0⟩

/-- Maximal density piece over a finite family `ℬ` of pieces. -/
theorem exists_max_densPiece497 {N : ℕ} (S : Finset (ZMod N))
    (ℬ : Finset (Finset (ZMod N))) (hℬ : ℬ.Nonempty) :
    ∃ P0 ∈ ℬ, ∀ P ∈ ℬ, densPiece497 S P ≤ densPiece497 S P0 := by
  obtain ⟨P0, hP0, hmax⟩ := Finset.exists_max_image ℬ (densPiece497 S) hℬ
  exact ⟨P0, hP0, hmax⟩

/-- Maximal over the whole family `ℬ` (all radii above the floor, all
centres) still has density `≥ α`, provided the fixed-radius translates
`B` are in the family.  A gain piece at a smaller radius contradicts
this maximality iff it lies in `ℬ` — the sub-radius piece of
`CarrierAvg497` must be a family member (radius `ρ/2 ≥ floor265`). -/
theorem alpha_le_densPiece_max497 {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    {ℬ : Finset (Finset (ZMod N))} (hBne : B.Nonempty) (hℬ : ℬ.Nonempty)
    (hmem : ∀ t : ZMod N, translatePiece497 B t ∈ ℬ) :
    ∃ P0 ∈ ℬ, alpha488 S ≤ densPiece497 S P0 ∧
      ∀ P ∈ ℬ, densPiece497 S P ≤ densPiece497 S P0 := by
  obtain ⟨P0, hP0mem, hP0max⟩ := exists_max_densPiece497 S ℬ hℬ
  obtain ⟨x0, hαx0, -⟩ := exists_max_shift_ge_alpha497 (S := S) (B := B) hBne
  have hle := hP0max (translatePiece497 B x0) (hmem x0)
  rw [← dens488_eq_densPiece497] at hle
  exact ⟨P0, hP0mem, le_trans hαx0 hle, hP0max⟩

/-! ## §2. Carrier averaging: the unconditional sum bound and fibers -/

theorem rowMeanOver495_eq497 {N : ℕ} {W T : Finset (ZMod N)} {γ : ℝ}
    (hγ : γ ≠ 0) (x : ZMod N) :
    rowMeanOver495 W γ T x = ((rowCount497 W T x : ℝ)) / (γ * ((T.card : ℝ))) := by
  unfold rowMeanOver495 rowCount497
  have hsum : (∑ y ∈ T, if x + y ∈ W then γ⁻¹ else 0) =
      ((T.filter (fun y => x + y ∈ W)).card : ℝ) * γ⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-- **Carrier sum bound**: if every row in `C` is `< 1-1/d`, then
`∑_{x∈C} rowCount(x) < |C|·γ(1-1/d)|T|`. -/
theorem carrier_rowCount_sum_lt497 {N : ℕ} {W T C : Finset (ZMod N)} {γ d : ℝ}
    (hγ : 0 < γ) (hd : 0 < d) (hT : T.Nonempty) (hC : C.Nonempty)
    (hbad : ∀ x ∈ C, rowMeanOver495 W γ T x < 1 - 1 / d) :
    (∑ x ∈ C, ((rowCount497 W T x : ℝ))) <
      ((C.card : ℝ)) * (γ * (1 - 1 / d) * ((T.card : ℝ))) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  have hper : ∀ x ∈ C, ((rowCount497 W T x : ℝ)) <
      γ * (1 - 1 / d) * ((T.card : ℝ)) := by
    intro x hx
    have hden : (0 : ℝ) < γ * ((T.card : ℝ)) := mul_pos hγ hTpos
    have h1 := hbad x hx
    rw [rowMeanOver495_eq497 hγ.ne'] at h1
    have h2 := (div_lt_iff₀ hden).mp h1
    have e : γ * (1 - 1 / d) * ((T.card : ℝ)) =
        (1 - 1 / d) * (γ * ((T.card : ℝ))) := by ring
    rw [e]
    exact h2
  calc (∑ x ∈ C, ((rowCount497 W T x : ℝ)))
      < ∑ _x ∈ C, γ * (1 - 1 / d) * ((T.card : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hC hper
    _ = ((C.card : ℝ)) * (γ * (1 - 1 / d) * ((T.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Density of `W` in a translate `x+T` is `rowCount/|T|`. -/
theorem densPiece497_translate_eq497 {N : ℕ} {W T : Finset (ZMod N)} {x : ZMod N}
    (hT : T.Nonempty) :
    densPiece497 W (translatePiece497 T x) =
      ((rowCount497 W T x : ℝ)) / ((T.card : ℝ)) := by
  have hinj : Function.Injective (fun b : ZMod N => x + b) := by
    intro a b h
    have h2 := congrArg (fun z => z - x) h
    simpa using h2
  have hset : (T.filter (fun y => x + y ∈ W)).image (fun y => x + y) =
      W ∩ translatePiece497 T x := by
    ext z
    simp only [translatePiece497, Finset.mem_image, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hyT, hyW⟩, rfl⟩
      exact ⟨hyW, y, hyT, rfl⟩
    · rintro ⟨hzW, y, hyT, rfl⟩
      exact ⟨y, ⟨hyT, hzW⟩, rfl⟩
  unfold densPiece497 rowCount497
  rw [← hset, Finset.card_image_of_injective _ hinj, translatePiece497_card]

/-- `dens_W(x+T) = γ · R_T(x)`. -/
theorem densPiece497_translate_eq_gamma_mul497 {N : ℕ}
    {W T : Finset (ZMod N)} {γ : ℝ} (hγ : γ ≠ 0) (hT : T.Nonempty) (x : ZMod N) :
    densPiece497 W (translatePiece497 T x) =
      γ * rowMeanOver495 W γ T x := by
  have hTpos : ((T.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hT).ne'
  rw [densPiece497_translate_eq497 hT, rowMeanOver495_eq497 hγ]
  field_simp

/-- Double counting: `∑_{x∈C} rowCount(x) = ∑_{w∈W} r_{C,T}(w)`. -/
theorem sum_rowCount497_eq_sum_fiber497 {N : ℕ} {W T C : Finset (ZMod N)} :
    (∑ x ∈ C, ((rowCount497 W T x : ℝ))) =
      ∑ w ∈ W, ((((C ×ˢ T).filter (fun p => p.1 + p.2 = w)).card : ℝ)) := by
  classical
  have hnat : (∑ x ∈ C, rowCount497 W T x) =
      ∑ w ∈ W, ((C ×ˢ T).filter (fun p => p.1 + p.2 = w)).card := by
    have h1 : (∑ x ∈ C, rowCount497 W T x) =
        ((C ×ˢ T).filter (fun p => p.1 + p.2 ∈ W)).card := by
      calc (∑ x ∈ C, rowCount497 W T x)
          = ∑ x ∈ C, ∑ y ∈ T, (if x + y ∈ W then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            exact Finset.card_filter _ _
        _ = ∑ p ∈ C ×ˢ T, (if p.1 + p.2 ∈ W then 1 else 0) :=
            (Finset.sum_product' _ _ _).symm
        _ = ((C ×ˢ T).filter (fun p => p.1 + p.2 ∈ W)).card :=
            (Finset.card_filter _ _).symm
    have hmaps : ((C ×ˢ T).filter (fun p => p.1 + p.2 ∈ W) : Set (ZMod N × ZMod N)).MapsTo
        (fun p => p.1 + p.2) W := by
      intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp
      exact hp.2
    rw [h1, Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro w hw
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hpCT, -⟩, hpsum⟩
      exact ⟨hpCT, hpsum⟩
    · rintro ⟨hpCT, hpsum⟩
      exact ⟨⟨hpCT, hpsum.symm ▸ hw⟩, hpsum⟩
  exact_mod_cast hnat

/-- Fiber bound: for fixed `w`, `#{x+y=w} ≤ min(|C|,|T|)` (the map
`p ↦ p.1` resp. `p ↦ p.2` is injective on the fiber). -/
theorem fiber_card_le497 {N : ℕ} {C T : Finset (ZMod N)} (w : ZMod N) :
    (((C ×ˢ T).filter (fun p => p.1 + p.2 = w)).card : ℝ) ≤
      min ((C.card : ℝ)) ((T.card : ℝ)) := by
  classical
  have h1 : ((C ×ˢ T).filter (fun p => p.1 + p.2 = w)).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq hpq
      have hpsum : p.1 + p.2 = w := (Finset.mem_filter.mp hp).2
      have hqsum : q.1 + q.2 = w := (Finset.mem_filter.mp hq).2
      have hpq' : p.1 = q.1 := hpq
      have h2 : p.2 = q.2 := by
        have e : q.1 + p.2 = q.1 + q.2 := by
          calc q.1 + p.2 = p.1 + p.2 := by rw [hpq']
            _ = w := hpsum
            _ = q.1 + q.2 := hqsum.symm
        exact add_left_cancel e
      exact Prod.ext hpq' h2
  have h2 : ((C ×ˢ T).filter (fun p => p.1 + p.2 = w)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp q hq hpq
      have hpsum : p.1 + p.2 = w := (Finset.mem_filter.mp hp).2
      have hqsum : q.1 + q.2 = w := (Finset.mem_filter.mp hq).2
      have hpq' : p.2 = q.2 := hpq
      have h1' : p.1 = q.1 := by
        have e : p.1 + p.2 = q.1 + p.2 := by
          calc p.1 + p.2 = w := hpsum
            _ = q.1 + q.2 := hqsum.symm
            _ = q.1 + p.2 := by rw [hpq']
        exact add_right_cancel e
      exact Prod.ext h1' hpq'
  have hcast : (((C ×ˢ T).filter (fun p => p.1 + p.2 = w)).card : ℝ) ≤
      ((min C.card T.card : ℕ) : ℝ) := by
    exact_mod_cast le_min h1 h2
  rwa [Nat.cast_min] at hcast

/-- The fiber bound gives no gain: it and the carrier deficit are
both upper bounds on `∑ rowCount`, so they cannot be chained into
a comparison of `|T|` with `|B|` (that would need a lower bound on
the sum).  Carrier deficit alone does not produce a Bohr-piece
gain; the high level sets of `r_{C,T}` are arbitrary finsets. -/
theorem sum_rowCount497_le_fiber497 {N : ℕ} {W T C : Finset (ZMod N)} :
    (∑ x ∈ C, ((rowCount497 W T x : ℝ))) ≤
      ((W.card : ℝ)) * min ((C.card : ℝ)) ((T.card : ℝ)) := by
  rw [sum_rowCount497_eq_sum_fiber497]
  calc (∑ w ∈ W, ((((C ×ˢ T).filter (fun p => p.1 + p.2 = w)).card : ℝ)))
      ≤ ∑ _w ∈ W, min ((C.card : ℝ)) ((T.card : ℝ)) :=
        Finset.sum_le_sum fun w _ => fiber_card_le497 w
    _ = ((W.card : ℝ)) * min ((C.card : ℝ)) ((T.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## §3. The true averaging gain: a high row gives a translate piece -/

/-- **High-row averaging**: if the disc over `U` is `≥1`
(`|U| ≤ ∑_{x∈U} R_T(x)`) and `C⊆U` is a carrier of rows `<1-1/d`,
some `x₀∈U\C` has `R_T(x₀) ≥ 1+|C|/(d(|U|-|C|))`. -/
theorem exists_high_row497 {N : ℕ} {W T U C : Finset (ZMod N)} {γ d : ℝ}
    (hγ : 0 < γ) (hd : 0 < d) (hT : T.Nonempty) (hU : U.Nonempty)
    (hCsub : C ⊆ U) (hcompl : (U \ C).Nonempty)
    (hbad : ∀ x ∈ C, rowMeanOver495 W γ T x < 1 - 1 / d)
    (hsum : ((U.card : ℝ)) ≤ ∑ x ∈ U, rowMeanOver495 W γ T x) :
    ∃ x0 ∈ U \ C, 1 + ((C.card : ℝ)) / (d * (((U.card : ℝ)) - ((C.card : ℝ)))) ≤
      rowMeanOver495 W γ T x0 := by
  classical
  have hcomplcard : (((U \ C).card : ℝ)) =
      ((U.card : ℝ)) - ((C.card : ℝ)) := by
    rw [Finset.card_sdiff_of_subset hCsub]
    exact Nat.cast_sub (Finset.card_le_card hCsub)
  have hcomplpos : (0 : ℝ) < ((U \ C).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hcompl
  have hCsum : (∑ x ∈ C, rowMeanOver495 W γ T x) ≤
      ((C.card : ℝ)) * (1 - 1 / d) := by
    calc (∑ x ∈ C, rowMeanOver495 W γ T x)
        ≤ ∑ _x ∈ C, (1 - 1 / d) :=
          Finset.sum_le_sum fun x hx => (hbad x hx).le
      _ = ((C.card : ℝ)) * (1 - 1 / d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : (∑ x ∈ U \ C, rowMeanOver495 W γ T x) +
        (∑ x ∈ C, rowMeanOver495 W γ T x) =
      ∑ x ∈ U, rowMeanOver495 W γ T x :=
    Finset.sum_sdiff hCsub
  have hcomplsum : (((U \ C).card : ℝ)) + ((C.card : ℝ)) / d ≤
      ∑ x ∈ U \ C, rowMeanOver495 W γ T x := by
    have e : ((C.card : ℝ)) * (1 - 1 / d) = ((C.card : ℝ)) - ((C.card : ℝ)) / d := by
      field_simp
    linarith [hsum, hCsum, hsplit, hcomplcard, e]
  obtain ⟨x0, hx0mem, hx0max⟩ := Finset.exists_max_image (U \ C)
    (rowMeanOver495 W γ T) hcompl
  refine ⟨x0, hx0mem, ?_⟩
  have hsumle : (∑ x ∈ U \ C, rowMeanOver495 W γ T x) ≤
      (((U \ C).card : ℝ)) * rowMeanOver495 W γ T x0 := by
    calc (∑ x ∈ U \ C, rowMeanOver495 W γ T x)
        ≤ ∑ _x ∈ U \ C, rowMeanOver495 W γ T x0 :=
          Finset.sum_le_sum fun x hx => hx0max x hx
      _ = (((U \ C).card : ℝ)) * rowMeanOver495 W γ T x0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : 1 + ((C.card : ℝ)) / (d * (((U.card : ℝ)) - ((C.card : ℝ)))) =
      ((((U \ C).card : ℝ)) + ((C.card : ℝ)) / d) / (((U \ C).card : ℝ)) := by
    rw [← hcomplcard]
    field_simp
  rw [hbound]
  rw [div_le_iff₀ hcomplpos]
  calc ((((U \ C).card : ℝ)) + ((C.card : ℝ)) / d)
      ≤ ∑ x ∈ U \ C, rowMeanOver495 W γ T x := hcomplsum
    _ ≤ (((U \ C).card : ℝ)) * rowMeanOver495 W γ T x0 := hsumle
    _ = rowMeanOver495 W γ T x0 * (((U \ C).card : ℝ)) := by ring

/-- **Translate-piece gain**: under the disc hypothesis of
`exists_high_row497`, there is a translate piece `x₀+T` with
`dens_W(x₀+T) ≥ γ(1+|C|/(d(|U|-|C|)))`.  Note the piece is a translate
of the target `T` and the density is in `W` — not a Bohr sub-piece
density in `S`.  This is the best gain carrier averaging gives
unconditionally, with constant `1` in the `μ/d` term. -/
theorem exists_densPiece_gain_of_disc497 {N : ℕ} {W T U C : Finset (ZMod N)}
    {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hT : T.Nonempty) (hU : U.Nonempty)
    (hCsub : C ⊆ U) (hcompl : (U \ C).Nonempty)
    (hbad : ∀ x ∈ C, rowMeanOver495 W γ T x < 1 - 1 / d)
    (hsum : ((U.card : ℝ)) ≤ ∑ x ∈ U, rowMeanOver495 W γ T x) :
    ∃ x0 ∈ U \ C, γ * (1 + ((C.card : ℝ)) /
        (d * (((U.card : ℝ)) - ((C.card : ℝ))))) ≤
      densPiece497 W (translatePiece497 T x0) := by
  obtain ⟨x0, hx0mem, hx0⟩ := exists_high_row497 hγ hd hT hU hCsub hcompl hbad hsum
  refine ⟨x0, hx0mem, ?_⟩
  rw [densPiece497_translate_eq_gamma_mul497 hγ.ne' hT]
  exact mul_le_mul_of_nonneg_left hx0 hγ.le

/-! ## §4. The parametric carrier-averaging interface and maximality -/

/-- **CarrierAvg497** (parametric interface, sibling
`Sub497_rowcarrier` unavailable): every carrier `C` of rows
`< 1-1/d` over target `T` in the current set `A` yields a piece
`P ∈ ℬ` (a Bohr translate in the maximality family, e.g. radius
`ρ/2`) whose `A`-density beats the current piece `P₀` by the factor
`1 + c·(|C|/|A|)/d`.  This is exactly the form the maximality
argument consumes; §6 shows the bare form is false for finite data. -/
def CarrierAvg497 {N : ℕ} (ℬ : Finset (Finset (ZMod N))) (c dstep : ℝ) : Prop :=
  ∀ (A W T C P0 : Finset (ZMod N)) (γ : ℝ),
    A.Nonempty → T.Nonempty → C ⊆ A →
    (∀ x ∈ C, rowMeanOver495 W γ T x < 1 - 1 / dstep) →
    ∃ P ∈ ℬ, densPiece497 A P0 *
        (1 + c * (((C.card : ℝ)) / ((A.card : ℝ))) / dstep) ≤ densPiece497 A P

/-- Maximality contra: a carrier of relative mass `μ` in `A` forces
`μ ≤ dη/(c(1-η))`, granted `CarrierAvg497`, `dens_A(P₀) ≥ (1-η)γ₀`
and `γ₀` maximal for `S ⊇ A` over `ℬ`. -/
theorem bad_fraction_le_of_carrierAvg497 {N : ℕ}
    {S A W T C P0 : Finset (ZMod N)} {ℬ : Finset (Finset (ZMod N))}
    {γ γ0 c d η : ℝ}
    (hAne : A.Nonempty) (hTne : T.Nonempty) (hCsub : C ⊆ A) (hAS : A ⊆ S)
    (hc : 0 < c) (hd : 0 < d) (hη1 : η < 1) (hγ0 : 0 < γ0)
    (hbase : (1 - η) * γ0 ≤ densPiece497 A P0)
    (hmax : ∀ P ∈ ℬ, densPiece497 S P ≤ γ0)
    (hCarrier : CarrierAvg497 ℬ c d)
    (hbad : ∀ x ∈ C, rowMeanOver495 W γ T x < 1 - 1 / d) :
    ((C.card : ℝ)) / ((A.card : ℝ)) ≤ d * η / (c * (1 - η)) := by
  classical
  obtain ⟨P, hPmem, hgain⟩ := hCarrier A W T C P0 γ hAne hTne hCsub hbad
  have hbasepos : (0 : ℝ) < densPiece497 A P0 :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hη1) hγ0) hbase
  have hPle : densPiece497 A P ≤ γ0 :=
    le_trans (densPiece497_mono_left hAS) (hmax P hPmem)
  set μ : ℝ := ((C.card : ℝ)) / ((A.card : ℝ)) with hμdef
  have hF : (1 - η) * (1 + c * μ / d) ≤ 1 := by
    have hcomb : (1 - η) * (densPiece497 A P0 * (1 + c * μ / d)) ≤
        densPiece497 A P0 := by
      calc (1 - η) * (densPiece497 A P0 * (1 + c * μ / d))
          ≤ (1 - η) * γ0 :=
            mul_le_mul_of_nonneg_left (le_trans hgain hPle)
              (sub_nonneg.mpr hη1.le)
        _ ≤ densPiece497 A P0 := hbase
    have e : (1 - η) * (densPiece497 A P0 * (1 + c * μ / d)) =
        densPiece497 A P0 * ((1 - η) * (1 + c * μ / d)) := by ring
    rw [e] at hcomb
    have hcomb' : densPiece497 A P0 * ((1 - η) * (1 + c * μ / d)) ≤
        densPiece497 A P0 * 1 := by simpa using hcomb
    exact le_of_mul_le_mul_left hcomb' hbasepos
  have hηpos : (0 : ℝ) < 1 - η := sub_pos.mpr hη1
  have hcμd : (1 - η) * (c * μ / d) ≤ η := by
    have e : (1 - η) * (1 + c * μ / d) = (1 - η) + (1 - η) * (c * μ / d) := by ring
    linarith [hF, e]
  have hcμdle : c * μ / d ≤ η / (1 - η) := by
    rw [le_div_iff₀ hηpos]
    calc (c * μ / d) * (1 - η) = (1 - η) * (c * μ / d) := by ring
      _ ≤ η := hcμd
  have hcmu : c * μ ≤ d * η / (1 - η) := by
    have h1 := (div_le_iff₀ hd).mp hcμdle
    have e : η / (1 - η) * d = d * η / (1 - η) := by ring
    rwa [e] at h1
  have hcmu' : c * μ * (1 - η) ≤ d * η := (le_div_iff₀ hηpos).mp hcmu
  rw [le_div_iff₀ (mul_pos hc hηpos)]
  have e2 : μ * (c * (1 - η)) = c * μ * (1 - η) := by ring
  rw [e2]
  exact hcmu'

/-- Card form of the maximality bad-mass bound:
`|C| ≤ (dη/(c(1-η)))·|A|`. -/
theorem bad_card_le_of_carrierAvg497 {N : ℕ}
    {S A W T C P0 : Finset (ZMod N)} {ℬ : Finset (Finset (ZMod N))}
    {γ γ0 c d η : ℝ}
    (hAne : A.Nonempty) (hTne : T.Nonempty) (hCsub : C ⊆ A) (hAS : A ⊆ S)
    (hc : 0 < c) (hd : 0 < d) (hη1 : η < 1) (hγ0 : 0 < γ0)
    (hbase : (1 - η) * γ0 ≤ densPiece497 A P0)
    (hmax : ∀ P ∈ ℬ, densPiece497 S P ≤ γ0)
    (hCarrier : CarrierAvg497 ℬ c d)
    (hbad : ∀ x ∈ C, rowMeanOver495 W γ T x < 1 - 1 / d) :
    ((C.card : ℝ)) ≤ (d * η / (c * (1 - η))) * ((A.card : ℝ)) := by
  have hApos : (0 : ℝ) < ((A.card : ℝ)) := by
    exact_mod_cast Finset.card_pos.mpr hAne
  have hμ := bad_fraction_le_of_carrierAvg497 hAne hTne hCsub hAS hc hd hη1
    hγ0 hbase hmax hCarrier hbad
  have e : ((C.card : ℝ)) =
      (((C.card : ℝ)) / ((A.card : ℝ))) * ((A.card : ℝ)) := by
    rw [div_mul_cancel₀ _ hApos.ne']
  rw [e]
  exact mul_le_mul_of_nonneg_right hμ hApos.le

/-- Base density from mass: `A ⊆ P₀`, `t·|S∩P₀| ≤ |A|` gives
`t·dens_S(P₀) ≤ dens_A(P₀)`. -/
theorem densPiece497_ge_of_mass497 {N : ℕ} {A S P0 : Finset (ZMod N)} {t : ℝ}
    (hA : A ⊆ P0) (hP : P0.Nonempty)
    (hmass : t * (((S ∩ P0).card : ℝ)) ≤ ((A.card : ℝ))) :
    t * densPiece497 S P0 ≤ densPiece497 A P0 := by
  have hc : (0 : ℝ) < ((P0.card : ℝ)) := by
    exact_mod_cast Finset.card_pos.mpr hP
  unfold densPiece497
  rw [Finset.inter_eq_left.mpr hA]
  calc t * (((S ∩ P0).card : ℝ) / ((P0.card : ℝ)))
      = (t * (((S ∩ P0).card : ℝ))) / ((P0.card : ℝ)) := by ring
    _ ≤ ((A.card : ℝ)) / ((P0.card : ℝ)) :=
        (div_le_div_iff_of_pos_right hc).mpr hmass

/-- Bad set at a chain set: rows of `T` below the RowKept threshold. -/
def badSet497 {k N : ℕ} (W0 : Finset (ZMod N)) (γ0 : ℝ) (T : Finset (ZMod N)) :
    Finset (ZMod N) :=
  T.filter (fun x => ¬ (1 - 1 / (9216 * ((k : ℝ)) ^ 2) ≤
    rowMeanOver495 W0 γ0 T x))

theorem mem_badSet497 {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    {T : Finset (ZMod N)} {x : ZMod N} :
    x ∈ badSet497 (k := k) W0 γ0 T ↔
      x ∈ T ∧ rowMeanOver495 W0 γ0 T x < 1 - 1 / (9216 * ((k : ℝ)) ^ 2) := by
  simp only [badSet497, Finset.mem_filter, not_le]

/-- Per-step maximality bound at a chain set `A ⊆ X0 = S∩P0` of mass
`≥ (1-η)|X0|`: the bad rows (the carrier) have card
`≤ L·|A|`, `L = dη/(c(1-η))`, `d = 9216k²`, `η = eta494 k`. -/
theorem badSet_card_le_of_maximal497 {k N : ℕ} {S X0 W0 A P0 : Finset (ZMod N)}
    {ℬ : Finset (Finset (ZMod N))} {γ0 c : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hγ0 : 0 < γ0)
    (hX0eq : X0 = S ∩ P0) (hAX0 : A ⊆ X0) (hAne : A.Nonempty)
    (hP0ne : P0.Nonempty) (hγ0eq : γ0 = densPiece497 S P0)
    (hmass : (1 - eta494 k) * ((X0.card : ℝ)) ≤ ((A.card : ℝ)))
    (hmax : ∀ P ∈ ℬ, densPiece497 S P ≤ γ0)
    (hCarrier : CarrierAvg497 ℬ c (9216 * ((k : ℝ)) ^ 2)) :
    (((badSet497 (k := k) W0 γ0 A).card : ℝ)) ≤
      ((9216 * ((k : ℝ)) ^ 2) * eta494 k / (c * (1 - eta494 k))) *
        ((A.card : ℝ)) := by
  classical
  have hηhalf : eta494 k ≤ 1 / 2 := eta494_le_half hk
  have hη1 : eta494 k < 1 := lt_of_le_of_lt hηhalf (by norm_num)
  have hd : (0 : ℝ) < 9216 * ((k : ℝ)) ^ 2 := by positivity
  have hAP0 : A ⊆ P0 := by
    rw [hX0eq] at hAX0
    exact hAX0.trans Finset.inter_subset_right
  have hAS : A ⊆ S := by
    rw [hX0eq] at hAX0
    exact hAX0.trans Finset.inter_subset_left
  have hmass' : (1 - eta494 k) * (((S ∩ P0).card : ℝ)) ≤ ((A.card : ℝ)) := by
    rw [← hX0eq]; exact hmass
  have hbase0 : (1 - eta494 k) * densPiece497 S P0 ≤ densPiece497 A P0 :=
    densPiece497_ge_of_mass497 hAP0 hP0ne hmass'
  rw [← hγ0eq] at hbase0
  have hbadrows : ∀ x ∈ badSet497 (k := k) W0 γ0 A,
      rowMeanOver495 W0 γ0 A x < 1 - 1 / (9216 * ((k : ℝ)) ^ 2) := by
    intro x hx
    exact (mem_badSet497.mp hx).2
  exact bad_card_le_of_carrierAvg497 hAne hAne
    (Finset.filter_subset _ _) hAS hc hd hη1 hγ0 hbase0 hmax hCarrier hbadrows

/-! ## §5. Chain accounting -/

/-- Chain mass from a conditional per-step bound: if at every step
`m < k` with `|S_m| ≥ (1-η)|X0|` the bad card is `≤ L|S_m|`, and
`(k-1)L ≤ η`, then `|S_m| ≥ (1-mL)|X0|` for `m ≤ k`. -/
theorem chain495_mass_of_cond497 {k N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 L : ℝ}
    (hL0 : 0 ≤ L) (hbud : (((k - 1 : ℕ) : ℝ)) * L ≤ eta494 k)
    (hstep : ∀ m : ℕ, m < k →
      (1 - eta494 k) * ((X0.card : ℝ)) ≤
        (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) →
      (((badSet497 (k := k) W0 γ0 (chain495 (k := k) W0 γ0 X0 m)).card : ℝ)) ≤
        L * (((chain495 (k := k) W0 γ0 X0 m).card : ℝ))) :
    ∀ m : ℕ, m ≤ k →
      (1 - (m : ℝ) * L) * ((X0.card : ℝ)) ≤
        (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp [chain495_zero]
  | succ m ih =>
      intro hm1
      have hm : m ≤ k := by omega
      have ih' := ih hm
      have hmk : m < k := by omega
      have hmcast : (m : ℝ) ≤ (((k - 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by omega : m ≤ k - 1)
      have hmL : (m : ℝ) * L ≤ eta494 k :=
        le_trans (mul_le_mul_of_nonneg_right hmcast hL0) hbud
      have hnn : (0 : ℝ) ≤ ((X0.card : ℝ)) := Nat.cast_nonneg _
      have hmassbase : (1 - eta494 k) * ((X0.card : ℝ)) ≤
          (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) := by
        have hcoef : (1 - eta494 k) ≤ 1 - (m : ℝ) * L := by linarith [hmL]
        exact le_trans (mul_le_mul_of_nonneg_right hcoef hnn) ih'
      have hbadbound := hstep m hmk hmassbase
      have hpart : (((keptStep495 (k := k) W0 γ0
              (chain495 (k := k) W0 γ0 X0 m)).card : ℝ)) +
            (((badSet497 (k := k) W0 γ0
              (chain495 (k := k) W0 γ0 X0 m)).card : ℝ)) =
          (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := chain495 (k := k) W0 γ0 X0 m)
          (p := fun x => 1 - 1 / (9216 * ((k : ℝ)) ^ 2) ≤
            rowMeanOver495 W0 γ0 (chain495 (k := k) W0 γ0 X0 m) x)
        have hkept : keptStep495 (k := k) W0 γ0 (chain495 (k := k) W0 γ0 X0 m) =
            (chain495 (k := k) W0 γ0 X0 m).filter
              (fun x => 1 - 1 / (9216 * ((k : ℝ)) ^ 2) ≤ rowMeanOver495 W0 γ0
                (chain495 (k := k) W0 γ0 X0 m) x) := rfl
        have hbaddef : badSet497 (k := k) W0 γ0 (chain495 (k := k) W0 γ0 X0 m) =
            (chain495 (k := k) W0 γ0 X0 m).filter
              (fun x => ¬ (1 - 1 / (9216 * ((k : ℝ)) ^ 2) ≤ rowMeanOver495 W0 γ0
                (chain495 (k := k) W0 γ0 X0 m) x)) := rfl
        rw [hkept, hbaddef]
        exact_mod_cast h
      have hSm_le : (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) ≤
          ((X0.card : ℝ)) := by
        exact_mod_cast Finset.card_le_card (chain495_subset m)
      have hloss : (((badSet497 (k := k) W0 γ0
              (chain495 (k := k) W0 γ0 X0 m)).card : ℝ)) ≤ L * ((X0.card : ℝ)) :=
        le_trans hbadbound (mul_le_mul_of_nonneg_left hSm_le hL0)
      have hsucc_card : (((chain495 (k := k) W0 γ0 X0 (m + 1)).card : ℝ)) =
          (((keptStep495 (k := k) W0 γ0
            (chain495 (k := k) W0 γ0 X0 m)).card : ℝ)) := by
        rw [chain495_succ]
      have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
      rw [hsucc_card]
      have hgoal_eq : (1 - (((m + 1 : ℕ) : ℝ)) * L) * ((X0.card : ℝ)) =
          (1 - (m : ℝ) * L) * ((X0.card : ℝ)) - L * ((X0.card : ℝ)) := by
        rw [hcast]; ring
      rw [hgoal_eq]
      linarith [ih', hpart, hloss]

/-- RowKept494 from the chain mass formula (the Sub547 nesting
`X' i = S_{k-1-i}`), with `(k-1)L ≤ η` replacing `k·d²θ ≤ η`. -/
theorem rowKept494_of_chain_mass497 {k N : ℕ} (hk : 0 < k)
    {X0 W0 : Finset (ZMod N)} {γ0 L : ℝ} (hL0 : 0 ≤ L)
    (hbud : (((k - 1 : ℕ) : ℝ)) * L ≤ eta494 k)
    (hmassS : ∀ m : ℕ, m ≤ k →
      (1 - (m : ℝ) * L) * ((X0.card : ℝ)) ≤
        (((chain495 (k := k) W0 γ0 X0 m).card : ℝ))) :
    RowKept494 k X0 W0 γ0 := by
  classical
  set S : ℕ → Finset (ZMod N) := chain495 (k := k) W0 γ0 X0 with hSdef
  refine ⟨fun i => S (k - 1 - i.val), ?_, ?_, ?_⟩
  · intro i
    exact chain495_subset _
  · intro i
    have hi : i.val < k := i.isLt
    have hm : k - 1 - i.val ≤ k := by omega
    have h1 := hmassS (k - 1 - i.val) hm
    have hmle : ((k - 1 - i.val : ℕ) : ℝ) ≤ (((k - 1 : ℕ) : ℝ)) := by
      exact_mod_cast (by omega : k - 1 - i.val ≤ k - 1)
    have hmL : ((k - 1 - i.val : ℕ) : ℝ) * L ≤ eta494 k :=
      le_trans (mul_le_mul_of_nonneg_right hmle hL0) hbud
    have hnn : (0 : ℝ) ≤ ((X0.card : ℝ)) := Nat.cast_nonneg _
    have hcoef : (1 - eta494 k) ≤ 1 - ((k - 1 - i.val : ℕ) : ℝ) * L := by
      linarith [hmL]
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hnn) h1
  · intro i j hij x hx
    have hijv : i.val < j.val := hij
    set b : ℕ := k - 1 - j.val with hbdef
    have hdecomp : k - 1 - i.val = (b + 1) + (j.val - i.val - 1) := by
      rw [hbdef]; omega
    have hxS : (x : ZMod N) ∈ S (b + 1) := by
      have hsub : S (k - 1 - i.val) ⊆ S (b + 1) := by
        rw [hdecomp]
        exact chain495_add_subset _ _
      exact hsub hx
    have hxgood : 1 - 1 / (9216 * ((k : ℝ)) ^ 2) ≤
        rowMeanOver495 W0 γ0 (S b) (x : ZMod N) := by
      have hmem : (x : ZMod N) ∈ keptStep495 (k := k) W0 γ0 (S b) := by
        have e : S (b + 1) = keptStep495 (k := k) W0 γ0 (S b) :=
          chain495_succ b
        rwa [e] at hxS
      exact (mem_keptStep495.mp hmem).2
    rw [rowMeanOver495_eq_rowMean438 (fun i' => chain495_subset _)]
    exact hxgood

/-- **Conditional maximal-shift RowKept494**: granted maximality of
`γ₀=dens_S(P₀)` over the Bohr family `ℬ`, the parametric
`CarrierAvg497 ℬ c d` at `d=9216k²`, and the budget
`(k-1)·dη/(c(1-η)) ≤ η`, RowKept494 holds.  §6 and the arithmetic
below show both extra hypotheses fail at averaging constants. -/
theorem rowKept494_of_maximal_carrier497 {k N : ℕ} (hk : 0 < k)
    {S X0 W0 P0 : Finset (ZMod N)} {ℬ : Finset (Finset (ZMod N))}
    {γ0 c : ℝ} (hc : 0 < c) (hγ0 : 0 < γ0)
    (hX0eq : X0 = S ∩ P0) (hP0ne : P0.Nonempty)
    (hγ0eq : γ0 = densPiece497 S P0)
    (hmax : ∀ P ∈ ℬ, densPiece497 S P ≤ γ0)
    (hCarrier : CarrierAvg497 ℬ c (9216 * ((k : ℝ)) ^ 2))
    (hbud : (((k - 1 : ℕ) : ℝ)) *
        ((9216 * ((k : ℝ)) ^ 2) * eta494 k / (c * (1 - eta494 k))) ≤
      eta494 k) :
    RowKept494 k X0 W0 γ0 := by
  classical
  set L : ℝ := (9216 * ((k : ℝ)) ^ 2) * eta494 k / (c * (1 - eta494 k)) with hLdef
  have hηhalf : eta494 k ≤ 1 / 2 := eta494_le_half hk
  have hηpos : (0 : ℝ) < eta494 k := eta494_pos hk
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    apply div_nonneg
    · exact mul_nonneg (by positivity) hηpos.le
    · exact mul_nonneg hc.le (by linarith [hηhalf])
  have hX0pos : 0 < X0.card := by
    have hpos : (0 : ℝ) < densPiece497 S P0 := by rw [← hγ0eq]; exact hγ0
    unfold densPiece497 at hpos
    rw [← hX0eq] at hpos
    have hP0pos : (0 : ℝ) < ((P0.card : ℝ)) := by
      exact_mod_cast Finset.card_pos.mpr hP0ne
    have hnum : (0 : ℝ) < ((X0.card : ℝ)) := by
      by_contra hcon
      push_neg at hcon
      have hz : ((X0.card : ℝ)) = 0 := le_antisymm hcon (Nat.cast_nonneg _)
      rw [hz] at hpos
      simp at hpos
    exact_mod_cast hnum
  have hstep : ∀ m : ℕ, m < k →
      (1 - eta494 k) * ((X0.card : ℝ)) ≤
        (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) →
      (((badSet497 (k := k) W0 γ0 (chain495 (k := k) W0 γ0 X0 m)).card : ℝ)) ≤
        L * (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) := by
    intro m _hm hmassm
    have hAne : (chain495 (k := k) W0 γ0 X0 m).Nonempty := by
      have hposR : (0 : ℝ) < (((chain495 (k := k) W0 γ0 X0 m).card : ℝ)) :=
        lt_of_lt_of_le (mul_pos (by linarith [hηhalf] : (0 : ℝ) < 1 - eta494 k)
          (by exact_mod_cast hX0pos)) hmassm
      exact Finset.card_pos.mp (by exact_mod_cast hposR)
    have h := badSet_card_le_of_maximal497 (W0 := W0) hk hc hγ0 hX0eq
      (chain495_subset m) hAne hP0ne hγ0eq hmassm hmax hCarrier
    rw [← hLdef] at h
    exact h
  have hmassS := chain495_mass_of_cond497 (k := k) (X0 := X0) (W0 := W0)
    (γ0 := γ0) (L := L) hL0 hbud hstep
  exact rowKept494_of_chain_mass497 hk hL0 hbud hmassS

/-- Necessary constant: the chain budget `(k-1)L ≤ η` with
`L = dη/(c(1-η))` forces `c ≥ d(k-1)/(1-η)`. -/
theorem carrier_c_ge_of_chain_budget497 {k : ℕ} {c d η L : ℝ}
    (hk : 1 ≤ k) (hc : 0 < c) (hd : 0 < d) (hη : 0 < η) (hη1 : η < 1)
    (hL : L = d * η / (c * (1 - η)))
    (hbud : (((k - 1 : ℕ) : ℝ)) * L ≤ η) :
    ((k : ℝ) - 1) * d ≤ c * (1 - η) ∧ d * ((k : ℝ) - 1) / (1 - η) ≤ c := by
  have hkcast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  rw [hkcast, hL] at hbud
  have hden : (0 : ℝ) < c * (1 - η) := mul_pos hc (sub_pos.mpr hη1)
  have hmul := mul_le_mul_of_nonneg_right hbud hden.le
  have e1 : (((k : ℝ) - 1) * (d * η / (c * (1 - η)))) * (c * (1 - η)) =
      η * (((k : ℝ) - 1) * d) := by
    field_simp
  have e2 : η * (c * (1 - η)) = η * (c * (1 - η)) := rfl
  rw [e1] at hmul
  have hcore : ((k : ℝ) - 1) * d ≤ c * (1 - η) := by
    have hmul' : η * (((k : ℝ) - 1) * d) ≤ η * (c * (1 - η)) := by
      rw [← e2]; exact hmul
    exact le_of_mul_le_mul_left hmul' hη
  refine ⟨hcore, ?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hη1)]
  calc (d * ((k : ℝ) - 1)) = ((k : ℝ) - 1) * d := by ring
    _ ≤ c * (1 - η) := hcore

/-- At averaging constants (`0<c≤1`) and `k≥9216` the maximality loss
`(k-1)L` exceeds `η` by orders of magnitude: with
`η=1/(10000d)`, `L = dη/(c(1-η)) ≥ 1/10000`, so
`(k-1)L ≥ 9215/10000 ≫ η`. -/
theorem chain_loss_gt_eta497 {k : ℕ} (hk : 9216 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    eta494 k < (((k - 1 : ℕ) : ℝ)) *
      ((9216 * ((k : ℝ)) ^ 2) * eta494 k / (c * (1 - eta494 k))) := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (9216 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkcast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; simp
  set d : ℝ := 9216 * ((k : ℝ)) ^ 2 with hddef
  have hdpos : (0 : ℝ) < d := by rw [hddef]; positivity
  have hdge1 : (1 : ℝ) ≤ d := by
    rw [hddef]
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      exact one_le_pow₀ hk1R
    nlinarith [h1]
  have hηpos : (0 : ℝ) < eta494 k := eta494_pos (by omega)
  have hηhalf : eta494 k ≤ 1 / 2 := eta494_le_half hk1
  have hdη : d * eta494 k = 1 / 10000 := by
    unfold eta494
    rw [hddef]
    field_simp
  have hdenpos : (0 : ℝ) < c * (1 - eta494 k) :=
    mul_pos hc0 (by linarith [hηhalf])
  have hdenle1 : c * (1 - eta494 k) ≤ 1 := by
    have h := mul_le_mul hc1 (by linarith [hηpos] : (1 : ℝ) - eta494 k ≤ 1)
      (by linarith [hηhalf] : (0 : ℝ) ≤ 1 - eta494 k) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  have hLge : d * eta494 k ≤ d * eta494 k / (c * (1 - eta494 k)) := by
    rw [le_div_iff₀ hdenpos]
    exact mul_le_of_le_one_right (mul_nonneg hdpos.le hηpos.le) hdenle1
  have hηle : eta494 k ≤ 1 / 10000 := by
    have h1 : eta494 k = 1 / (10000 * d) := by
      unfold eta494; rw [hddef]
    rw [h1]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10000)
    nlinarith [hdge1]
  have hge : (((k - 1 : ℕ) : ℝ)) * (d * eta494 k) ≤
      (((k - 1 : ℕ) : ℝ)) *
        (d * eta494 k / (c * (1 - eta494 k))) :=
    mul_le_mul_of_nonneg_left hLge (Nat.cast_nonneg _)
  rw [hkcast, hdη] at hge
  have h9215 : (9215 : ℝ) / 10000 ≤ ((k : ℝ) - 1) * (1 / 10000) := by
    have h : (9215 : ℝ) ≤ (k : ℝ) - 1 := by linarith [hkR]
    have h2 := mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 1 / 10000)
    have e : (9215 : ℝ) * (1 / 10000) = 9215 / 10000 := by ring
    rwa [e] at h2
  have hnum : (1 : ℝ) / 10000 < 9215 / 10000 := by norm_num
  rw [hkcast, hdη]
  linarith [hηle, hnum, h9215, hge]

/-! ## §6. Finite countermodels in `ZMod 25`

Digit cube `{0,1,2}²` in base 5, read in `ZMod 25` (sums `≤24`, no
wrap).  Row counts over itself into its double are
`4,2,4,2,1,2,4,2,4` (as in Sub554, in `ℤ`).  With the same-centre
normalisation `B₀=univ` (`Γ=∅`), `X₀` the cube, `W₀=2X₀`,
`γ₀=|W₀|/|B₀|=9/25`: row means are `count·25/81`; the five rows of
count `≤2` are bad for every `k≥1`, and the RowKept mass condition
forces every trimmed part to be all of `X₀`.  Hence RowKept494 is
false for this (finite, non-produced) triple, and the only Bohr
piece `univ` has density exactly `γ₀`, refuting bare
`CarrierAvg497`. -/

/-- Finite digit cube in `ZMod 25`. -/
def X0fin497 : Finset (ZMod 25) := {0, 1, 2, 5, 6, 7, 10, 11, 12}

/-- Its double in `ZMod 25`. -/
def W0fin497 : Finset (ZMod 25) := {0, 2, 4, 10, 12, 14, 20, 22, 24}

theorem X0fin497_card : X0fin497.card = 9 := by decide

theorem W0fin497_card : W0fin497.card = 9 := by decide

theorem W0fin497_eq_double497 :
    W0fin497 = X0fin497.image (fun z => z + z) := by decide

/-- Same-centre normalisation at `B₀=univ`: `γ₀=9/25`. -/
theorem gamma0of_univ_fin497 :
    gamma0of Finset.univ X0fin497 = 9 / 25 := by
  unfold gamma0of W0of
  rw [← W0fin497_eq_double497, W0fin497_card, Finset.card_univ, ZMod.card 25]
  norm_num

theorem one_mem_X0fin497 : (1 : ZMod 25) ∈ X0fin497 := by decide

/-- Row count at `x=1` is `2`. -/
theorem rowCount497_fin_one : rowCount497 W0fin497 X0fin497 1 = 2 := by decide

theorem rowMeanOver495_fin_one :
    rowMeanOver495 W0fin497 (9 / 25) X0fin497 1 = 50 / 81 := by
  rw [rowMeanOver495_eq497 (by norm_num : (9 / 25 : ℝ) ≠ 0),
    rowCount497_fin_one, X0fin497_card]
  norm_num

/-- `50/81` is below the RowKept threshold for every `k ≥ 1`. -/
theorem fifty81_lt_threshold497 {k : ℕ} (hk : 1 ≤ k) :
    (50 : ℝ) / 81 < 1 - 1 / (9216 * ((k : ℝ)) ^ 2) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  have hle : 1 / (9216 * ((k : ℝ)) ^ 2) ≤ 1 / 9216 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [hk2])
  have hnum : (50 : ℝ) / 81 < 1 - 1 / 9216 := by norm_num
  linarith [hle, hnum]

/-- `η497 < 1/9`, so `(1-η)·9 > 8`: the mass condition at `|X₀|=9`
forces the full set. -/
theorem eta494_lt_one_div_nine497 {k : ℕ} (hk : 1 ≤ k) :
    eta494 k < 1 / 9 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  unfold eta494
  have hden : (9 : ℝ) < 10000 * (9216 * ((k : ℝ)) ^ 2) := by nlinarith [hk2]
  exact one_div_lt_one_div_of_lt (by norm_num) hden

theorem eq_X0fin497_of_mass497 {k : ℕ} (hk : 1 ≤ k) {Y : Finset (ZMod 25)}
    (hYsub : Y ⊆ X0fin497)
    (hmass : (1 - eta494 k) * ((X0fin497.card : ℝ)) ≤ ((Y.card : ℝ))) :
    Y = X0fin497 := by
  rw [X0fin497_card] at hmass
  have hη := eta494_lt_one_div_nine497 hk
  have hgt8 : (8 : ℝ) < ((Y.card : ℝ)) := by
    have h9 : (((9 : ℕ) : ℝ)) = 9 := by norm_num
    rw [h9] at hmass
    linarith [hmass, hη]
  have h8 : 8 < Y.card := by exact_mod_cast hgt8
  have hle9 : Y.card ≤ 9 := by
    have h := Finset.card_le_card hYsub
    rwa [X0fin497_card] at h
  have hcard : Y.card = 9 := by omega
  exact Finset.eq_of_subset_of_card_le hYsub (by rw [hcard, X0fin497_card])

/-- **RowKept494 is false for the finite triple**
`(X0fin497, W0fin497, 9/25)` for every `k ≥ 2`: mass forces
`X' i = X₀`, and the row at `x=1` over the full target is
`50/81`, below threshold.  Caveat: `N=25`, `Γ=∅` — not a produced
tuple (see `.md`); this refutes RowKept494 as a statement about
arbitrary same-centre-normalised data, and with it the bare
maximal-shift route. -/
theorem not_rowKept494_finite497 {k : ℕ} (hk : 2 ≤ k) :
    ¬ RowKept494 k X0fin497 W0fin497 (9 / 25) := by
  classical
  rintro ⟨X', hsub, hmass, hrow⟩
  have hk1 : 1 ≤ k := by omega
  set i0 : Fin k := ⟨0, by omega⟩ with hi0def
  set i1 : Fin k := ⟨1, by omega⟩ with hi1def
  have hX0eq : X' i0 = X0fin497 :=
    eq_X0fin497_of_mass497 hk1 (hsub i0) (hmass i0)
  have hX1eq : X' i1 = X0fin497 :=
    eq_X0fin497_of_mass497 hk1 (hsub i1) (hmass i1)
  have hij : i0 < i1 := Nat.zero_lt_one
  set x : ↥X0fin497 := ⟨1, one_mem_X0fin497⟩ with hxdef
  have hxmem : ((x : ZMod 25)) ∈ X' i0 := by
    rw [hX0eq]
    exact one_mem_X0fin497
  have hle := hrow i0 i1 hij x hxmem
  have heq := rowMeanOver495_eq_rowMean438 (X0 := X0fin497) (W0 := W0fin497)
    (γ0 := (9 / 25 : ℝ)) (X' := X') hsub (i := i0) (j := i1) x
  rw [heq, hX1eq] at hle
  have hval : rowMeanOver495 W0fin497 (9 / 25) X0fin497 ((x : ZMod 25)) =
      50 / 81 := rowMeanOver495_fin_one
  rw [hval] at hle
  have hthr := fifty81_lt_threshold497 hk1
  linarith [hle, hthr]

/-- Density of `X0fin497` in the unique Bohr piece `univ` is `9/25`. -/
theorem densPiece497_X0fin_univ :
    densPiece497 X0fin497 Finset.univ = 9 / 25 := by
  unfold densPiece497
  rw [Finset.inter_univ, X0fin497_card, Finset.card_univ, ZMod.card 25]
  norm_num

/-- **Bare `CarrierAvg497` is false**: for the family `{univ}` (all
Bohr pieces at `Γ=∅`), the carrier `{1}` in `A=X0fin497` with
`W=2A`, `T=A`, `γ=9/25` is bad (`R=50/81`), but the only piece has
density exactly `γ₀`, so no gain factor `>1` is possible, for any
constant `c>0`.  The data satisfy `W=2T`, `C⊆A=T`, `P₀=univ`. -/
theorem not_carrierAvg497_univ {c : ℝ} (hc : 0 < c) :
    ¬ CarrierAvg497 ({Finset.univ} : Finset (Finset (ZMod 25))) c
      (9216 * ((2 : ℝ)) ^ 2) := by
  classical
  intro h
  have hbad1 : rowMeanOver495 W0fin497 (9 / 25) X0fin497 1 <
      1 - 1 / (9216 * ((2 : ℝ)) ^ 2) := by
    rw [rowMeanOver495_fin_one]
    norm_num
  obtain ⟨P, hPmem, hgain⟩ := h X0fin497 W0fin497 X0fin497 {1} Finset.univ
    (9 / 25) ⟨0, by decide⟩ ⟨0, by decide⟩
    (Finset.singleton_subset_iff.mpr one_mem_X0fin497)
    (by
      intro x hx
      have hx1 : x = 1 := Finset.mem_singleton.mp hx
      rw [hx1]
      exact hbad1)
  have hPeq : P = Finset.univ := Finset.mem_singleton.mp hPmem
  rw [hPeq, densPiece497_X0fin_univ] at hgain
  have hcard1 : (({1} : Finset (ZMod 25)).card : ℝ) = 1 := by simp
  have hcardX : ((X0fin497.card : ℝ)) = 9 := by
    rw [X0fin497_card]; norm_num
  rw [hcard1, hcardX] at hgain
  have hpos : (0 : ℝ) < c * (1 / 9) / (9216 * ((2 : ℝ)) ^ 2) := by
    apply div_pos _ (by norm_num)
    exact mul_pos hc (by norm_num)
  have hlt : (9 / 25 : ℝ) < (9 / 25) * (1 + c * (1 / 9) / (9216 * ((2 : ℝ)) ^ 2)) := by
    have h9 : (0 : ℝ) < 9 / 25 := by norm_num
    calc (9 / 25 : ℝ) = (9 / 25) * 1 := by ring
      _ < (9 / 25) * (1 + c * (1 / 9) / (9216 * ((2 : ℝ)) ^ 2)) :=
          mul_lt_mul_of_pos_left (by linarith [hpos]) h9
  linarith [hgain, hlt]

end

end Erdos787Analytic.Sub560Maxshift

#print axioms Erdos787Analytic.Sub560Maxshift.exists_max_shift_ge_alpha497
#print axioms Erdos787Analytic.Sub560Maxshift.carrier_rowCount_sum_lt497
#print axioms Erdos787Analytic.Sub560Maxshift.exists_densPiece_gain_of_disc497
#print axioms Erdos787Analytic.Sub560Maxshift.bad_card_le_of_carrierAvg497
#print axioms Erdos787Analytic.Sub560Maxshift.chain495_mass_of_cond497
#print axioms Erdos787Analytic.Sub560Maxshift.rowKept494_of_maximal_carrier497
#print axioms Erdos787Analytic.Sub560Maxshift.carrier_c_ge_of_chain_budget497
#print axioms Erdos787Analytic.Sub560Maxshift.chain_loss_gt_eta497
#print axioms Erdos787Analytic.Sub560Maxshift.not_rowKept494_finite497
#print axioms Erdos787Analytic.Sub560Maxshift.not_carrierAvg497_univ
#print axioms Erdos787Analytic.Sub560Maxshift.gamma0of_univ_fin497
