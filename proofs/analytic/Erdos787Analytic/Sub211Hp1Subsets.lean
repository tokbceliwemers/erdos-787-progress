import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub210HrepProd
import Erdos787Analytic.Sub184StageProd

/-!
# Sub211: truth of `Hp1ForSubsets210` / `Hp1Intermediate210`, and repair

Scratch only: `C:\Temp\opencode\sub211_hp1subsets.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `sorry`/`native_decide`.

## Verdict

`Hp1ForSubsets210 1` and `Hp1Intermediate210 1` are **FALSE** (hence both
∀-`kf` statements `Hp1ForSubsets210`/`Hp1Intermediate210` as used in Sub210
are false at `kf = 1`; note both defs quantify over arbitrary produced
tuples with no lower bound on `kf`).  The counterexample is the in-tree
Behrend sphere (`Sub56PairEnergyDirect.sphereSet (2b) b 8 R`, `b^6/8 ≤ |T|`,
only diagonal midpoints, `midRepSum44 = |T|`), lifted to `ℤ` with
`Xp = X'' = Ty = T`, `f =` cast to `ZMod p` for a prime `p` chosen huge.
The point is at `kf = 1`: `Dd 1 ≥ 2^642` (proved below from `le_C2` and
`C1 = 2^36·(3/2)^13 ≥ 2^43`), while `8·exp(363·1) < 2^729`.  Taking
`b² ∈ [Dd 1 / 65536, Dd 1 / 8192]` (`Sub184StageProd.exists_b184`) gives
doubling ratio `≤ 2048·b² ≤ Dd 1` but `|T| ≥ b^6/8 ≥ 2^1875 ≫ 8·exp(363)`,
and `p` is chosen prime with `p > 17·(Dd 1)^4·|T|` (the intermediate
density upper bound) and `p > 2·(2b)^8` (no wraparound / Freiman).
Then the hp1 bound would give `|T| ≤ 8·exp(363)` (`le_of_sq_div_le_self`)
against `midRepSum44 = |T|`: contradiction.

## Why the energy/Cauchy–Schwarz route in the task brief fails

The suggested bound `midRepSum44 T ≥ |T|^4 / |T+T|^2` is false: the
sphere above has `midRepSum44 T = |T|` and `|T+T| ≤ Dd 1·|T|` with
`|T| > (Dd 1)^2`, violating it.  The flawed step is direction:
Cauchy–Schwarz on `Σ_w r(w) = |T|²` lower-bounds the *energy*
`Σ_w r(w)² ≥ |T|⁴/|T+T|`, and `midRepSum44 T ≤ Σ_{z∈T} r(2z)² ≤ E(T)`,
i.e. midRepSum is *below* energy, not above.  No energy estimate can
prove hp1 for arbitrary subsets; doubling alone does not exclude
diagonal-only midpoint sets at `kf = 1` because `Dd 1` is a huge
constant (`≥ 2^642`) dwarfing `exp(363)`.

## Repair

`Hp1Ext211` below restricts hp1 to the sets core210 actually consumes:
`Ext(y) = extSet38 (X''.image f) (s+1) y` for `y` in `goodPrefixes`
(fibres `{a ∈ S : ∀ j, y j + a ∈ 2S}`, not arbitrary subsets), and
`hRepProd211` is proved from it by the Sub210 core argument.
(Caveat, proved in Part 4: even `Hp1Ext211` is false as a ∀-tuple input
at `kf = 1` — Sub184 §4's shifted sphere has a large diagonal-only
good `Ext(0)` — and hence the ∀-tuple conclusion of `hRepProd211` at
`kf = 1` is itself false.  The implication `hRepProd211` is the exact
formal consumption of core210, but a *true* hp1 input for assembled
tuples must use hypotheses beyond the seven tuple hypotheses.)
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub211Hp1Subsets

set_option maxRecDepth 8192

/-! ## Part 1: numeric bounds at `kf = 1` -/

/-- `Dd 1 ≥ 2^642`: `C1 ≥ 2^43` (using `(3/2)^13 ≥ 128`), hence
`C2 1 ≥ 115200·C1² ≥ 2^16·2^86 = 2^102` (`le_C2`), hence
`Dd 1 = 2^30·(C2 1)^6·(3/2)^13 ≥ 2^30·(2^102)^6 = 2^642`. -/
theorem Dd_one_ge_2pow642 : (2 : ℝ) ^ 642 ≤ Sub69MdblBound.Dd 1 := by
  have h32 : (128 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := by norm_num
  have hC1 : (2 : ℝ) ^ 43 ≤ Sub69MdblBound.C1 := by
    calc (2 : ℝ) ^ 43 = (2 : ℝ) ^ 36 * 128 := by
          rw [show (43 : ℕ) = 36 + 7 from rfl, pow_add]; norm_num
      _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
          mul_le_mul_of_nonneg_left h32 (by positivity)
      _ = Sub69MdblBound.C1 := rfl
  have hC1sq : ((2 : ℝ) ^ 43) ^ 2 ≤ Sub69MdblBound.C1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hC1 2
  have hC2 : (2 : ℝ) ^ 102 ≤ (Sub69MdblBound.C2 1 : ℝ) := by
    have hle := Sub69MdblBound.le_C2 1
    simp only [Nat.cast_one, one_pow, mul_one] at hle
    have heq : (2 : ℝ) ^ 102 = (2 : ℝ) ^ 16 * ((2 : ℝ) ^ 43) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    rw [heq]
    calc (2 : ℝ) ^ 16 * ((2 : ℝ) ^ 43) ^ 2
        ≤ 115200 * Sub69MdblBound.C1 ^ 2 :=
          mul_le_mul (by norm_num) hC1sq (by positivity) (by norm_num)
      _ ≤ (Sub69MdblBound.C2 1 : ℝ) := hle
  have hC2pow : ((2 : ℝ) ^ 102) ^ 6 ≤ (Sub69MdblBound.C2 1 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hC2 6
  have hfactor : (1 : ℝ) ≤ (3 * ((1 : ℕ) : ℝ) / 2) ^ 13 := by
    have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := by norm_num
    simpa using h1
  have heq642 : (2 : ℝ) ^ 642
      = (2 : ℝ) ^ 30 * ((2 : ℝ) ^ 102) ^ 6 * 1 := by
    rw [← pow_mul, ← pow_add]
    norm_num
  rw [heq642]
  unfold Sub69MdblBound.Dd
  exact mul_le_mul (mul_le_mul_of_nonneg_left hC2pow (by positivity)) hfactor
    zero_le_one (by positivity)

/-- `exp(363) < 2^726`, crude (`exp 1 < 3`, `3^363 ≤ 4^363 = 2^726`);
ample since the sphere below has `≥ 2^1875` elements. -/
theorem exp363_lt_2pow726 : Real.exp 363 < (2 : ℝ) ^ 726 := by
  have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc Real.exp 363 = (Real.exp 1) ^ 363 := by
        rw [show (363 : ℝ) = ((363 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    _ < (3 : ℝ) ^ 363 :=
        pow_lt_pow_left₀ hexp3 (Real.exp_pos 1).le (by norm_num)
    _ ≤ (4 : ℝ) ^ 363 := pow_le_pow_left₀ (by norm_num) (by norm_num) 363
    _ = (2 : ℝ) ^ 726 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

/-! ## Part 2: the counterexample tuple at `kf = 1` -/

/-- **Counterexample tuple.**  There is a produced-shaped tuple
`(TZ, p, TZ, f)` at `kf = 1` (doubling `≤ Dd 1`, Freiman cast iso,
`N`-bound with `Dr = p`, `p` odd prime) with, for `S = TZ.image f`:
`8·exp(363) < |S|`, the intermediate density
`|S| < (1/(17·(Dd 1)^4))·p`, and `midRepSum44 S = |S|` (diagonal only). -/
theorem exists_sphere_tuple211 :
    ∃ (p : ℕ) (_inst : NeZero p) (TZ : Finset ℤ) (f : ℤ → ZMod p),
      TZ.Nonempty ∧
      ((TZ + TZ).card : ℝ) ≤ Sub69MdblBound.Dd 1 * (TZ.card : ℝ) ∧
      IsAddFreimanIso 2 (↑TZ : Set ℤ) (↑(TZ.image f) : Set (ZMod p)) f ∧
      (p : ℝ) ≤ 8 * (p : ℝ) ^ 4 * (TZ.card : ℝ) + 1 ∧ Odd p ∧
      (8 * Real.exp 363) < ((TZ.image f).card : ℝ) ∧
      ((TZ.image f).card : ℝ)
        < (1 / (17 * (Sub69MdblBound.Dd 1) ^ 4)) * (p : ℝ) ∧
      Sub44Propagation.midRepSum44 (TZ.image f) = ((TZ.image f).card : ℝ) := by
  have hD642 : (2 : ℝ) ^ 642 ≤ Sub69MdblBound.Dd 1 := Dd_one_ge_2pow642
  have hD126 : (2 : ℝ) ^ 126 ≤ Sub69MdblBound.Dd 1 :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hD642
  have hDpos : (0 : ℝ) < Sub69MdblBound.Dd 1 :=
    lt_of_lt_of_le (by positivity) hD642
  obtain ⟨b, hb2, hble, hbge⟩ := Sub184StageProd.exists_b184 hD126
  have hb0 : 0 < b := by omega
  obtain ⟨R, hRcard⟩ := Sub184StageProd.exists_sphere184 hb0 (b := b)
  set T : Finset ℕ := Sub56PairEnergyDirect.sphereSet (2 * b) b 8 R with hTdef
  have hTmem : ∀ x ∈ T, x ∈ Sub56PairEnergyDirect.digSet (2 * b) b 8 ∧
      Sub56PairEnergyDirect.digSq (2 * b) 8 x = R :=
    fun x hx => Sub56PairEnergyDirect.mem_sphereSet.mp hx
  have hTlt : ∀ x ∈ T, x < (2 * b) ^ 8 :=
    fun x hx => Sub56PairEnergyDirect.lt_pow_of_mem_digSet (by omega) 8 x
      (hTmem x hx).1
  set TZ : Finset ℤ := T.image (fun n : ℕ => (n : ℤ)) with hTZdef
  have hTZcard : TZ.card = T.card :=
    Finset.card_image_of_injective _ (fun a b hab => by exact_mod_cast hab)
  have hsposR : (0 : ℝ) < (T.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hRcard
  have hspos : 0 < T.card := by exact_mod_cast hsposR
  have hTZne : TZ.Nonempty :=
    Finset.card_pos.mp (by rw [hTZcard]; exact hspos)
  -- Size: `b^6/8 ≥ 2^1875 > 8·exp(363)`.
  have hb2ge : (2 : ℝ) ^ 626 ≤ (b : ℝ) ^ 2 := by
    have hmul : (65536 : ℝ) * (2 : ℝ) ^ 626 ≤ (65536 : ℝ) * (b : ℝ) ^ 2 := by
      have heq : (65536 : ℝ) * (2 : ℝ) ^ 626 = (2 : ℝ) ^ 642 := by
        rw [show (65536 : ℝ) = (2 : ℝ) ^ 16 by norm_num, ← pow_add]
      rw [heq]
      linarith [hD642, hbge]
    exact le_of_mul_le_mul_left hmul (by norm_num)
  have hb6ge : (2 : ℝ) ^ 1878 ≤ (b : ℝ) ^ 6 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 626) hb2ge 3
    have e1 : ((2 : ℝ) ^ 626) ^ 3 = (2 : ℝ) ^ 1878 := by
      rw [← pow_mul]
    have e2 : ((b : ℝ) ^ 2) ^ 3 = (b : ℝ) ^ 6 := by
      rw [← pow_mul]
    rwa [e1, e2] at h
  have hsize : (8 : ℝ) * Real.exp 363 < (T.card : ℝ) := by
    have h772 : (8 : ℝ) * Real.exp 363 < (2 : ℝ) ^ 729 := by
      have h := mul_lt_mul_of_pos_left exp363_lt_2pow726
        (show (0 : ℝ) < 8 by norm_num)
      have e : (8 : ℝ) * (2 : ℝ) ^ 726 = (2 : ℝ) ^ 729 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
      rwa [e] at h
    have h1875 : (2 : ℝ) ^ 729 ≤ (2 : ℝ) ^ 1878 / 8 := by
      have e : (2 : ℝ) ^ 1878 / 8 = (2 : ℝ) ^ 1875 := by
        have h78 : (2 : ℝ) ^ 1878 = (2 : ℝ) ^ 3 * (2 : ℝ) ^ 1875 := by
          rw [← pow_add]
        rw [h78, show ((2 : ℝ) ^ 3) = 8 by norm_num,
          mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
      rw [e]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (8 : ℝ) * Real.exp 363 < (2 : ℝ) ^ 729 := h772
      _ ≤ (2 : ℝ) ^ 1878 / 8 := h1875
      _ ≤ (b : ℝ) ^ 6 / 8 :=
          (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8)).mpr hb6ge
      _ ≤ (T.card : ℝ) := hRcard
  -- Prime `p` above both `2·(2b)^8` and `17·(Dd 1)^4·|T|`.
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (17 * (Sub69MdblBound.Dd 1) ^ 4 * (T.card : ℝ))
      (2 * (((2 * b) ^ 8 : ℕ) : ℝ)))
  obtain ⟨p, hpn, hpprime⟩ := Nat.exists_infinite_primes n
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hmaxp : max (17 * (Sub69MdblBound.Dd 1) ^ 4 * (T.card : ℝ))
      (2 * (((2 * b) ^ 8 : ℕ) : ℝ)) < (p : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast hpn)
  have hp17 : 17 * (Sub69MdblBound.Dd 1) ^ 4 * (T.card : ℝ) < (p : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hmaxp
  have hpgtN : 2 * ((2 * b) ^ 8 : ℕ) < p := by
    have h : (2 * (((2 * b) ^ 8 : ℕ) : ℝ)) < (p : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hmaxp
    exact_mod_cast h
  have hpgt : 2 * (2 * b) ^ 8 < p := hpgtN
  have hodd : Odd p := by
    apply hpprime.odd_of_ne_two
    have hpos8 : 0 < (2 * b) ^ 8 := by positivity
    omega
  set f : ℤ → ZMod p := fun x => (x : ZMod p) with hfdef
  have hsumTZ : (TZ + TZ).card ≤ (2 * b - 1) ^ 8 := by
    calc (TZ + TZ).card
        ≤ ((Sub56PairEnergyDirect.digSet (2 * b) (2 * b - 1) 8).image
            (fun n : ℕ => (n : ℤ))).card := by
          apply Finset.card_le_card
          intro u hu
          obtain ⟨a, ha, b2, hb2, rfl⟩ := Finset.mem_add.mp hu
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hb2
          refine Finset.mem_image.mpr ⟨x + y,
            Sub184StageProd.add_mem_digSet184 hb0 (hTmem x hxT).1 (hTmem y hyT).1, ?_⟩
          push_cast
          ring
      _ ≤ (Sub56PairEnergyDirect.digSet (2 * b) (2 * b - 1) 8).card :=
          Finset.card_image_le
      _ = (2 * b - 1) ^ 8 :=
          Sub56PairEnergyDirect.card_digSet (by omega) (by omega) 8
  have hdouble : ((TZ + TZ).card : ℝ)
      ≤ Sub69MdblBound.Dd 1 * (TZ.card : ℝ) := by
    have hle1 : ((TZ + TZ).card : ℝ) ≤ (((2 * b - 1) ^ 8 : ℕ) : ℝ) := by
      exact_mod_cast hsumTZ
    have hle2 : (((2 * b - 1) ^ 8 : ℕ) : ℝ) ≤ (256 : ℝ) * (b : ℝ) ^ 8 := by
      have hcast : (((2 * b - 1) ^ 8 : ℕ) : ℝ) = (((2 * b - 1 : ℕ) : ℝ)) ^ 8 := by
        push_cast
        ring
      rw [hcast]
      have hle : (((2 * b - 1 : ℕ)) : ℝ) ≤ 2 * (b : ℝ) := by
        have hnat : 2 * b - 1 ≤ 2 * b := by omega
        have hcast2 : (((2 * b - 1 : ℕ)) : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast2
        linarith
      calc (((2 * b - 1 : ℕ) : ℝ)) ^ 8 ≤ (2 * (b : ℝ)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) hle 8
        _ = (256 : ℝ) * (b : ℝ) ^ 8 := by ring
    have h2048 : 2048 * (b : ℝ) ^ 2 ≤ Sub69MdblBound.Dd 1 := by
      calc 2048 * (b : ℝ) ^ 2
          ≤ 2048 * (Sub69MdblBound.Dd 1 / 8192) :=
            mul_le_mul_of_nonneg_left hble (by norm_num)
        _ = Sub69MdblBound.Dd 1 / 4 := by ring
        _ ≤ Sub69MdblBound.Dd 1 / 1 :=
            div_le_div_of_nonneg_left hDpos.le one_pos (by norm_num)
        _ = Sub69MdblBound.Dd 1 := div_one _
    have hle3 : (256 : ℝ) * (b : ℝ) ^ 8
        ≤ Sub69MdblBound.Dd 1 * (T.card : ℝ) := by
      calc (256 : ℝ) * (b : ℝ) ^ 8 = ((b : ℝ) ^ 6 / 8) * (2048 * (b : ℝ) ^ 2) := by ring
        _ ≤ ((b : ℝ) ^ 6 / 8) * Sub69MdblBound.Dd 1 :=
            mul_le_mul_of_nonneg_left h2048 (by positivity)
        _ ≤ (T.card : ℝ) * Sub69MdblBound.Dd 1 :=
            mul_le_mul_of_nonneg_right hRcard hDpos.le
        _ = Sub69MdblBound.Dd 1 * (T.card : ℝ) := by ring
    rw [hTZcard]
    exact le_trans hle1 (le_trans hle2 hle3)
  have hf : IsAddFreimanIso 2 (↑TZ : Set ℤ) (↑(TZ.image f) : Set (ZMod p)) f := by
    have h := Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval
      (S := TZ) (N := p) (lo := 0) (hi := (((2 * b) ^ 8 : ℕ) : ℤ))
      (by
        intro x hx
        obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨Int.natCast_nonneg n, ?_⟩
        exact_mod_cast (hTlt n hnT).le)
      (by
        have hcastZ : (2 : ℤ) * (((2 * b) ^ 8 : ℕ) : ℤ) < (p : ℤ) := by
          exact_mod_cast hpgt
        simp only [sub_zero]
        exact hcastZ)
    exact h
  have himg : TZ.image f = T.image (fun n : ℕ => (n : ZMod p)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [hTZdef] at hx
      obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨n, hnT, ?_⟩
      rw [hfdef]
      exact (Int.cast_natCast n).symm
    · intro hz
      obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨(n : ℤ), ?_, ?_⟩
      · rw [hTZdef]
        exact Finset.mem_image.mpr ⟨n, hnT, rfl⟩
      · rw [hfdef]
        exact Int.cast_natCast n
  have himgcard : (TZ.image f).card = T.card := by
    rw [himg]
    exact Sub56PairEnergyDirect.card_image_natCast
      (fun x hx => by have h1 := hTlt x hx; omega)
  have hmid : Sub44Propagation.midRepSum44 (TZ.image f) = (T.card : ℝ) := by
    rw [Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hodd
      (y := (0 : Fin 0 → ZMod p)), himg,
      Sub56PairEnergyDirect.pairEnergy38_zero_image_sphereSet hb0 le_rfl
        (by omega) (by omega) (0 : Fin 0 → ZMod p)]
    have hc := Sub56PairEnergyDirect.card_image_natCast
      (p := p) (T := T) (fun x hx => by have h1 := hTlt x hx; omega)
    exact_mod_cast hc
  have hNbound : (p : ℝ) ≤ 8 * (p : ℝ) ^ 4 * (TZ.card : ℝ) + 1 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 0 < p := hpprime.pos
      exact_mod_cast this
    have hs1 : (1 : ℝ) ≤ (TZ.card : ℝ) := by
      rw [hTZcard]
      exact_mod_cast hspos
    have hppow : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ hp1 (by norm_num)
    have hmul : (p : ℝ) * 1 ≤ (p : ℝ) ^ 4 * (TZ.card : ℝ) :=
      mul_le_mul hppow hs1 zero_le_one (by positivity)
    linarith
  have hthresh : (8 : ℝ) * Real.exp 363 < ((TZ.image f).card : ℝ) := by
    rwa [himgcard]
  have hdens : ((TZ.image f).card : ℝ)
      < (1 / (17 * (Sub69MdblBound.Dd 1) ^ 4)) * (p : ℝ) := by
    rw [himgcard]
    have hpos17 : (0 : ℝ) < 17 * (Sub69MdblBound.Dd 1) ^ 4 := by positivity
    have heq : (1 / (17 * (Sub69MdblBound.Dd 1) ^ 4)) * (p : ℝ)
        = (p : ℝ) / (17 * (Sub69MdblBound.Dd 1) ^ 4) := by ring
    rw [heq, lt_div_iff₀ hpos17]
    calc (T.card : ℝ) * (17 * (Sub69MdblBound.Dd 1) ^ 4)
        = 17 * (Sub69MdblBound.Dd 1) ^ 4 * (T.card : ℝ) := by ring
      _ < (p : ℝ) := hp17
  refine ⟨p, inferInstance, TZ, f, hTZne, hdouble, hf, hNbound, hodd,
    hthresh, hdens, ?_⟩
  rw [hmid, himgcard]

/-- **`¬ Hp1ForSubsets210 1`** (hence `Hp1ForSubsets210` is false as the
∀-tuple input of Sub210 at `kf = 1`): apply the input to the Part 2 tuple
with `Ty = TZ`; the bound gives `|S| ≤ 8·exp(363)` against `|S| > 8·exp(363)`
and `midRepSum44 S = |S|`. -/
theorem not_hp1ForSubsets210_one :
    ¬ Sub210HRepProd.Hp1ForSubsets210 1 := by
  intro h
  obtain ⟨p, inst, TZ, f, hTZne, hdouble, hf, hNbound, hodd,
    hthresh, _hdens, hmid⟩ := exists_sphere_tuple211
  haveI : NeZero p := inst
  have hle := h TZ (p : ℝ) p TZ f hTZne hdouble (Finset.Subset.refl _)
    (by have hnn : (0 : ℝ) ≤ (TZ.card : ℝ) := Nat.cast_nonneg _; linarith)
    hf hNbound hodd TZ (Finset.Subset.refl _) (by simpa using hthresh)
  simp only [Nat.cast_one, mul_one] at hle
  rw [hmid] at hle
  have hexppos : (0 : ℝ) < 8 * Real.exp 363 :=
    mul_pos (by norm_num) (Real.exp_pos 363)
  have hspos : (0 : ℝ) < ((TZ.image f).card : ℝ) :=
    lt_of_lt_of_le hexppos hthresh.le
  have hsle := Sub56PairEnergyDirect.le_of_sq_div_le_self hspos hexppos hle
  exact absurd hsle (not_le_of_gt hthresh)

/-- **`¬ Hp1Intermediate210 1`**: same tuple; it also lies in the
intermediate density range by construction (`hp17`). -/
theorem not_hp1Intermediate210_one :
    ¬ Sub210HRepProd.Hp1Intermediate210 1 := by
  intro h
  obtain ⟨p, inst, TZ, f, hTZne, hdouble, hf, hNbound, hodd,
    hthresh, hdens, hmid⟩ := exists_sphere_tuple211
  haveI : NeZero p := inst
  have hle := h TZ (p : ℝ) p TZ f hTZne hdouble (Finset.Subset.refl _)
    (by have hnn : (0 : ℝ) ≤ (TZ.card : ℝ) := Nat.cast_nonneg _; linarith)
    hf hNbound hodd TZ (Finset.Subset.refl _) (by simpa using hthresh) hdens
  simp only [Nat.cast_one, mul_one] at hle
  rw [hmid] at hle
  have hexppos : (0 : ℝ) < 8 * Real.exp 363 :=
    mul_pos (by norm_num) (Real.exp_pos 363)
  have hspos : (0 : ℝ) < ((TZ.image f).card : ℝ) :=
    lt_of_lt_of_le hexppos hthresh.le
  have hsle := Sub56PairEnergyDirect.le_of_sq_div_le_self hspos hexppos hle
  exact absurd hsle (not_le_of_gt hthresh)

/-! ## Part 3: repaired input `Hp1Ext211` and `hRepProd211`

The exact consumption of Sub210's `midAvgExtRep44_core210` is hp1 at
`Ext(y)` for good `y` only.  `Hp1Ext211` states exactly that (no
arbitrary `Ty ⊆ X''`): `E_y = extSet38 S (s+1) y = {a ∈ S : ∀ j,
y j + a ∈ 2S}` with `S = X''.image f`, equivalently the `f`-image of
`X''.filter (· ∈ E_y)` (`image_filter_of_subset210`). -/

/-- **Repaired input (`Hp1Ext211`)**: for every produced tuple and every
good prefix `y` at a successor level with `8·exp(363·kf) < |Ext(y)|`,
the exp-denominator midpoint bound for `Ext(y)` itself. -/
def Hp1Ext211 (kf : ℕ) : Prop :=
  ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
      (f : ℤ → ZMod N),
    Xp.Nonempty →
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
    X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
    ∀ (s : ℕ) (y : Fin (s + 1) → ZMod N),
      y ∈ goodPrefixes (X''.image f)
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ)))) (s + 1) →
      (8 * Real.exp (363 * (kf : ℝ)))
        < ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ) →
      ((((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44
          (Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y))

/-- **`hRepProd211`, per-tuple form**: produced tuple + the ext-restricted
hp1 input at this tuple gives `MidAvgExtRep44 … (8·exp(363·kf)) 1 0`
(Sub210 core, with the application site now exactly an `Ext(y)`). -/
theorem hRepProd211_tuple {kf N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hHp1Ext : ∀ (s : ℕ) (y : Fin (s + 1) → ZMod N),
      y ∈ goodPrefixes (X''.image f)
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ)))) (s + 1) →
      (8 * Real.exp (363 * (kf : ℝ)))
        < ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ) →
      ((((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44
          (Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y))) :
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) 1 0 := by
  apply Sub210HRepProd.midAvgExtRep44_core210 (by positivity)
  intro s y hy
  by_cases hsmall : ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)
      ≤ 8 * Real.exp (363 * (kf : ℝ))
  · exact Or.inl hsmall
  · push_neg at hsmall
    exact Or.inr (hHp1Ext s y hy hsmall)

/-- **`hRepProd211` (∀-form, CountingInput204 shape)**: from the single
repaired input `Hp1Ext211 kf`, the hRep component for produced tuples.
Binder-for-binder as `Sub210HRepProd.hRepProd210`, with `Hp1ForSubsets210`
replaced by the (strictly weaker, ext-only) `Hp1Ext211`. -/
theorem hRepProd211 {kf : ℕ} (hHp1 : Hp1Ext211 kf) :
    ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) 1 0 := by
  intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
  exact hRepProd211_tuple hXpne hdouble hXsub hhalf hf hNbound hNodd
    (hHp1 Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd)

/-! ## Part 4 (bonus, decisiveness): `Hp1Ext211` is also false at `kf = 1`

Ext-restriction alone does not rescue the ∀-tuple input: Sub184 §4's
shifted sphere `S184 = {0} ∪ T' ∪ 2T'` (in `ℤ`, cast to `ZMod p`) is a
produced-shaped tuple at `kf = 1` (doubling `≤ Dd 1` by the `8·(2b)^8`
range bound and `8192·b² ≤ Dd 1`), the prefix `y = (0)` is good
(`tau1Canon ≤ |S|/2 ≤ |Ext(0)|`), `Ext(0) = E184 = {0} ∪ 2T'` has
`midRepSum44 = |Ext|` (diagonal only) and `|Ext| ≥ b^6/8 ≥ 2^1875 >
8·exp(363)`.  Hence `¬ Hp1Ext211 1`, and (MidAvgExtRep44 at `s = 0`
implies the same bound) the ∀-tuple conclusion of `hRepProd211` at
`kf = 1` is itself false.  A correct hp1 input for the produced regime
must use more than the seven tuple hypotheses (e.g. the actual
`kf^13 ≤ log N` scale / density package of assembled tuples). -/

/-- **`¬ Hp1Ext211 1`** via the shifted sphere (Sub184 §4 machinery,
`Sub184StageProd.S184/E184/extSet38_S184_eq184/midRepSum44_E184`). -/
theorem not_hp1Ext211_one : ¬ Hp1Ext211 1 := by
  intro h
  have hD642 : (2 : ℝ) ^ 642 ≤ Sub69MdblBound.Dd 1 := Dd_one_ge_2pow642
  have hD126 : (2 : ℝ) ^ 126 ≤ Sub69MdblBound.Dd 1 :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hD642
  have hDpos : (0 : ℝ) < Sub69MdblBound.Dd 1 :=
    lt_of_lt_of_le (by positivity) hD642
  obtain ⟨b, hb2, hble, hbge⟩ := Sub184StageProd.exists_b184 hD126
  have hb0 : 0 < b := by omega
  obtain ⟨R, hRcard⟩ := Sub184StageProd.exists_sphere184 hb0 (b := b)
  have hRcard184 : (b : ℝ) ^ 6 / 8
      ≤ ((Sub184StageProd.sphere184 b R).card : ℝ) := hRcard
  have hsposR : (0 : ℝ) < ((Sub184StageProd.sphere184 b R).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hRcard
  have hQ8pos : 0 < (2 * b) ^ 8 := by positivity
  obtain ⟨p, hpge, hpprime⟩ :=
    Nat.exists_infinite_primes (16 * (2 * b) ^ 8 + 1)
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hp8 : 8 * (2 * b) ^ 8 < p := by omega
  have hodd : Odd p := by
    apply hpprime.odd_of_ne_two
    omega
  set SZ : Finset ℤ :=
    (Sub184StageProd.S184 b R).image (fun n : ℕ => (n : ℤ)) with hSZdef
  set f : ℤ → ZMod p := fun x => (x : ZMod p) with hfdef
  set Sp : Finset (ZMod p) :=
    (Sub184StageProd.S184 b R).image (fun n : ℕ => (n : ZMod p)) with hSpdef
  set Ep : Finset (ZMod p) :=
    (Sub184StageProd.E184 b R).image (fun n : ℕ => (n : ZMod p)) with hEpdef
  have hSZcard : SZ.card = (Sub184StageProd.S184 b R).card :=
    Finset.card_image_of_injective _ (fun a b hab => by exact_mod_cast hab)
  have hSZcardR : (SZ.card : ℝ)
      = 2 * ((Sub184StageProd.sphere184 b R).card : ℝ) + 1 := by
    rw [hSZcard, Sub184StageProd.card_S184 hb0]
    push_cast
    ring
  have hSpcardN : Sp.card = (Sub184StageProd.S184 b R).card :=
    Sub56PairEnergyDirect.card_image_natCast
      (fun x hx => lt_trans (Sub184StageProd.S184_lt hb0 hx) (by omega))
  have hEpcardN : Ep.card = (Sub184StageProd.E184 b R).card :=
    Sub56PairEnergyDirect.card_image_natCast
      (fun x hx => lt_trans (Sub184StageProd.E184_lt hb0 hx) (by omega))
  have hEpcardR : (Ep.card : ℝ) = ((Sub184StageProd.sphere184 b R).card : ℝ) + 1 := by
    rw [hEpcardN, Sub184StageProd.card_E184 hb0]
    push_cast
    ring
  have hSZne : SZ.Nonempty := by
    rw [← Finset.card_pos, hSZcard, Sub184StageProd.card_S184 hb0]
    have : 0 < (Sub184StageProd.sphere184 b R).card := by exact_mod_cast hsposR
    omega
  have himgSZ : SZ.image f = Sp := Sub184StageProd.image_cast184
  have hsumSZ : (SZ + SZ).card ≤ 8 * (2 * b) ^ 8 := by
    calc (SZ + SZ).card
        ≤ ((Finset.Icc 0 (8 * (2 * b) ^ 8 - 1)).image
            (fun n : ℕ => (n : ℤ))).card := by
          apply Finset.card_le_card
          intro u hu
          obtain ⟨a, ha, b2, hb2, rfl⟩ := Finset.mem_add.mp hu
          rw [hSZdef] at ha hb2
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hb2
          refine Finset.mem_image.mpr ⟨x + y, ?_, by push_cast; ring⟩
          rw [Finset.mem_Icc]
          have h1 := Sub184StageProd.S184_lt hb0 hxS
          have h2 := Sub184StageProd.S184_lt hb0 hyS
          omega
      _ ≤ (Finset.Icc 0 (8 * (2 * b) ^ 8 - 1)).card := Finset.card_image_le
      _ = 8 * (2 * b) ^ 8 := by
          rw [Nat.card_Icc]
          omega
  have h8192 : 8192 * (b : ℝ) ^ 2 ≤ Sub69MdblBound.Dd 1 := by
    calc 8192 * (b : ℝ) ^ 2 ≤ 8192 * (Sub69MdblBound.Dd 1 / 8192) :=
          mul_le_mul_of_nonneg_left hble (by norm_num)
      _ = Sub69MdblBound.Dd 1 := by ring
  have hdouble : ((SZ + SZ).card : ℝ)
      ≤ Sub69MdblBound.Dd 1 * (SZ.card : ℝ) := by
    have hle1 : ((SZ + SZ).card : ℝ) ≤ (2048 : ℝ) * (b : ℝ) ^ 8 := by
      have hcast : ((SZ + SZ).card : ℝ)
          ≤ ((8 * (2 * b) ^ 8 : ℕ) : ℝ) := by exact_mod_cast hsumSZ
      have heq : ((8 * (2 * b) ^ 8 : ℕ) : ℝ) = (2048 : ℝ) * (b : ℝ) ^ 8 := by
        push_cast
        ring
      rwa [heq] at hcast
    have hle3 : (2048 : ℝ) * (b : ℝ) ^ 8
        ≤ Sub69MdblBound.Dd 1 * (SZ.card : ℝ) := by
      calc (2048 : ℝ) * (b : ℝ) ^ 8
          = ((b : ℝ) ^ 6 / 4) * (8192 * (b : ℝ) ^ 2) := by ring
        _ ≤ ((b : ℝ) ^ 6 / 4) * Sub69MdblBound.Dd 1 :=
            mul_le_mul_of_nonneg_left h8192 (by positivity)
        _ ≤ (SZ.card : ℝ) * Sub69MdblBound.Dd 1 := by
            apply mul_le_mul_of_nonneg_right _ hDpos.le
            rw [hSZcardR]
            linarith [hRcard184, hsposR.le]
        _ = Sub69MdblBound.Dd 1 * (SZ.card : ℝ) := by ring
    exact le_trans hle1 hle3
  have hf : IsAddFreimanIso 2 (↑SZ : Set ℤ) (↑(SZ.image f) : Set (ZMod p)) f := by
    have h := Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval
      (S := SZ) (N := p) (lo := 0) (hi := (((4 * (2 * b) ^ 8 : ℕ)) : ℤ))
      (by
        intro x hx
        rw [hSZdef] at hx
        obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨Int.natCast_nonneg n, ?_⟩
        exact_mod_cast (Sub184StageProd.S184_lt hb0 hnS).le)
      (by
        have hcastZ : (2 : ℤ) * (((4 * (2 * b) ^ 8 : ℕ)) : ℤ) < (p : ℤ) := by
          have h8 : 2 * (4 * (2 * b) ^ 8) < p := by omega
          exact_mod_cast h8
        simp only [sub_zero]
        exact hcastZ)
    exact h
  have hNbound : (p : ℝ) ≤ 8 * (p : ℝ) ^ 4 * (SZ.card : ℝ) + 1 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 0 < p := hpprime.pos
      exact_mod_cast this
    have hs1 : (1 : ℝ) ≤ (SZ.card : ℝ) := by
      rw [hSZcardR]
      linarith [hsposR.le]
    have hppow : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ hp1 (by norm_num)
    have hmul : (p : ℝ) * 1 ≤ (p : ℝ) ^ 4 * (SZ.card : ℝ) :=
      mul_le_mul hppow hs1 zero_le_one (by positivity)
    linarith
  -- `|Ext(0)| = |Ep| = sphere + 1 > 8·exp(363)`.
  have hb2ge : (2 : ℝ) ^ 626 ≤ (b : ℝ) ^ 2 := by
    have hmul : (65536 : ℝ) * (2 : ℝ) ^ 626 ≤ (65536 : ℝ) * (b : ℝ) ^ 2 := by
      have heq : (65536 : ℝ) * (2 : ℝ) ^ 626 = (2 : ℝ) ^ 642 := by
        rw [show (65536 : ℝ) = (2 : ℝ) ^ 16 by norm_num, ← pow_add]
      rw [heq]
      linarith [hD642, hbge]
    exact le_of_mul_le_mul_left hmul (by norm_num)
  have hb6ge : (2 : ℝ) ^ 1878 ≤ (b : ℝ) ^ 6 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 626) hb2ge 3
    have e1 : ((2 : ℝ) ^ 626) ^ 3 = (2 : ℝ) ^ 1878 := by rw [← pow_mul]
    have e2 : ((b : ℝ) ^ 2) ^ 3 = (b : ℝ) ^ 6 := by rw [← pow_mul]
    rwa [e1, e2] at h
  have hsizeEp : (8 : ℝ) * Real.exp 363 < (Ep.card : ℝ) := by
    have h772 : (8 : ℝ) * Real.exp 363 < (2 : ℝ) ^ 729 := by
      have h := mul_lt_mul_of_pos_left exp363_lt_2pow726
        (show (0 : ℝ) < 8 by norm_num)
      have e : (8 : ℝ) * (2 : ℝ) ^ 726 = (2 : ℝ) ^ 729 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
      rwa [e] at h
    have h1875 : (2 : ℝ) ^ 729 ≤ (2 : ℝ) ^ 1878 / 8 := by
      have e : (2 : ℝ) ^ 1878 / 8 = (2 : ℝ) ^ 1875 := by
        have h78 : (2 : ℝ) ^ 1878 = (2 : ℝ) ^ 3 * (2 : ℝ) ^ 1875 := by
          rw [← pow_add]
        rw [h78, show ((2 : ℝ) ^ 3) = 8 by norm_num,
          mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
      rw [e]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (8 : ℝ) * Real.exp 363 < (2 : ℝ) ^ 729 := h772
      _ ≤ (2 : ℝ) ^ 1878 / 8 := h1875
      _ ≤ (b : ℝ) ^ 6 / 8 :=
          (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8)).mpr hb6ge
      _ ≤ ((Sub184StageProd.sphere184 b R).card : ℝ) := hRcard
      _ < ((Sub184StageProd.sphere184 b R).card : ℝ) + 1 :=
          lt_add_one _
      _ = (Ep.card : ℝ) := hEpcardR.symm
  -- Goodness of `(0)` at level 1.
  have hSppos : 0 < Sp.card := by
    rw [hSpcardN, Sub184StageProd.card_S184 hb0]
    have : 0 < (Sub184StageProd.sphere184 b R).card := by exact_mod_cast hsposR
    omega
  have hτle : Sub57FinalAssembly.tau1Canon Sp ≤ (Ep.card : ℝ) := by
    have h1 := Sub184StageProd.tau1Canon_le_half_card184 hSppos (S := Sp)
    have hSpR : (Sp.card : ℝ) = 2 * ((Sub184StageProd.sphere184 b R).card : ℝ) + 1 := by
      rw [hSpcardN, Sub184StageProd.card_S184 hb0]
      push_cast
      ring
    rw [hSpR] at h1
    rw [hEpcardR]
    linarith
  have hExtEp : Sub38ExtensionEnergy.extSet38 Sp (0 + 1)
        (fun _ : Fin 1 => (0 : ZMod p)) = Ep :=
    Sub184StageProd.extSet38_S184_eq184 hb0 hp8
  have hgood : (fun _ : Fin 1 => (0 : ZMod p)) ∈
      goodPrefixes (SZ.image f)
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SZ.image f))
          (8 * Real.exp (363 * (((1 : ℕ)) : ℝ)))) (0 + 1) := by
    rw [himgSZ, mem_goodPrefixes_succ]
    refine ⟨?_, ?_⟩
    · rw [mem_goodTuples_one_iff]
      refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
      exact Sub184StageProd.mem_S184.mpr (Or.inl rfl)
    · rw [Sub44Propagation.tau44_one,
        Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38, hExtEp]
      exact hτle
  have hthreshExt : (8 * Real.exp (363 * (((1 : ℕ)) : ℝ)))
      < ((Sub38ExtensionEnergy.extSet38 (SZ.image f) (0 + 1)
          (fun _ : Fin 1 => (0 : ZMod p))).card : ℝ) := by
    rw [himgSZ, hExtEp]
    simpa using hsizeEp
  have hle := h SZ (p : ℝ) p SZ f hSZne hdouble (Finset.Subset.refl _)
    (by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num))
    hf hNbound hodd 0 (fun _ : Fin 1 => (0 : ZMod p)) hgood hthreshExt
  simp only [Nat.cast_one, mul_one] at hle
  rw [himgSZ, hExtEp,
    show Sub44Propagation.midRepSum44 Ep = (Ep.card : ℝ) from
      Sub184StageProd.midRepSum44_E184 hb0 hp8] at hle
  have hexppos : (0 : ℝ) < 8 * Real.exp 363 :=
    mul_pos (by norm_num) (Real.exp_pos 363)
  have hsposEp : (0 : ℝ) < (Ep.card : ℝ) := lt_of_lt_of_le hexppos hsizeEp.le
  have hsle := Sub56PairEnergyDirect.le_of_sq_div_le_self hsposEp hexppos hle
  exact absurd hsle (not_le_of_gt hsizeEp)

/-- **The ∀-tuple conclusion of `hRepProd211` at `kf = 1` is false**:
`MidAvgExtRep44` at a good level-1 prefix is exactly the `Hp1Ext211`
bound (denominator `K·1^0 = K`), so the conclusion ∀-statement would
imply `Hp1Ext211 1`. -/
theorem not_hRepProd211_conclusion_one :
    ¬ ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd 1 * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (((1 : ℕ)) : ℝ))) 1 0 := by
  intro H
  apply not_hp1Ext211_one
  intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    s y hy _hthr
  have hmid := H Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
  have hb := hmid s y (by simpa using hy)
  simpa using hb

end Erdos787Analytic.Sub211Hp1Subsets

#print axioms Erdos787Analytic.Sub211Hp1Subsets.Dd_one_ge_2pow642
#print axioms Erdos787Analytic.Sub211Hp1Subsets.exp363_lt_2pow726
#print axioms Erdos787Analytic.Sub211Hp1Subsets.exists_sphere_tuple211
#print axioms Erdos787Analytic.Sub211Hp1Subsets.not_hp1ForSubsets210_one
#print axioms Erdos787Analytic.Sub211Hp1Subsets.not_hp1Intermediate210_one
#print axioms Erdos787Analytic.Sub211Hp1Subsets.hRepProd211_tuple
#print axioms Erdos787Analytic.Sub211Hp1Subsets.hRepProd211
#print axioms Erdos787Analytic.Sub211Hp1Subsets.not_hp1Ext211_one
#print axioms Erdos787Analytic.Sub211Hp1Subsets.not_hRepProd211_conclusion_one
