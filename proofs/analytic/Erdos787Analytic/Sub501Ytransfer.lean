import Erdos787Analytic.Sub497Hno
import Erdos787Analytic.Sub268UniformParity
import Erdos787Analytic.Sub269ResidualModel

/-!
# Sub485 (scratch): `YTransfer253` modulo a named global midpoint-class
partition; containment discharge attempt at the produced `kf` floor —
gap proved (`ell = 0` is consistent with every stated containment bound,
while `|X''|` is forced far above the `(Dd kf)^198` budget).

Scratch only: `C:\Temp\opencode\sub485_ytransfer.lean` (+ `.md`).
No edits to `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub485_ytransfer.lean` (retry once).
No `sorry` / `native_decide`.

## Verbatim `YTransfer253` (`Sub253UniformHno.lean:106-107`)

```lean
def YTransfer253 (X'' Y : Finset ℤ) (L : ℝ) : Prop :=
  ∀ A ⊆ X'', yPairCount253 A Y ≤ L * intPairCount X'' A
```

Sub497 consumption (`Sub497Hno.lean:370-382`, `exists_kf0_weightedAt484`):
for all large `kf`, `YTransfer253 X'' Y ((Dd kf)^198)` at every produced
tuple `ProducedTuple209 X Y Y0 Xp X'' d f` implies `WeightedAt kf`.

Produced fields used (`Sub209Hp1Prod.lean:598-617`): `Xp ⊆ Y0 ∩ X`,
`((Xp+Xp).card:ℝ) ≤ Dd kf * Xp.card`, `Xp.Nonempty`,
`thr ≤ 691200 * C1^2 * kf^29 * Xp.card` (`thr = oneThirteenthThreshold
(1/1024) kf`), `X'' ⊆ Xp`, `Xp.card/2 ≤ X''card`, Freiman iso
`X'' → ZMod N`, `N ≤ 8 * Dd^4 * Xp.card + 1`, and `ThresholdData.hkbig`:
`115200 * C1^2 ≤ kf` with `C1 = 2^36 * (3/2)^13` (`Sub69MdblBound.C1`),
i.e. `kf ≥ 115200 * C1^2 ≈ 2^104.02`.

## What is proved

* §2: `UniformInt252 X'' L ⇒ YTransfer253 X'' Y L` (any `Y`): distinct
  `Y`-pairs are among all `|A|^2` pairs.
* §3: the named global hypothesis `MidpointClassPartition485`: a class
  function into `C`, per-class boxes `Box c`, every same-class pair has a
  midpoint in `Box c`, and box→`X''` equidistribution with loss `R`
  (`pairCountW485 (Box c) A_c ≤ R * intPairCount X'' A_c`).  Modulo it,
  `UniformInt252 X'' (#C * R)` (Sub268 Cauchy combination), hence
  `intPairCount X'' X'' ≥ |X''|^2 / (#C * R)` in multiplicative form and
  `YTransfer253` at loss `#C * R`, in particular at `(Dd kf)^198` if
  `#C * R ≤ (Dd kf)^198`.  §6 composes with Sub497: eventually in `kf`,
  the partition hypothesis at budget at every produced tuple implies
  `WeightedAt kf`.
* §4: containment at a produced tuple.  Applying in-tree
  `freiman_containment_unconditional_ratio` (`TuranConflict.lean:30496`)
  to `S = X''.image f` with `M = Mdbl kf = 2 * Dd kf` (doubling via
  `Xp`, density via `N ≤ 8 * Dd^4 * |Xp| + 1`) gives `x0 ≠ 0`, `ell`, `T`
  with `S ⊆ T + progdiff x0 ell`, `#T * (ell+1) ≤ M^5 * #S`,
  `#S ≤ #T * (2*ell+1)` (covering), `ell ≤ N`, `2*ell ≤ 34 * M^4 * #S`,
  and a Bohr set `D` with only `ell ≤ ell0` and the root bound on `ell0`.
* §5 (scale, proved): at every produced tuple,
  `(Dd kf)^198 < |X''|` (in fact `|X''| ≥ thr / (2*691200*C1^2*kf^29)`
  with `log thr ≥ kf^13 / 1024`, while
  `log ((Dd kf)^198 * (2*691200*C1^2*kf^29)) ≤ 36036*kf + (119 + 29*kf)`
  via in-tree `log_Mdbl_le_181`, `log_C1_le_49`).  The floor
  `kf ≥ 115200*C1^2 ≥ 2^88` makes `kf^13/1024` dominate.  So the floor
  does **not** rescue the class count; it forces `|S|=|X''|` enormous.
* §5 (gap, proved): the stated containment bounds admit `ell = 0`,
  `#T = #S` with class count `#T * 2 > (Dd kf)^198`; the root bound
  constrains `ell0 ≥ ell`, never `ell` from below.  A budget discharge
  would need the extra hypothesis `ell + 1 ≥ 2 * M^5 * #S / (Dd kf)^198`
  (equivalently `#T * 2 ≤ (Dd kf)^198` given covering), which is absent.
* §6 (per-class equid gap, proved): box→witness equidistribution with
  any fixed `R` fails from box data alone: powers-of-3 `A257 n` in the
  interval box has `pairCountW485 Box A257 ≥ n^2` but
  `intPairCount A257 A257 = n` (Sub265 AP-free lemma).  This family has
  density `→ 0` in its box, so it refutes box-only equidistribution,
  not the produced density-`≥1/2`-in-`Xp` statement; a global argument
  must use density + doubling + `hno` together (cf. Sub265).

Verdict (details + arithmetic in the `.md`): **conditional theorem
proved; containment discharge fails by a proved gap.**  At the floor
`log2 Dd = 661.74 + 181 * log2 kf ≈ 19490`, `ln (Dd kf)^198 ≈ 2.69e6`,
`5 ln M ≈ 6.76e4` fits, but the `|S|` factor in `#T ≤ M^5 * |S|/(ell+1)`
has `ln |S| ≥ ln thr - O(kf) ≈ 10^421`, so required
`ln ell ≳ ln |S| - 2.62e6 ≈ 10^421`; available is only `ell ≤ ell0`.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub501Ytransfer

set_option maxRecDepth 8192

/-! ## §1. `UniformInt252` ⇒ `YTransfer253` (trivial direction) -/

/-- Distinct `Y`-pairs are among all ordered pairs: `yPairCount ≤ |A|^2`. -/
theorem yPairCount_le_card_sq485 (A Y : Finset ℤ) :
    Sub253UniformHno.yPairCount253 A Y ≤ (A.card : ℝ) ^ 2 := by
  unfold Sub253UniformHno.yPairCount253
  have hle : (((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card : ℝ)
      ≤ (((A ×ˢ A).card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_product] at hle
  push_cast at hle
  rw [pow_two]
  exact hle

/-- **Uniform ⇒ transfer**: `UniformInt252 X'' L` gives
`YTransfer253 X'' Y L` for every `Y` (since `yPairCount A Y ≤ |A|^2`). -/
theorem YTransfer_of_uniform485 {X'' Y : Finset ℤ} {L : ℝ}
    (hU : Sub252MainTerm.UniformInt252 X'' L) :
    Sub253UniformHno.YTransfer253 X'' Y L := by
  intro A hA
  exact le_trans (yPairCount_le_card_sq485 A Y) (hU A hA)

/-- Monotonicity in the loss. -/
theorem YTransfer_mono485 {X'' Y : Finset ℤ} {L L' : ℝ} (hLL : L ≤ L')
    (hT : Sub253UniformHno.YTransfer253 X'' Y L) :
    Sub253UniformHno.YTransfer253 X'' Y L' := by
  intro A hA
  refine le_trans (hT A hA) ?_
  exact mul_le_mul_of_nonneg_right hLL
    (Sub253UniformHno.intPairCount253_nonneg X'' A)

/-! ## §2. Pair counts with witnesses in a finset `W` -/

/-- Ordered midpoint-pair count with witnesses in `W` (real cast).  For
`W = X''` this is `intPairCount X''` definitionally. -/
noncomputable def pairCountW485 (W B : Finset ℤ) : ℝ :=
  ((((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z))).card : ℝ))

theorem pairCountW485_nonneg (W B : Finset ℤ) : 0 ≤ pairCountW485 W B :=
  Nat.cast_nonneg _

/-- If every pair of `B` has a midpoint in `W`, then `|B|^2 ≤ pairCount W B`
(loss `1` against the box `W`). -/
theorem card_sq_le_pairCountW485_of_all_mid {W B : Finset ℤ}
    (h : ∀ a ∈ B, ∀ b ∈ B, ∃ z ∈ W, a + b = z + z) :
    (B.card : ℝ) ^ 2 ≤ pairCountW485 W B := by
  classical
  have hall : ((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z)))
      = B ×ˢ B := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨z, hzW, hzsum⟩ := h p.1 hp.1 p.2 hp.2
    exact Finset.mem_image.mpr ⟨z, hzW, hzsum.symm⟩
  unfold pairCountW485
  rw [hall, Finset.card_product]
  push_cast
  rw [pow_two]

/-! ## §3. Named global midpoint-class partition ⇒ Uniform ⇒ YTransfer -/

/-- **Named hypothesis (global midpoint-class partition)**
`MidpointClassPartition485 X'' cls C Box R`:
(1) every `a ∈ X''` lies in a class `cls a ∈ C`;
(2) every same-class pair (in every `A ⊆ X''`) has a midpoint in the
class box `Box c` (the digit-box/GAP parity property, globally);
(3) box→`X''` equidistribution per class with loss `R`:
`pairCountW485 (Box c) A_c ≤ R * intPairCount X'' A_c`.
Clauses (2)+(3) are the two inputs not supplied by containment
(§§5–6 gaps); clause (1) is supplied by a cover. -/
def MidpointClassPartition485 {ι : Type*} [DecidableEq ι] (X'' : Finset ℤ)
    (cls : ℤ → ι) (C : Finset ι) (Box : ι → Finset ℤ) (R : ℝ) : Prop :=
  (∀ a ∈ X'', cls a ∈ C) ∧
  (∀ (A : Finset ℤ), A ⊆ X'' → ∀ c ∈ C,
    ∀ a ∈ A.filter (fun x => cls x = c), ∀ b ∈ A.filter (fun x => cls x = c),
      ∃ z ∈ Box c, a + b = z + z) ∧
  (∀ (A : Finset ℤ), A ⊆ X'' → ∀ c ∈ C,
    pairCountW485 (Box c) (A.filter (fun x => cls x = c))
      ≤ R * Sub252MainTerm.intPairCount X'' (A.filter (fun x => cls x = c)))

/-- **Conditional uniform bound**: modulo
`MidpointClassPartition485 X'' cls C Box R` (with `0 ≤ R`),
`UniformInt252 X'' (#C * R)`.  Proof: per class, (2) gives
`|A_c|^2 ≤ pairCount (Box c) A_c` and (3) transfers to `X''`-witnesses;
Sub268 Cauchy combination over classes. -/
theorem uniform_of_midpointClassPartition485 {ι : Type*} [DecidableEq ι]
    {X'' : Finset ℤ} {cls : ℤ → ι} {C : Finset ι} {Box : ι → Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (hpart : MidpointClassPartition485 X'' cls C Box R) :
    Sub252MainTerm.UniformInt252 X'' ((C.card : ℝ) * R) := by
  classical
  obtain ⟨hmaps, hmid, hequid⟩ := hpart
  intro A hA
  have h := Sub268UniformParity.card_sq_le_classes_mul_intPairCount258
    (cls := cls) (C := C) (X'' := X'') (A := A) (L := R) hR
    (fun a ha => hmaps a (hA ha))
    (by
      intro c hc
      have h1 : ((A.filter (fun a => cls a = c)).card : ℝ) ^ 2
          ≤ pairCountW485 (Box c) (A.filter (fun a => cls a = c)) :=
        card_sq_le_pairCountW485_of_all_mid (fun a ha b hb => hmid A hA c hc a ha b hb)
      have h2 := hequid A hA c hc
      have h3 : Sub252MainTerm.intPairCount X''
            (A.filter (fun a => cls a = c))
          = ((Sub268UniformParity.pairSetMid258 X''
              (A.filter (fun a => cls a = c))).card : ℝ) :=
        Sub268UniformParity.intPairCount_eq_pairSetMid258 X'' _
      rw [h3] at h2
      exact le_trans h1 h2)
  exact h

/-- **Conditional midpoint lower bound at `A = X''`** (multiplicative
form of `intPairCount X'' ≥ |X''|^2 / (#C * R)`). -/
theorem card_sq_le_classes_mul_intPairCount485 {ι : Type*} [DecidableEq ι]
    {X'' : Finset ℤ} {cls : ℤ → ι} {C : Finset ι} {Box : ι → Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (hpart : MidpointClassPartition485 X'' cls C Box R) :
    (X''.card : ℝ) ^ 2
      ≤ ((C.card : ℝ) * R) * Sub252MainTerm.intPairCount X'' X'' :=
  uniform_of_midpointClassPartition485 hR hpart X'' (Finset.Subset.refl _)

/-- **Conditional `YTransfer253`** at loss `#C * R`. -/
theorem YTransfer_of_midpointClassPartition485 {ι : Type*} [DecidableEq ι]
    {X'' Y : Finset ℤ} {cls : ℤ → ι} {C : Finset ι} {Box : ι → Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (hpart : MidpointClassPartition485 X'' cls C Box R) :
    Sub253UniformHno.YTransfer253 X'' Y ((C.card : ℝ) * R) :=
  YTransfer_of_uniform485 (uniform_of_midpointClassPartition485 hR hpart)

/-- **Conditional `YTransfer253` at the Sub497 budget loss**
`(Dd kf)^198`, from a partition with `#C * R ≤ (Dd kf)^198`. -/
theorem YTransfer_budget_of_midpointClassPartition485
    {ι : Type*} [DecidableEq ι] {kf : ℕ}
    {X'' Y : Finset ℤ} {cls : ℤ → ι} {C : Finset ι} {Box : ι → Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (hpart : MidpointClassPartition485 X'' cls C Box R)
    (hbudget : (C.card : ℝ) * R ≤ (Sub69MdblBound.Dd kf) ^ 198) :
    Sub253UniformHno.YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ 198) :=
  YTransfer_mono485 hbudget
    (YTransfer_of_midpointClassPartition485 hR hpart)

/-! ## §4. Containment at a produced tuple (`S = X''.image f`, `M = Mdbl`) -/

/-- **Produced scale facts**: `kf ≥ 115200 * C1^2` (from
`ThresholdData.hkbig`) gives `2 ≤ kf` and `(2:ℝ)^88 ≤ kf`
(the `hk88` route of `Sub209Hp1Prod.hp1_prod209`). -/
theorem two_le_and_two_pow88_of_hkbig485 {kf : ℕ}
    (hkbig : (115200 : ℝ) * (Sub69MdblBound.C1) ^ 2 ≤ (kf : ℝ)) :
    2 ≤ kf ∧ (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by
  have hC1ge : (2 : ℝ) ^ 36 ≤ Sub69MdblBound.C1 := by
    unfold Sub69MdblBound.C1
    exact le_mul_of_one_le_right (pow_nonneg (by norm_num) _)
      (one_le_pow₀ (by norm_num))
  have hC1sq : ((2 : ℝ) ^ 36) ^ 2 ≤ (Sub69MdblBound.C1) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hC1ge 2
  have h2pow72 : ((2 : ℝ) ^ 36) ^ 2 = (2 : ℝ) ^ 72 := by
    rw [← pow_mul]
  have hkbig' : (115200 : ℝ) * (2 : ℝ) ^ 72 ≤ (kf : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by rwa [h2pow72] at hC1sq) (by norm_num)) hkbig
  have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by
    have h88lt : (2 : ℝ) ^ 88 < 115200 * (2 : ℝ) ^ 72 := by
      have heq : (2 : ℝ) ^ 88 = 65536 * (2 : ℝ) ^ 72 := by
        rw [show (88 : ℕ) = 16 + 72 by norm_num, pow_add]
        norm_num
      rw [heq]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    linarith
  have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by
    have h2le88 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ 88 :=
      pow_le_pow_right₀ (by norm_num) (show (1 : ℕ) ≤ 88 by norm_num)
    rw [pow_one] at h2le88
    linarith
  exact ⟨by exact_mod_cast hk2R, hk88⟩

/-- **Containment extraction at a produced tuple.**  Applies
`freiman_containment_unconditional_ratio` to `S = X''.image f` with
`M = Mdbl kf`.  Conclusions quoted: cover of `S` by `#T` translates of
`progdiff x0 ell`, `#T * (ell+1) ≤ M^5 * #S`, `ell ≤ N`,
`2 * ell ≤ 34 * M^4 * #S`, the Bohr datum `D` with `#D ≤ 8 log(1/δ)/δ`,
`bohrSet … ⊆ 2•S - 2•S`, and `ell ≤ ell0` with the root bound on `ell0`
only.  Also `#S ≤ #T * (2*ell+1)` from the covering. -/
theorem containment_produced485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    ∃ (x0 : ZMod N) (ell : ℕ) (T : Finset (ZMod N)),
      x0 ≠ 0 ∧ (X''.image f) ⊆ T + Sub98BogolyubovDischarge.progdiff x0 ell ∧
      (T.card : ℝ) * ((ell : ℝ) + 1)
        ≤ (Sub69MdblBound.Mdbl kf) ^ 5 * ((X''.image f).card : ℝ) ∧
      ((X''.image f).card : ℝ) ≤ (T.card : ℝ) * (2 * (ell : ℝ) + 1) ∧
      ell ≤ N ∧ (2 * (ell : ℝ))
        ≤ 34 * (Sub69MdblBound.Mdbl kf) ^ 4 * ((X''.image f).card : ℝ) ∧
      ∃ D : Finset (AddChar (ZMod N) ℂ),
        (D.card : ℝ) ≤ 8 * Real.log (1 / (((X''.image f).card : ℝ) / (N : ℝ)))
          / (((X''.image f).card : ℝ) / (N : ℝ)) ∧
        bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))
          ⊆ 2 • (X''.image f) - 2 • (X''.image f) ∧
        ∃ ell0 : ℕ, ell ≤ ell0 ∧
          (∀ j : ℕ, j ≤ ell0 →
            j • x0 ∈ bohrSet D
              (1 / (2 * ((D.card : ℝ) + 1)))) ∧
          (1 / (2 * ((D.card : ℝ) + 1))) *
              (N : ℝ) ^ ((1 : ℝ) / (D.card : ℝ)) / (4 * Real.pi) - 1
            ≤ (ell0 : ℝ) := by
  classical
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, hdouble, _hXpdiag,
    hXpne, _hthrXp, hXsub, hhalf, hf, hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hk1 : 1 ≤ kf := hdata.1
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  -- `X''` nonempty, `S` nonempty.
  have hX''pos : (0 : ℝ) < (X''.card : ℝ) := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    linarith [hhalf, hXppos]
  have hX''ne : X''.Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hX''pos)
  have hSne : (X''.image f).Nonempty :=
    Finset.Nonempty.image hX''ne f
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    rw [hScard]; exact hX''pos
  have hSge1 : (1 : ℝ) ≤ ((X''.image f).card : ℝ) := by
    have h : 0 < (X''.image f).card := Finset.card_pos.mpr hSne
    exact_mod_cast h
  -- Doubling at `X''` with coefficient `2 * Dd kf` (Xp route, Sub209).
  have hdoubleX'' : ((X'' + X'').card : ℝ)
      ≤ (2 * Sub69MdblBound.Dd kf) * (X''.card : ℝ) := by
    have hsub : X'' + X'' ⊆ Xp + Xp := Finset.add_subset_add hXsub hXsub
    have hcardle : ((X'' + X'').card : ℝ) ≤ ((Xp + Xp).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hXp_le : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by linarith [hhalf]
    calc ((X'' + X'').card : ℝ) ≤ ((Xp + Xp).card : ℝ) := hcardle
      _ ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) := hdouble
      _ ≤ Sub69MdblBound.Dd kf * (2 * (X''.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXp_le hDdpos.le
      _ = (2 * Sub69MdblBound.Dd kf) * (X''.card : ℝ) := by ring
  have hdoubleS : (((X''.image f) + (X''.image f)).card : ℝ)
      ≤ (Sub69MdblBound.Mdbl kf) * ((X''.image f).card : ℝ) := by
    have h := Sub38ExtensionEnergy.card_add_le_of_freimanIso38 hf
      (Set.Subset.refl _) hdoubleX''
    have hM : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rwa [hM]
  -- Density: `1 / (17 * M^4) ≤ #S / N` from `N ≤ 8 * Dd^4 * |Xp| + 1`.
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have hMpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Mdbl hk1)
  have hM4pos : (0 : ℝ) < 17 * (Sub69MdblBound.Mdbl kf) ^ 4 := by positivity
  have hDd4ge1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := one_le_pow₀ hDd1
  have hNle17 : (N : ℝ) ≤ 17 * (Sub69MdblBound.Mdbl kf) ^ 4
      * ((X''.image f).card : ℝ) := by
    have hM4 : (Sub69MdblBound.Mdbl kf) ^ 4
        = 16 * (Sub69MdblBound.Dd kf) ^ 4 := by
      unfold Sub69MdblBound.Mdbl; ring
    have hXp_le2 : (Xp.card : ℝ) ≤ 2 * ((X''.image f).card : ℝ) := by
      rw [hScard]; linarith [hhalf]
    have hstep1 : (N : ℝ) ≤ 16 * (Sub69MdblBound.Dd kf) ^ 4
        * ((X''.image f).card : ℝ) + 1 := by
      refine le_trans hNbound ?_
      have hmul := mul_le_mul_of_nonneg_left hXp_le2
        (show (0 : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 by positivity)
      have hpos4 : (0 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := by positivity
      nlinarith [hmul, hpos4, hSposR]
    have hge : (1 : ℝ) ≤ 256 * (Sub69MdblBound.Dd kf) ^ 4
        * ((X''.image f).card : ℝ) := by
      have h256 : (1 : ℝ) ≤ 256 * (Sub69MdblBound.Dd kf) ^ 4 := by
        nlinarith [hDd4ge1]
      have hmul := mul_le_mul h256 hSge1 zero_le_one (le_trans zero_le_one h256)
      simpa using hmul
    rw [hM4]
    nlinarith [hstep1, hge]
  have hdensity : 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ ((X''.image f).card : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ hM4pos hNposR]
    have h := hNle17
    nlinarith [h]
  have hN2 : 2 ≤ N := by
    obtain ⟨a0, ha0⟩ := hXpne
    have h0mem : (0 : ℤ) ∈ 2 • Xp - 2 • Xp := by
      have h := Sub26FreimanEmb.sub_mem_two_nsmul_sub_two_nsmul ha0 ha0 ha0 ha0
      simpa using h
    have hcardpos : 0 < (2 • Xp - 2 • Xp).card :=
      Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  obtain ⟨x0, ell, T, hx0, hcov, _hpt, _hTell5, _hTell6, hTell1, hellN, h2ell,
    D, hDcard, hBohrsub, ell0, hellell0, hprog, hroot⟩ :=
    Sub98BogolyubovDischarge.freiman_containment_unconditional_ratio hN2 hSne
      (Sub69MdblBound.one_le_Mdbl hk1) hdoubleS hdensity
  -- Covering lower bound `#S ≤ #T * (2*ell+1)`.
  have hcovNat : (X''.image f).card ≤ T.card * (2 * ell + 1) := by
    refine le_trans (Finset.card_le_card hcov) ?_
    refine le_trans Finset.card_add_le ?_
    exact Nat.mul_le_mul_left _ (Sub269ResidualModel.card_progdiff_le258 x0 ell)
  have hcovR : ((X''.image f).card : ℝ) ≤ (T.card : ℝ) * (2 * (ell : ℝ) + 1) := by
    have hcast : (((X''.image f).card : ℕ) : ℝ)
        ≤ ((T.card * (2 * ell + 1) : ℕ) : ℝ) := by exact_mod_cast hcovNat
    push_cast at hcast
    exact hcast
  exact ⟨x0, ell, T, hx0, hcov, hTell1, hcovR, hellN, h2ell,
    D, hDcard, hBohrsub, ell0, hellell0, hprog, hroot⟩

/-! ## §5. Produced scale: `(Dd kf)^198 < |X''|`, and the `ell = 0` gap -/

theorem log_two_le_one485 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

set_option maxRecDepth 10000 in
/-- **Budget times produced denominator `< thr`**: for `2 ≤ kf`,
`115200 * C1^2 ≤ kf` (hence `2^88 ≤ kf`),
`((Dd kf) * kf)^198 * (2 * 691200 * C1^2 * kf^29)
  < oneThirteenthThreshold (1/1024) kf`.
Log proof: LHS log `≤ 198 * 182 * kf + (21 + 2*49 + 29*kf) ≤ 36184 * kf`
(in-tree `log_Mdbl_le_181`: `log (Mdbl kf) ≤ 181 * kf`, so
`log Dd ≤ 181 * kf`; `log_C1_le_49`), while
`log thr = (1/1024) * kf^13 * (log (2*kf) + 1)^9 ≥ kf^13 / 1024
  > 36184 * kf` since `kf ≥ 2^88`. -/
theorem budget_mul_denom_lt_thr485 {kf : ℕ} (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * (Sub69MdblBound.C1) ^ 2 ≤ (kf : ℝ))
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) :
    ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198
        * (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
      < oneThirteenthThreshold (1 / 1024) kf := by
  classical
  have hk1 : 1 ≤ kf := by omega
  have hkfpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hkf1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  have hC1pos : (0 : ℝ) < Sub69MdblBound.C1 :=
    lt_of_lt_of_le zero_lt_one Sub69MdblBound.C1_ge_one
  have hdenompos : (0 : ℝ)
      < 2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 := by
    apply mul_pos _ (pow_pos hkfpos 29)
    apply mul_pos _ (pow_pos hC1pos 2)
    norm_num
  -- Log bounds.
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig
  have hlogDd_le : Real.log (Sub69MdblBound.Dd kf) ≤ 181 * (kf : ℝ) := by
    have hle : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
      unfold Sub69MdblBound.Mdbl; linarith [hDdpos.le]
    exact le_trans (Real.log_le_log hDdpos hle) hlogMdbl
  have hlogkf_le : Real.log (kf : ℝ) ≤ (kf : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hkfpos) (by linarith)
  have hlogDdMul : Real.log ((Sub69MdblBound.Dd kf) * (kf : ℝ))
      ≤ 182 * (kf : ℝ) := by
    rw [Real.log_mul hDdpos.ne' hkfpos.ne']
    linarith [hlogDd_le, hlogkf_le]
  -- Log of the denominator `2 * 691200 * C1^2 * kf^29`.
  have hdenom_eq : Real.log (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
      = Real.log (2 * 691200 : ℝ) + 2 * Real.log (Sub69MdblBound.C1)
        + 29 * Real.log (kf : ℝ) := by
    have hc1ne : (Sub69MdblBound.C1 : ℝ) ≠ 0 := hC1pos.ne'
    have hkfne : (kf : ℝ) ≠ 0 := hkfpos.ne'
    have h1ne : ((2 * 691200 * (Sub69MdblBound.C1) ^ 2 : ℝ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hc1ne)
    rw [Real.log_mul h1ne (pow_ne_zero 29 hkfne),
      Real.log_mul (by norm_num) (pow_ne_zero 2 hc1ne),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog1382400 : Real.log (2 * 691200 : ℝ) ≤ 21 := by
    have hle : (2 * 691200 : ℝ) ≤ (2 : ℝ) ^ 21 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 * 691200) hle
    rw [Real.log_pow] at h
    push_cast at h
    have hlog2 := log_two_le_one485
    linarith
  have hlogdenom_le : Real.log (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
      ≤ 148 * (kf : ℝ) := by
    have hC1log := Sub69MdblBound.log_C1_le_49
    rw [hdenom_eq]
    linarith [hlog1382400, hC1log, hlogkf_le, hkf1]
  -- `kf^13 / 1024 > 36184 * kf` from `kf ≥ 2^88`.
  have hk12 : (2 : ℝ) ^ 1056 ≤ (kf : ℝ) ^ 12 := by
    calc (2 : ℝ) ^ 1056 = ((2 : ℝ) ^ 88) ^ 12 := by
          rw [← pow_mul]
      _ ≤ (kf : ℝ) ^ 12 := pow_le_pow_left₀ (by positivity) hk88 12
  have h2le : (2 : ℝ) ^ 1046 ≤ (kf : ℝ) ^ 12 / 1024 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
    calc (2 : ℝ) ^ 1046 * 1024 = (2 : ℝ) ^ 1056 := by
          have h1024 : (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
          rw [h1024, ← pow_add]
      _ ≤ (kf : ℝ) ^ 12 := hk12
  have h36184lt : (36184 : ℝ) < (2 : ℝ) ^ 1046 := by
    calc (36184 : ℝ) < 65536 := by norm_num
      _ = (2 : ℝ) ^ 16 := by norm_num
      _ ≤ (2 : ℝ) ^ 1046 :=
          pow_le_pow_right₀ (by norm_num) (show (16 : ℕ) ≤ 1046 by norm_num)
  have h13 : (kf : ℝ) ^ 13 = (kf : ℝ) ^ 12 * (kf : ℝ) := by
    rw [pow_succ]
  have hpow13_gt : 36184 * (kf : ℝ) < (kf : ℝ) ^ 13 / 1024 := by
    calc 36184 * (kf : ℝ) < (2 : ℝ) ^ 1046 * (kf : ℝ) :=
          mul_lt_mul_of_pos_right h36184lt hkfpos
      _ ≤ ((kf : ℝ) ^ 12 / 1024) * (kf : ℝ) :=
          mul_le_mul_of_nonneg_right h2le hkfpos.le
      _ = (kf : ℝ) ^ 13 / 1024 := by rw [h13]; ring
  -- Log of `thr`.
  have hexp_arg_ge : (kf : ℝ) ^ 13 / 1024
      ≤ (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 := by
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (kf : ℝ)) :=
      Real.log_nonneg (by linarith [hkf1])
    have hpow1 : (1 : ℝ) ≤ (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
      one_le_pow₀ (by linarith)
    calc (kf : ℝ) ^ 13 / 1024 = (1 / 1024) * (kf : ℝ) ^ 13 * 1 := by ring
      _ ≤ (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have h198 : 198 * Real.log ((Sub69MdblBound.Dd kf) * (kf : ℝ))
      ≤ 36036 * (kf : ℝ) := by linarith [hlogDdMul]
  have hexp_lt : 198 * Real.log ((Sub69MdblBound.Dd kf) * (kf : ℝ))
        + Real.log (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
      < (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 := by
    calc 198 * Real.log ((Sub69MdblBound.Dd kf) * (kf : ℝ))
          + Real.log (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
        ≤ 36036 * (kf : ℝ) + 148 * (kf : ℝ) := add_le_add h198 hlogdenom_le
      _ = 36184 * (kf : ℝ) := by ring
      _ < (kf : ℝ) ^ 13 / 1024 := hpow13_gt
      _ ≤ (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
          hexp_arg_ge
  -- Exponentiate.
  have e1 : ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198
      = Real.exp (((198 : ℕ) : ℝ)
          * Real.log ((Sub69MdblBound.Dd kf) * (kf : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (mul_pos hDdpos hkfpos)]
  have e2 : (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
      = Real.exp (Real.log (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)) :=
    (Real.exp_log hdenompos).symm
  unfold oneThirteenthThreshold
  rw [e1, e2, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  push_cast
  exact hexp_lt

set_option maxHeartbeats 800000 in
/-- **Produced scale**: `(Dd kf)^198 < |X''|` at every produced tuple.
From `hthrXp` (`thr ≤ 691200 * C1^2 * kf^29 * |Xp|`) and
`|Xp| ≤ 2 * |X''|`, together with `budget_mul_denom_lt_thr485`. -/
theorem budget_lt_cardX''485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198 < (X''.card : ℝ) := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    _hXpne, hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  obtain ⟨_hkpos, _hXY, _h0Y, _h3k, _hYpos, _hno, _hnear, _hdiff, _hdle,
    _hraw, hkbig0⟩ := hdata
  have hkbig : (115200 : ℝ) * (Sub69MdblBound.C1) ^ 2 ≤ (kf : ℝ) := hkbig0
  obtain ⟨hk2, hk88⟩ := two_le_and_two_pow88_of_hkbig485 hkbig
  have hkfpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hC1pos : (0 : ℝ) < Sub69MdblBound.C1 :=
    lt_of_lt_of_le zero_lt_one Sub69MdblBound.C1_ge_one
  have hbudget := budget_mul_denom_lt_thr485 hk2 hkbig hk88
  have hthrXp' : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 * (Xp.card : ℝ) :=
    hthrXp
  have hcoeffpos : (0 : ℝ) < 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 := by
    apply mul_pos _ (pow_pos hkfpos 29)
    apply mul_pos _ (pow_pos hC1pos 2)
    norm_num
  have hdenompos : (0 : ℝ)
      < 2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 := by
    apply mul_pos _ (pow_pos hkfpos 29)
    apply mul_pos _ (pow_pos hC1pos 2)
    norm_num
  have hXp_le2 : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by linarith [hhalf]
  have hthr_le : oneThirteenthThreshold (1 / 1024) kf
      ≤ (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
        * (X''.card : ℝ) := by
    calc oneThirteenthThreshold (1 / 1024) kf
        ≤ (691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29) * (Xp.card : ℝ) :=
          hthrXp'
      _ ≤ (691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
            * (2 * (X''.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXp_le2 hcoeffpos.le
      _ = (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
            * (X''.card : ℝ) := by ring
  have hlt : ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198
        * (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
      < (X''.card : ℝ)
        * (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29) := by
    calc ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198
          * (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
        < oneThirteenthThreshold (1 / 1024) kf := hbudget
      _ ≤ (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29)
            * (X''.card : ℝ) := hthr_le
      _ = (X''.card : ℝ)
            * (2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29) :=
          mul_comm _ _
  exact lt_of_mul_lt_mul_right hlt hdenompos.le

/-- **Required `ell` if the class count fits**: from the covering lower
bound `S ≤ Tc * (2*ell+1)` and a budget class count `2 * Tc ≤ Budget`,
`S ≤ (Budget/2) * (2*ell+1)`.  In particular `ell = 0` forces
`S ≤ Budget/2`. -/
theorem required_ell485 {S Tc ell Budget : ℝ} (hell : 0 ≤ ell)
    (hcover : S ≤ Tc * (2 * ell + 1)) (hclass : Tc * 2 ≤ Budget) :
    S ≤ (Budget / 2) * (2 * ell + 1) := by
  have hTc : Tc ≤ Budget / 2 := by linarith
  exact le_trans hcover
    (mul_le_mul_of_nonneg_right hTc (by linarith))

/-- **The stated containment bounds admit `ell = 0` over budget**:
given `1 ≤ M`, `0 < S`, `Budget/2 < S`, the values `ell = 0`, `Tc = S`
satisfy `#T * (ell+1) ≤ M^5 * S`, `S ≤ #T * (2*ell+1)`,
`2*ell ≤ 34 * M^4 * S`, yet `Budget < 2 * #T`.  Hence none of the
`ell`/`T` bounds in `freiman_containment_unconditional_ratio` implies
a budget class count `#T * 2 ≤ Budget`; a lower bound on `ell` of the
shape `ell + 1 ≥ 2 * M^5 * S / Budget` would be needed. -/
theorem ell_zero_consistent485 {M S Budget : ℝ} (hM : 1 ≤ M) (hS0 : 0 < S)
    (hS : Budget / 2 < S) :
    ∃ (ell : ℕ) (Tc : ℝ),
      Tc * ((ell : ℝ) + 1) ≤ M ^ 5 * S ∧
      S ≤ Tc * (2 * (ell : ℝ) + 1) ∧
      2 * (ell : ℝ) ≤ 34 * M ^ 4 * S ∧
      Budget < Tc * 2 := by
  have hM5 : (1 : ℝ) ≤ M ^ 5 := one_le_pow₀ hM
  have hMnn : (0 : ℝ) ≤ M := le_trans zero_le_one hM
  refine ⟨0, S, ?_, ?_, ?_, by linarith⟩
  · have h := mul_le_mul_of_nonneg_right hM5 hS0.le
    simpa using h
  · simp
  · simp only [Nat.cast_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hMnn 4)) hS0.le

/-- The root clause constrains `ell0` only (`ell ≤ ell0` in the
statement): `ell = 0` is consistent with `ell ≤ ell0` and any root
bound `r ≤ ell0`. -/
theorem ell_zero_consistent_with_root485 {ell0 : ℕ} {r : ℝ}
    (hroot : r ≤ (ell0 : ℝ)) :
    ∃ ell : ℕ, ell ≤ ell0 ∧ ell = 0 ∧ r ≤ (ell0 : ℝ) :=
  ⟨0, Nat.zero_le _, rfl, hroot⟩

/-- **Gap at produced tuples**: the numeric `ell`/`T` conclusions of
containment (§4) are satisfied by `ell = 0`, `#T = #S` with class count
`2 * #T > (Dd kf)^198`.  Discharge of the §3 partition bound from
containment therefore needs an extra `ell` lower bound (or equidensity
input), absent in-tree. -/
theorem containment_bounds_do_not_discharge485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    ∃ (ell : ℕ) (Tc : ℝ),
      Tc * ((ell : ℝ) + 1)
        ≤ (Sub69MdblBound.Mdbl kf) ^ 5 * ((X''.image f).card : ℝ) ∧
      ((X''.image f).card : ℝ) ≤ Tc * (2 * (ell : ℝ) + 1) ∧
      2 * (ell : ℝ)
        ≤ 34 * (Sub69MdblBound.Mdbl kf) ^ 4 * ((X''.image f).card : ℝ) ∧
      ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198 < Tc * 2 := by
  have hk1 : 1 ≤ kf := hprod.1.1
  have hkfpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hprod.2.2.2.2.2.2.2.2.2.2.2.1
      (Set.Subset.refl _)
  have hSpos : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have h := budget_lt_cardX''485 hprod
    have hpos : (0 : ℝ) < ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198 :=
      pow_pos (mul_pos hDdpos hkfpos) 198
    rw [hScard]
    linarith [h, hpos]
  have hSgt : ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198 / 2
      < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198 :=
      pow_pos (mul_pos hDdpos hkfpos) 198
    have h := budget_lt_cardX''485 hprod
    rw [hScard]
    linarith [h, hpos]
  exact ell_zero_consistent485 (Sub69MdblBound.one_le_Mdbl hk1) hSpos hSgt

/-! ## §6. Per-class box equidistribution is unbounded from box data alone -/

theorem pow3257_emod_two485 (i : ℕ) :
    (Sub265YTransferBlocks.pow3257 i) % 2 = 1 := by
  have hodd : Odd (3 ^ i : ℕ) := (by norm_num : Odd (3 : ℕ)).pow
  obtain ⟨k, hk⟩ := hodd
  unfold Sub265YTransferBlocks.pow3257
  rw [hk]
  push_cast
  omega

/-- **Box equidistribution gap**: for every `R` there is `n` with
`R * n < pairCountW485 (Icc 1 (3^(n-1))) (A257 n)` while
`intPairCount (A257 n) (A257 n) = n` (Sub265).  Every pair of powers of
3 has its midpoint in the ambient interval box (same parity `1`), but
only diagonal pairs have a midpoint in `A257 n` itself.  So clause (3)
of `MidpointClassPartition485` cannot follow from box containment
alone, at any density `< 1` of the piece in its box. -/
theorem box_equid_unbounded485 (R : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ R * (n : ℝ)
      < pairCountW485 (Finset.Icc 1 (Sub265YTransferBlocks.pow3257 (n - 1)))
          (Sub265YTransferBlocks.A257 n)
      ∧ Sub252MainTerm.intPairCount (Sub265YTransferBlocks.A257 n)
          (Sub265YTransferBlocks.A257 n) = (n : ℝ) := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
  have hnR : R < (n : ℝ) := lt_of_le_of_lt (le_max_left R 1) hn
  have hn1R : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right R 1) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn1R.le
  have hn0R : (0 : ℝ) < (n : ℝ) := by linarith
  have hmid : ∀ a ∈ Sub265YTransferBlocks.A257 n,
      ∀ b ∈ Sub265YTransferBlocks.A257 n,
      ∃ z ∈ Finset.Icc 1 (Sub265YTransferBlocks.pow3257 (n - 1)), a + b = z + z := by
    intro a ha b hb
    obtain ⟨ia, hia, ria⟩ := Sub265YTransferBlocks.mem_A257.mp ha
    obtain ⟨ib, hib, rib⟩ := Sub265YTransferBlocks.mem_A257.mp hb
    have habnd : ∀ (x : ℤ) (i : ℕ), Sub265YTransferBlocks.pow3257 i = x → i < n →
        1 ≤ x ∧ x ≤ Sub265YTransferBlocks.pow3257 (n - 1) ∧ x % 2 = 1 := by
      intro x i hi hin
      have hxi : x = Sub265YTransferBlocks.pow3257 i := hi.symm
      refine ⟨?_, ?_, ?_⟩
      · rw [hxi]
        unfold Sub265YTransferBlocks.pow3257
        have hpos : 0 < 3 ^ i := by positivity
        have hcast : (0 : ℤ) < ((3 ^ i : ℕ) : ℤ) := by exact_mod_cast hpos
        omega
      · rw [hxi]
        unfold Sub265YTransferBlocks.pow3257
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ n - 1)
      · rw [hxi]
        exact pow3257_emod_two485 i
    obtain ⟨ha1, hahi, hapar⟩ := habnd a ia ria hia
    obtain ⟨hb1, hbhi, hbpar⟩ := habnd b ib rib hib
    obtain ⟨z, hzsum, hzlo, hzhi⟩ :=
      Sub268UniformParity.exists_midpoint_mem_Icc258 ⟨ha1, hahi⟩ ⟨hb1, hbhi⟩
        (by rw [hapar, hbpar])
    exact ⟨z, Finset.mem_Icc.mpr ⟨hzlo, hzhi⟩, hzsum⟩
  have hsq := card_sq_le_pairCountW485_of_all_mid hmid
  rw [Sub265YTransferBlocks.card_A257] at hsq
  have hRn : R * (n : ℝ) < (n : ℝ) ^ 2 := by
    calc R * (n : ℝ) < (n : ℝ) * (n : ℝ) :=
          mul_lt_mul_of_pos_right hnR hn0R
      _ = (n : ℝ) ^ 2 := by ring
  exact ⟨n, hn1, lt_of_lt_of_le hRn hsq, Sub265YTransferBlocks.intPairCount_A257 n⟩

/-! ## §7. Composition with Sub497: partition at budget ⇒ `WeightedAt` -/

/-- **Eventual conditional `WeightedAt`** (Sub497 form): for all large
`kf`, a budget midpoint-class partition (`#C * R ≤ (Dd kf)^198`) at
every produced tuple implies `WeightedAt kf`, via §3
(`YTransfer253` at `(Dd kf)^198`) and Sub497
`exists_kf0_weightedAt484`. -/
theorem exists_kf0_weightedAt_of_partition485 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      (∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
          X Y Y0 Xp X'' d f →
        ∃ (cls : ℤ → ℕ) (C : Finset ℕ) (Box : ℕ → Finset ℤ) (R : ℝ),
          0 ≤ R ∧ MidpointClassPartition485 X'' cls C Box R
            ∧ (C.card : ℝ) * R ≤ (Sub69MdblBound.Dd kf) ^ 198) →
      Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨kf0, hk0⟩ := Sub497Hno.exists_kf0_weightedAt484
  refine ⟨kf0, fun kf hkf hpart => hk0 kf hkf ?_⟩
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨cls, C, Box, R, hR, hp, hb⟩ := hpart hprod
  exact YTransfer_budget_of_midpointClassPartition485 hR hp hb

#print axioms Erdos787Analytic.Sub501Ytransfer.uniform_of_midpointClassPartition485
#print axioms Erdos787Analytic.Sub501Ytransfer.YTransfer_budget_of_midpointClassPartition485
#print axioms Erdos787Analytic.Sub501Ytransfer.containment_produced485
#print axioms Erdos787Analytic.Sub501Ytransfer.budget_lt_cardX''485
#print axioms Erdos787Analytic.Sub501Ytransfer.containment_bounds_do_not_discharge485
#print axioms Erdos787Analytic.Sub501Ytransfer.box_equid_unbounded485
#print axioms Erdos787Analytic.Sub501Ytransfer.exists_kf0_weightedAt_of_partition485

end Erdos787Analytic.Sub501Ytransfer
