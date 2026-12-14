import Erdos787Analytic.Sub367Eta
import Erdos787Analytic.Sub294Km810
import Erdos787Analytic.Sub320M1a
import Erdos787Analytic.Sub316B3
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub298CrootSisask
import Erdos787Analytic.Sub330M1aResid
import Erdos787Analytic.Sub344EtaFit
import Erdos787Analytic.Sub321M45
import Erdos787Analytic.Sub299Ss51

/-!
# Sub279: rank-cap obstruction — audit of (i)/(ii)/(iii), local route formalised

Scratch only: `C:\Temp\opencode\sub279_rankcap.lean` (+ report
`C:\Temp\opencode\sub279_rankcap.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify with `lake env lean C:\Temp\opencode\sub279_rankcap.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub372RankCap`.

## Verdict

* **(i) Stronger rank restriction for actual outputs: not entailed.**
  One Lem 8.5 application (Sub292 `exists_km85_budget_fixed263`,
  Sub298 `exists_km85_of_ss51_output264`) adds `4·D263` to the rank,
  with `D263 = 2·Css·(Dpar+2)^4 + 4log2` at the repaired `^4` budget
  (Sub344 T6/T8; the old Sub312 `rankBudget267` `^6` form would give
  `Θ(d0^12)` — that was the assignment's `Θ(d0^12)` confusion; the
  `^4` repair already in tree reduces it to `Θ(d0^8)`). At repaired
  choices `Dpar = Θ(d0^2)` (Sub344 T3), so one step can add
  `Θ(d0^8)`: `r' ≤ r + 4·D263` with `4·D263+1 ≤ K63·(d0+2)^8`
  (Sub312/Sub344 `rank_allowance274`). Sub367 `eta_fit_rank_cap`
  (scaled sides, `b=11`) forces `11·r' ≤ Dpar+4`, i.e.
  `r' ≤ 48·(d0+2)^2`. The exported bounds are consistent with
  `r'` far above this cap (`rank_cap_not_entailed279` below:
  `d0=2, Dpar=2, r'=256` satisfies the `^4` budget and the rank
  allowance but `11·256 > 2+4`). Sub294 `rank_bound_c8_810` is the
  `O(d^9)` terminal form (`n=O(d)` steps of `O(d^8)`), consistent.
  No in-tree/paper input excludes Chang-spectrum saturation
  (`|Δ| = Θ(D263)` worst case), so (i) would need genuinely new
  input; the paper never needs it because it never uses the global
  ratio `|Y|/|-F|`.

* **(ii) High-rank termination by diagonal count: estimate fails.**
  Diagonal triples give `midCount ≥ |A|`. Terminal threshold
  (Sub294 `TerminalCfg810`, second disjunct) needs
  `r^{-(Cprog·r)}·μ·|A|^2 ≤ midCount`; the diagonal bound suffices
  only if `|A| ≤ r^{Cprog·r}/μ` — at fixed rank and density this
  fails for `|G|` large (`|G| = ∏ N_i`, one side `p → ∞`
  `diag_insufficient279`, `diag_not_terminal_at_large_prime279`).
  Conversely it does suffice when `|G| ≤ 2^{E-d0}`
  (`diag_sufficient279`), i.e. only for bounded group size, which
  the iteration does not provide (`|G|` is arbitrary at fixed
  `d0, r'`). Any other high-rank termination goes through the
  density increment itself — i.e. through stage 3 — circular.

* **(iii) Local sampling (paper Lemma 8.5): the winning route —
  with two corrections to the assignment sketch.**
  The paper (KM Lemma 8.5 + elaboration, §8) replaces `f` by
  `f·1_{X+Y+B}`: only values `f(z)`, `z ∈ X+Y+B`, matter, because
  `0 ∈ B` and the pairing only probes `x+y+b`, `x∈X, y∈Y, b∈B'⊆B`.
  Corrections vs. the sketch: (a) the window is `X+Y+B_η`
  (`B_η` the small stage-3 Bohr set), **not** a `Bδ`-translate —
  a `Bδ` window does not contain the arguments `x+y+b` nor the
  final translate `P' ⊆ B'+X+Y`; (b) the SS triple is in paper
  order `(A,M,L) = (Y, X, -(F∩(X+Y+B_η)))`, so
  `η_loc = |X|/|L_loc| ≥ |X|/|X+Y+B_η| ≥ 2^{-s}` with
  `|X+Y+B_η| ≤ 2^s|X|` — not `|Y|/|F_loc| ≥ |Y|/|Bδ|`.
  With regular-dilate growth `|X+Y+B_η| ≤ 2^{aB}|C|` and stage-2
  `|C| ≤ 2^{2dk'+1}|X|`, `s ≤ 2dk'+1+aB`, `aB ≤ 2` (two dilate
  steps of factor `≤2`; paper: `|B_{1+δ+δ²}| ≤ 2|B|`,
  `aB` explicit hypothesis here), so
  `Dpar279 := ⌈2dk'+1⌉₊ + aB` fits the Sub344 `^4` budget
  (`Dpar279_pow4_le279`). Pairing locality is **exact**
  (`inner_subInd_eq_locFunc279`): for `b ∈ B`,
  `⟨X*Y, subInd(·+b)⟩ = ⟨X*Y, (subInd·1_{X+Y+B})(·+b)⟩` since
  `supp(X⋆Y) ⊆ X+Y`. The Sub320 bridge then goes through verbatim
  at `L_loc` (`abs_inner_subInd_shift_sub_le_loc279`,
  `stage3_translate_loc279`): only the values at `0, -b` of the
  triple are used, and there local = global **exactly**, no error
  term. Assembly: `local279`.
  Explicit hypotheses retained (not hidden): dilate growth
  `hWcard`, `hYgrow` (the paper's `|B_{1+δ+δ²}|≤2|B|`,
  `|B_{δ+δ²}|≤2|Bδ|` regularity steps, `aB≤2`); 
  `hFloc` (`F∩(X+Y+B_η)` nonempty); `hXleL` (`|X|≤|L_loc|`, i.e.
  `η_loc≤1` for Sub317 `ss51_unconditional268` — the paper uses
  `η:=2^{-s}` as a lower-bound parameter, an SS16 monotonicity
  form not in tree; when `|L_loc|<|X|` a filler-grafting or
  monotonicity variant is still needed); stage-1 identities
  `hCcard`; progression supply `hPof`. Sibling
  `sub279_stage2preserved.lean` does not exist at audit time, so
  `Stage2Pair269` (Sub321) is taken as hypothesis directly.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44 Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub292Km85Dyadic Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub320M1a Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub317Sampling Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub330M1aResid Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub321M45 Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub291Km89Stage

namespace Erdos787Analytic.Sub372RankCap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Local objects: window `X+Y+B`, local sublevel, local third set -/

/-- Pair sum `X + Y` as a finset. -/
noncomputable def pairSum279 (X Y : Finset G) : Finset G :=
  (X ×ˢ Y).image (fun p => p.1 + p.2)

/-- The paper Lemma 8.5 window `X + Y + B`. -/
noncomputable def locWindow279 (X Y B : Finset G) : Finset G :=
  (pairSum279 X Y ×ˢ B).image (fun p => p.1 + p.2)

/-- Local piece of the sublevel set: `F ∩ W`. -/
noncomputable def locFloc279 (A2 : Finset G) (εs : ℝ) (W : Finset G) :
    Finset G :=
  sublevelFinset269 A2 εs ∩ W

/-- Local third set `L_loc = -(F ∩ W)` (image under negation). -/
noncomputable def locL279 (A2 : Finset G) (εs : ℝ) (W : Finset G) :
    Finset G :=
  (locFloc279 A2 εs W).image (fun x => -x)

/-- Localised sublevel indicator `f_loc = subInd · 1_W`. -/
noncomputable def locFunc279 (A2 : Finset G) (εs : ℝ) (W : Finset G) :
    G → ℝ :=
  fun x => subInd262 A2 εs x * indR269 W x

theorem mem_pairSum279 {X Y : Finset G} {z : G} :
    z ∈ pairSum279 X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x + y = z := by
  constructor
  · intro hz
    obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact ⟨p.1, hx, p.2, hy, hpz⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

theorem add_mem_locWindow279 {X Y B : Finset G} {x y b : G}
    (hx : x ∈ X) (hy : y ∈ Y) (hb : b ∈ B) :
    x + y + b ∈ locWindow279 X Y B := by
  apply Finset.mem_image.mpr ⟨(x + y, b), Finset.mem_product.mpr ⟨?_, hb⟩, rfl⟩
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

theorem card_locL279 (A2 : Finset G) (εs : ℝ) (W : Finset G) :
    (locL279 A2 εs W).card = (locFloc279 A2 εs W).card := by
  unfold locL279
  apply Finset.card_image_of_injective
  intro a b hab
  have h := congrArg Neg.neg hab
  simpa using h

theorem mem_locL279 {A2 W : Finset G} {εs : ℝ} {z : G} :
    z ∈ locL279 A2 εs W ↔ -z ∈ locFloc279 A2 εs W := by
  constructor
  · intro hz
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
    have h2 : w = -z := by
      have h := congrArg Neg.neg hwz
      simpa using h
    rw [← h2]
    exact hw
  · intro hz
    exact Finset.mem_image.mpr ⟨-z, hz, by simp⟩

/-! ## §1. Pairing locality (exact): support of `X⋆Y` inside the window -/

/-- Support lemma: outside `X+Y` the density-pair convolution vanishes. -/
theorem conv_dens_apply_eq_zero_of_not_mem279 {X Y : Finset G} {x : G}
    (hx : x ∉ pairSum279 X Y) :
    convR260 (densR259 X) (densR259 Y) x = 0 := by
  rw [convR260_dens_pair_eq269]
  have hsum : ∀ y ∈ (Finset.univ : Finset G),
      indR269 X y * indR269 Y (x - y) = 0 := by
    intro y _
    by_cases hyX : y ∈ X
    · have hyY : x - y ∉ Y := by
        intro hyY
        apply hx
        rw [mem_pairSum279]
        exact ⟨y, hyX, x - y, hyY, by abel⟩
      rw [indR269_apply_not_mem hyY, mul_zero]
    · rw [indR269_apply_not_mem hyX, zero_mul]
  unfold convR260 expectReal259
  rw [Finset.sum_eq_zero hsum, mul_zero, mul_zero]

/-- **Exact pairing locality**: for `b ∈ B`,
`⟨X*Y, subInd(·+b)⟩ = ⟨X*Y, (subInd·1_{X+Y+B})(·+b)⟩`.
No error term: on `supp(X⋆Y) ⊆ X+Y`, `x+b ∈ X+Y+B` where the two
functions agree. -/
theorem inner_subInd_eq_locFunc279 {X Y B A2 : Finset G} {εs : ℝ} {b : G}
    (hb : b ∈ B) :
    innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => subInd262 A2 εs (x + b))
      = innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => locFunc279 A2 εs (locWindow279 X Y B) (x + b)) := by
  unfold innerExp259 expectReal259
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  show convR260 (densR259 X) (densR259 Y) x * subInd262 A2 εs (x + b)
      = convR260 (densR259 X) (densR259 Y) x
        * locFunc279 A2 εs (locWindow279 X Y B) (x + b)
  by_cases hx : x ∈ pairSum279 X Y
  · have hxb : x + b ∈ locWindow279 X Y B := by
      obtain ⟨u, hu, v, hv, huv⟩ := mem_pairSum279.mp hx
      have heq : x + b = u + v + b := by rw [← huv]
      rw [heq]
      exact add_mem_locWindow279 hu hv hb
    have hloc : locFunc279 A2 εs (locWindow279 X Y B) (x + b)
        = subInd262 A2 εs (x + b) := by
      show subInd262 A2 εs (x + b) * indR269 (locWindow279 X Y B) (x + b)
          = subInd262 A2 εs (x + b)
      rw [indR269_apply_mem hxb, mul_one]
    rw [hloc]
  · rw [conv_dens_apply_eq_zero_of_not_mem279 hx]
    simp

/-! ## §2. Local triple identity and the Sub320 bridge at `L_loc` -/

/-- `f_loc ∘ neg = 1_{-(F∩W)}`: the local third indicator. -/
theorem locFunc279_neg_eq_indR279 (A2 : Finset G) (εs : ℝ) (W : Finset G) :
    (fun z => locFunc279 A2 εs W (-z)) = indR269 (locL279 A2 εs W) := by
  funext z
  by_cases hF : -z ∈ sublevelFinset269 A2 εs <;> by_cases hW : -z ∈ W
  · have hzL : z ∈ locL279 A2 εs W :=
      mem_locL279.mpr (Finset.mem_inter.mpr ⟨hF, hW⟩)
    have hsub : subInd262 A2 εs (-z) = 1 := by
      rw [subInd262_eq_indR269_sublevel]
      exact indR269_apply_mem hF
    unfold locFunc279
    rw [hsub, indR269_apply_mem hW, indR269_apply_mem hzL]
    simp
  · have hzL : z ∉ locL279 A2 εs W :=
      fun hz => hW (Finset.mem_inter.mp (mem_locL279.mp hz)).2
    have hsub : subInd262 A2 εs (-z) = 1 := by
      rw [subInd262_eq_indR269_sublevel]
      exact indR269_apply_mem hF
    unfold locFunc279
    rw [hsub, indR269_apply_not_mem hW, indR269_apply_not_mem hzL]
    simp
  · have hzL : z ∉ locL279 A2 εs W :=
      fun hz => hF (Finset.mem_inter.mp (mem_locL279.mp hz)).1
    have hsub : subInd262 A2 εs (-z) = 0 := by
      rw [subInd262_eq_indR269_sublevel]
      exact indR269_apply_not_mem hF
    unfold locFunc279
    rw [hsub, indR269_apply_not_mem hzL]
    simp
  · have hzL : z ∉ locL279 A2 εs W :=
      fun hz => hF (Finset.mem_inter.mp (mem_locL279.mp hz)).1
    have hsub : subInd262 A2 εs (-z) = 0 := by
      rw [subInd262_eq_indR269_sublevel]
      exact indR269_apply_not_mem hF
    unfold locFunc279
    rw [hsub, indR269_apply_not_mem hzL]
    simp

/-- Local triple identity (Sub320 `inner_dens_conv_eq_smul_triple269`
at `f_loc`). -/
theorem inner_locFunc_eq_smul_triple279 {X Y A2 : Finset G} {εs : ℝ}
    (W : Finset G) (b : G) :
    innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => locFunc279 A2 εs W (x + b))
      = (((Fintype.card G : ℝ) / (X.card : ℝ))
          * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
        * convR260 (convR260 (indR269 X) (indR269 Y))
            (indR269 (locL279 A2 εs W)) (-b) := by
  rw [inner_dens_conv_eq_smul_triple269, locFunc279_neg_eq_indR279 A2 εs W]

/-- **Local pairing bridge** (Sub320 `abs_inner_subInd_shift_sub_le269`
at `L_loc`): local h85 invariance on `B' ⊆ B` implies
`|⟨X*Y, subInd(·+b)⟩ - ⟨X*Y, subInd⟩| ≤ 4ε85` for `b ∈ B'`.
Only triple values at `0, -b` are used; there local = global
exactly by `inner_subInd_eq_locFunc279` (needs `0 ∈ B`, `b ∈ B`). -/
theorem abs_inner_subInd_shift_sub_le_loc279
    {X Y B' B A2 : Finset G} {εs ε85 : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (h0B : (0 : G) ∈ B) (hBsub : B' ⊆ B)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs (locWindow279 X Y B))) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs (locWindow279 X Y B))) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))))
    {b : G} (hb : b ∈ B') :
    |innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => subInd262 A2 εs (x + b))
      - innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A2 εs)| ≤ 4 * ε85 := by
  classical
  have hbB : b ∈ B := hBsub hb
  have hidb := inner_locFunc_eq_smul_triple279 (X := X) (Y := Y) (A2 := A2)
    (εs := εs) (locWindow279 X Y B) b
  have hid0 := inner_locFunc_eq_smul_triple279 (X := X) (Y := Y) (A2 := A2)
    (εs := εs) (locWindow279 X Y B) (0 : G)
  simp only [neg_zero, add_zero] at hid0
  have hh := hinv b hb (-b)
  simp only [neg_add_cancel] at hh
  rw [norm_sub_rev] at hh
  have hnormeq :
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs (locWindow279 X Y B))) (-b)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs (locWindow279 X Y B))) 0‖
      = |convR260 (convR260 (indR269 X) (indR269 Y))
          (indR269 (locL279 A2 εs (locWindow279 X Y B))) (-b)
        - convR260 (convR260 (indR269 X) (indR269 Y))
          (indR269 (locL279 A2 εs (locWindow279 X Y B))) 0| := by
    rw [triple269_cast, triple269_cast, ← Complex.ofReal_sub]
    exact norm_ofReal269 _
  rw [hnormeq] at hh
  have hSnn := smul_scalar_nonneg269 X Y
  have hcancel := smul_scalar_mul_h85_rhs269 hX hY ε85
  have hloc : |innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => locFunc279 A2 εs (locWindow279 X Y B) (x + b))
      - innerExp259 (convR260 (densR259 X) (densR259 Y))
        (locFunc279 A2 εs (locWindow279 X Y B))| ≤ 4 * ε85 := by
    calc |innerExp259 (convR260 (densR259 X) (densR259 Y))
            (fun x => locFunc279 A2 εs (locWindow279 X Y B) (x + b))
          - innerExp259 (convR260 (densR259 X) (densR259 Y))
            (locFunc279 A2 εs (locWindow279 X Y B))|
        = (((Fintype.card G : ℝ) / (X.card : ℝ))
            * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
          * |convR260 (convR260 (indR269 X) (indR269 Y))
              (indR269 (locL279 A2 εs (locWindow279 X Y B))) (-b)
            - convR260 (convR260 (indR269 X) (indR269 Y))
              (indR269 (locL279 A2 εs (locWindow279 X Y B))) 0| := by
          rw [hidb, hid0, ← mul_sub, abs_mul, abs_of_nonneg hSnn]
      _ ≤ (((Fintype.card G : ℝ) / (X.card : ℝ))
            * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
          * (4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
              * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) :=
          mul_le_mul_of_nonneg_left hh hSnn
      _ = 4 * ε85 := hcancel
  have hAb := inner_subInd_eq_locFunc279 (X := X) (Y := Y) (B := B)
    (A2 := A2) (εs := εs) hbB
  have hA0 : innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A2 εs)
      = innerExp259 (convR260 (densR259 X) (densR259 Y))
        (locFunc279 A2 εs (locWindow279 X Y B)) := by
    have h := inner_subInd_eq_locFunc279 (X := X) (Y := Y) (B := B)
      (A2 := A2) (εs := εs) (b := (0 : G)) h0B
    simpa using h
  rw [hAb, hA0]
  exact hloc

/-- **Local stage-3 translate package**: local h85 invariance +
trigger ⟹ translate `P'` with `⟨densP', subInd⟩ ≤ δ0 + 4ε85`
(Sub320 `stage3_translate_of_h85_16` shape, at `L_loc`). -/
theorem stage3_translate_loc279 {P X Y B' B A2 : Finset G} {εs δ0 ε85 : ℝ}
    (hP : P.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hPsub : P ⊆ B')
    (hBsub : B' ⊆ B) (h0B : (0 : G) ∈ B)
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 εs) ≤ δ0)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs (locWindow279 X Y B))) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs (locWindow279 X Y B))) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) :
    ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ innerExp259 (densR259 P') (subInd262 A2 εs) ≤ δ0 + 4 * ε85 := by
  classical
  have hpair : ∀ t ∈ B',
      innerExp259 (convR260 (densR259 X) (densR259 Y))
          (fun x => subInd262 A2 εs (x + t))
        ≤ innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 εs) + 4 * ε85 := by
    intro t ht
    have h := abs_inner_subInd_shift_sub_le_loc279 hX hY h0B hBsub hinv ht
    have h2 := (abs_le.mp h).2
    linarith
  have htriple := Sub316B3.triple_le_of_pairing_inv268 hP hPsub hpair
  have hle : innerExp259
        (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y))
        (subInd262 A2 εs) ≤ δ0 + 4 * ε85 := by linarith [htriple, htrig]
  obtain ⟨t, ht⟩ := Sub316B3.exists_translate_inner_le268 hP hX hY hle
  exact ⟨P.image (fun p => p + t), t, rfl, hP.image _, ht⟩

/-- Triple-convolution swap `(X,Y,L) = (Y,X,L)` (paper order to
bridge order), via the real cast and `convR260_comm263`. -/
theorem convExp_triple_swap279 {X Y L : Finset G} (z : G) :
    convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 L) z
      = convExp (convExp (indFun263 Y) (indFun263 X)) (indFun263 L) z := by
  rw [triple269_cast, triple269_cast]
  congr 1
  have hfun : convR260 (indR269 X) (indR269 Y)
      = convR260 (indR269 Y) (indR269 X) :=
    funext fun x => convR260_comm263 _ _ x
  rw [hfun]

/-! ## §3. Local η-fit and the `Dpar279` budget -/

/-- **Local η lower bound**: `|L_loc| ≤ |X+Y+B| ≤ 2^{sn}|X|` gives
`2^{-sn} ≤ |X|/|L_loc|` — no global `|-F|`, no rank. -/
theorem eta_loc_ge279 {X Y B A2 : Finset G} {εs : ℝ} {sn : ℕ}
    (hX : X.Nonempty)
    (hFloc : (locFloc279 A2 εs (locWindow279 X Y B)).Nonempty)
    (hW : ((locWindow279 X Y B).card : ℝ) ≤ (2 : ℝ) ^ sn * (X.card : ℝ)) :
    (1 : ℝ) / (2 : ℝ) ^ sn
      ≤ (X.card : ℝ)
        / ((locL279 A2 εs (locWindow279 X Y B)).card : ℝ) := by
  have hle : ((locFloc279 A2 εs (locWindow279 X Y B)).card : ℝ)
      ≤ ((locWindow279 X Y B).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ sn := by positivity
  have hFlocpos : (0 : ℝ)
      < ((locFloc279 A2 εs (locWindow279 X Y B)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFloc
  rw [card_locL279, le_div_iff₀ hFlocpos]
  calc (1 : ℝ) / (2 : ℝ) ^ sn
        * ((locFloc279 A2 εs (locWindow279 X Y B)).card : ℝ)
      = ((locFloc279 A2 εs (locWindow279 X Y B)).card : ℝ) / (2 : ℝ) ^ sn := by
        ring
    _ ≤ (X.card : ℝ) := by
        rw [div_le_iff₀ h2pos, mul_comm]
        exact le_trans hle hW

/-- Stage-2 ratio + dilate growth ⟹ `|W| ≤ 2^{⌈2dk'+1⌉₊+aB}·|U|`
(paper: `|X+Y+B_η| ≤ 2|B| ≤ 2^{O(dk)}|X|`; `aB` = dilate-growth
exponent, hypothesis). -/
theorem card_le_pow_mul_of_stage2_279 {W C U : Finset G} {d : ℝ} {k' : ℕ}
    {aB : ℕ}
    (hW : (W.card : ℝ) ≤ (2 : ℝ) ^ aB * (C.card : ℝ))
    (hratio : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      ≤ (U.card : ℝ) / (C.card : ℝ))
    (hCpos : (0 : ℝ) < (C.card : ℝ)) :
    (W.card : ℝ)
      ≤ (2 : ℝ) ^ (Nat.ceil (2 * d * (k' : ℝ) + 1) + aB) * (U.card : ℝ) := by
  rw [stage2_q267] at hratio
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1)) * (C.card : ℝ)
      ≤ (U.card : ℝ) := (le_div_iff₀ hCpos).mp hratio
  have hBA : (2 : ℝ) ^ (2 * d * (k' : ℝ) + 1)
      * (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1)) = 1 := by
    calc (2 : ℝ) ^ (2 * d * (k' : ℝ) + 1)
          * (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1))
        = (2 : ℝ) ^ ((2 * d * (k' : ℝ) + 1)
            + (-(2 * d * (k' : ℝ) + 1))) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = 1 := by rw [add_neg_cancel]; exact Real.rpow_zero 2
  have hC_le : (C.card : ℝ)
      ≤ (2 : ℝ) ^ (2 * d * (k' : ℝ) + 1) * (U.card : ℝ) := by
    have hBnn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * d * (k' : ℝ) + 1) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have hmul := mul_le_mul_of_nonneg_left h1 hBnn
    rwa [← mul_assoc, hBA, one_mul] at hmul
  have hceil : (2 : ℝ) ^ (2 * d * (k' : ℝ) + 1)
      ≤ (2 : ℝ) ^ (Nat.ceil (2 * d * (k' : ℝ) + 1)) := by
    have hexp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_ceil (2 * d * (k' : ℝ) + 1))
    rwa [Real.rpow_natCast] at hexp
  calc (W.card : ℝ) ≤ (2 : ℝ) ^ aB * (C.card : ℝ) := hW
    _ ≤ (2 : ℝ) ^ aB * ((2 : ℝ) ^ (2 * d * (k' : ℝ) + 1) * (U.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hC_le (pow_nonneg (by norm_num) _)
    _ ≤ (2 : ℝ) ^ aB
        * ((2 : ℝ) ^ (Nat.ceil (2 * d * (k' : ℝ) + 1)) * (U.card : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _))
          (pow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (Nat.ceil (2 * d * (k' : ℝ) + 1) + aB) * (U.card : ℝ) := by
        rw [pow_add]; ring

/-- **`Dpar279` budget**: `Dpar279 := ⌈2dk3+1⌉₊ + aB` with `aB ≤ 2`
satisfies `(Dpar279+2)^4 ≤ 525^4·(d0+2)^8` at the Sub344 T3 repaired
choices (same `525`: slack `524X²+4 ≤ 525X²` since `X² ≥ 4`). -/
theorem Dpar279_pow4_le279 {d0 d : ℝ} {k_in k2 k3 aB : ℕ}
    (hd0 : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hk2 : (k2 : ℝ) ≤ 22 * (k_in : ℝ))
    (hk3 : k3 ≤ max k2 257) (haB : aB ≤ 2) :
    (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hX2 : (4 : ℝ) ≤ X ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hX 2
    norm_num at h
    exact h
  have hceilX : ((Nat.ceil (d0 + 1) : ℕ) : ℝ) ≤ X := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ d0 + 1 by linarith)
    linarith [h]
  have hkincast : (k_in : ℝ) = 4 * (((Nat.ceil (d0 + 1) : ℕ) : ℝ) + 1) := by
    simp only [hkin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hkinR : (k_in : ℝ) ≤ 6 * X := by linarith [hkincast, hceilX, hX]
  have hk2R : (k2 : ℝ) ≤ 132 * X := by linarith [hk2, hkinR]
  have hk3R : (k3 : ℝ) ≤ 261 * X := by
    have h1 : (k3 : ℝ) ≤ (((max k2 257 : ℕ)) : ℝ) := by exact_mod_cast hk3
    push_cast at h1
    refine le_trans h1 (max_le_iff.mpr ⟨by linarith [hk2R, hX], by linarith [hX]⟩)
  have hdk : 2 * d * (k3 : ℝ) ≤ 522 * X ^ 2 := by
    have h2d : 2 * d ≤ 2 * X := by linarith [hdle, hXdef]
    have hmul := mul_le_mul h2d hk3R (Nat.cast_nonneg k3)
      (by linarith [hX] : (0 : ℝ) ≤ 2 * X)
    have heq : (2 * X) * (261 * X) = 522 * X ^ 2 := by ring
    linarith [hmul, heq.le]
  have hDp : ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℕ) : ℝ) ≤ 524 * X ^ 2 := by
    have hnn : (0 : ℝ) ≤ 2 * d * (k3 : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ 2 * d * (k3 : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg k3)
      linarith
    have h := Nat.ceil_lt_add_one hnn
    linarith [h, hdk, hX2]
  have haBR : (aB : ℝ) ≤ 2 := by exact_mod_cast haB
  have hcast : (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ)) : ℝ)
      = ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℕ) : ℝ) + (aB : ℝ) := by
    push_cast
    ring
  have hDp2 : (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ)) + 2
      ≤ 525 * X ^ 2 := by linarith [hDp, haBR, hX2, hcast]
  calc ((((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ)) + 2) ^ 4
      ≤ (525 * X ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hDp2 4
    _ = (525 : ℝ) ^ 4 * X ^ 8 := by ring

/-! ## §4. Ss51 at the local triple (paper order) -/

/-- **Ss51 at `(Y, X, L_loc)`**, `ε = 1/512`, via Sub317
`ss51_unconditional268`: modulo doubling of `Y` against
`bohrSet Γ ρη` (`≤ 2^{Dpar}·|Y|`, from §3) and `η_loc ≤ 1`
(`hXleL`, explicit — see header). `Dexp` bound by Sub344 T6
`dexp_bound274` (`^4` form) at `η = η_loc`. -/
theorem ss51_loc279 {Γ : Finset (AddChar G ℂ)} {ρη : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ}
    (hρη : 0 ≤ ρη) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hFloc : (locFloc279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet Γ ρη))).Nonempty)
    (hXleL : (X.card : ℝ)
      ≤ ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ))
    (hW : ((locWindow279 X Y (bohrSet Γ ρη)).card : ℝ)
      ≤ (2 : ℝ) ^ Dpar * (X.card : ℝ))
    (hKexists : ∃ K : ℝ, 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar
      ∧ ((sumset265 Y (bohrSet Γ ρη)).card : ℝ) ≤ K * (Y.card : ℝ)) :
    ∃ (Dexp K : ℝ),
      Ss51Output264 (Γ₀ := Γ) (ρ := ρη) (A := Y) (M := X)
        (L := locL279 A2 (1 / 16) (locWindow279 X Y (bohrSet Γ ρη)))
        (Dpar + 10) (1 / 512) Dexp
      ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar
      ∧ (1 : ℝ) / (2 : ℝ) ^ Dpar
        ≤ (X.card : ℝ)
          / ((locL279 A2 (1 / 16)
            (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ)
      ∧ Dexp ≤ Css271 * ((Dpar : ℝ) + 2) ^ 4 := by
  classical
  obtain ⟨K, hK1, hKle, hdbl⟩ := hKexists
  have hLne : (locL279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet Γ ρη))).Nonempty :=
    hFloc.image _
  have hLpos : (0 : ℝ) < ((locL279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hηfit := eta_loc_ge279 hX hFloc hW
  have hηpos : (0 : ℝ) < (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ) :=
    div_pos hXpos hLpos
  have hη1 : (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ) ≤ 1 :=
    (div_le_one hLpos).mpr hXleL
  have hSS := ss51_unconditional268 (Γ₀ := Γ) (ρ := ρη) (A := Y) (M := X)
    (L := locL279 A2 (1 / 16) (locWindow279 X Y (bohrSet Γ ρη)))
    (ε := 1 / 512) (K := K)
    (η := (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ))
    (p := 3 * Real.log (2 / ((X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ))))
    hρη (by norm_num) (by norm_num) hX hLne rfl rfl hXleL hK1 hdbl
    (kk := Dpar + 10)
  have hDexp := dexp_bound274 (Dpar := Dpar)
    (η := (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ ρη))).card : ℝ)) (K := K)
    hηpos hη1 hηfit hK1 hKle
  exact ⟨_, K, hSS, hK1, hKle, hηfit, hDexp⟩

/-! ## §5. Main local stage-3 theorem -/

/-- **`local279`**: at a stage-2 pair (Sub321 `Stage2Pair269` at
`ε0 = 1/4`), with the stage-1 identities and dilate-growth bounds
as explicit hypotheses (`hCcard`, `hWcard`, `hYgrow`, `aB ≤ 2`),
the local Lemma 8.5 route (Ss51 at `(Y,X,L_loc)` + Sub298 h85 +
§2 bridge) produces `Δ, ρ'`, a progression `P ⊆ B'` and a
translate `P'` with `⟨densP', subInd262 A2 (1/16)⟩ ≤ 1/64`, the
rank allowance `(Γ∪Δ).card ≤ Γ.card + K63·(d0+2)^8`, and the local
η-fit `2^{-Dpar279} ≤ |X|/|L_loc|` at
`Dpar279 = ⌈2dk3+1⌉₊ + aB` — **no rank condition on `Γ`**.
Remaining explicit inputs: `hFloc`, `hXleL` (see header), and
`hPof` (Prop-7.7 progression supply, as in Sub330 `m1a_closed271`). -/
theorem local279 {A2 Bδ C X Y : Finset G} {Γ : Finset (AddChar G ℂ)}
    {rho1 rhoEta d d0 : ℝ} {k_in k2 k3 aB : ℕ} {K63n : ℕ}
    (hpair : Stage2Pair269 A2 (1 / 4) Bδ C X Y d k3)
    (hd0nn : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hk2 : (k2 : ℝ) ≤ 22 * (k_in : ℝ))
    (hk3le : k3 ≤ max k2 257) (haB : aB ≤ 2)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ))
    (hρpos : 0 < rhoEta) (hρ2 : rhoEta ≤ 2) (hreg : IsRegularBohr Γ rhoEta)
    (hΓpos : 0 < (Γ.card : ℝ))
    (hCcard : (C.card : ℝ) = ((bohrSet Γ rho1).card : ℝ))
    (hWcard : ((locWindow279 X Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ aB * (C.card : ℝ))
    (hYgrow : ((sumset265 Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ aB * (Bδ.card : ℝ))
    (hFloc : (locFloc279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet Γ rhoEta))).Nonempty)
    (hXleL : (X.card : ℝ)
      ≤ ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ rhoEta))).card : ℝ))
    (hPof : ∀ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ), 0 < ρ' → ρ' ≤ rhoEta →
      IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ P : Finset G, P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ) (P P' : Finset G) (t : G),
      0 < ρ' ∧ ρ' ≤ rhoEta ∧ IsRegularBohr (Γ ∪ Δ) ρ'
      ∧ ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8
      ∧ P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
      ∧ innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64
      ∧ (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB)
        ≤ (X.card : ℝ)
          / ((locL279 A2 (1 / 16)
            (locWindow279 X Y (bohrSet Γ rhoEta))).card : ℝ) := by
  classical
  obtain ⟨hXC, hYBδ, hX, hY, htrig4, hratioY, hratioX⟩ := hpair
  have htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 := by
    have h := htrig4
    norm_num at h
    exact h
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨x, hXC hx⟩
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hCne
  have hBδne : Bδ.Nonempty := by
    obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYBδ hy⟩
  have hBδpos : (0 : ℝ) < (Bδ.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBδne
  -- Dpar279 and the two growth bounds at that exponent.
  have hW2 : ((locWindow279 X Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB) * (X.card : ℝ) :=
    card_le_pow_mul_of_stage2_279 hWcard hratioX hCpos
  have hYdbl : ((sumset265 Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB) * (Y.card : ℝ) :=
    card_le_pow_mul_of_stage2_279 hYgrow hratioY hBδpos
  have hpow4 : (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    Dpar279_pow4_le279 hd0nn hdnn hdle hkin hk2 hk3le haB
  have hLne : (locL279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet Γ rhoEta))).Nonempty :=
    hFloc.image _
  obtain ⟨Dexp, K, hSS, hK1, hKle, hηfit, hDexp⟩ :=
    ss51_loc279 (Γ := Γ) hρpos.le hX hY hFloc hXleL hW2
      ⟨(2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB),
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2), le_refl _, hYdbl⟩
  have hLpos : (0 : ℝ) < ((locL279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet Γ rhoEta))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hηpos : (0 : ℝ) < (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        (locWindow279 X Y (bohrSet Γ rhoEta))).card : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hX) hLpos
  obtain ⟨ν, k, hν0, hν1, hνle, _hνlow, hdecay, hkEq⟩ :=
    exists_params271 hηpos hηfit
  subst hkEq
  have hD263bd : 2 * Dexp + 4 * Real.log 2
      ≤ 2 * Css271 * (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
        + 4 * Real.log 2 := by linarith [hDexp]
  obtain ⟨Δ, ρ'out, _T, _X', _z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    hrank, _hfloor, _hsize, _hclose, hinv, _hcs, _hD263T⟩ :=
    exists_km85_of_ss51_output264 (Γ₀ := Γ) (ρ := rhoEta) (A := Y) (M := X)
      (L := locL279 A2 (1 / 16) (locWindow279 X Y (bohrSet Γ rhoEta)))
      (ε := 1 / 512) (ν := ν)
      (η := (X.card : ℝ)
        / ((locL279 A2 (1 / 16)
          (locWindow279 X Y (bohrSet Γ rhoEta))).card : ℝ))
      (D263 := 2 * Css271
        * (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
        + 4 * Real.log 2)
      (Dexp := Dexp)
      (k := Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB + 10)
      hρpos hρ2 hreg hΓpos hX hLne (by norm_num) hν0 hν1 rfl hνle hdecay
      hSS hD263bd
  have hBsub : bohrSet (Γ ∪ Δ) ρ'out ⊆ bohrSet Γ rhoEta := by
    intro z hz
    rw [mem_bohrSet] at hz ⊢
    intro γ hγ
    have h := hz γ (Finset.mem_union_left Δ hγ)
    linarith [hρ'le, h]
  have hinv_loc : ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'out, ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 (1 / 16)
            (locWindow279 X Y (bohrSet Γ rhoEta)))) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 (1 / 16)
            (locWindow279 X Y (bohrSet Γ rhoEta)))) x‖
        ≤ 4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))) := by
    intro t ht x
    have h := hinv t ht x
    rw [convExp_triple_swap279 (X := X) (Y := Y) (x + t),
      convExp_triple_swap279 (X := X) (Y := Y) x]
    have hscale : ((Y.card : ℝ) / (Fintype.card G : ℝ))
        * ((X.card : ℝ) / (Fintype.card G : ℝ))
        = ((X.card : ℝ) / (Fintype.card G : ℝ))
          * ((Y.card : ℝ) / (Fintype.card G : ℝ)) := mul_comm _ _
    rw [hscale] at h
    exact h
  obtain ⟨P, hPne, hPsub⟩ := hPof Δ ρ'out hρ'pos hρ'le hreg'
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    stage3_translate_loc279 (εs := 1 / 16) (δ0 := 1 / 128) (ε85 := 1 / 512)
      hPne hX hY hPsub hBsub (zero_mem_bohrSet hρpos.le) htrig hinv_loc
  have hallo := rank_allowance274 Css271_nonneg271 (M := (525 : ℝ) ^ 4)
    (by positivity) hK63ge hd0nn hpow4
  have hrankK63 : ((Γ ∪ Δ).card : ℝ)
      ≤ (Γ.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 := by
    linarith [hrank, hallo]
  exact ⟨Δ, ρ'out, P, P', t, hρ'pos, hρ'le, hreg', hrankK63, hP'eq, hP'ne,
    hPsub, by linarith [ht], hηfit⟩

/-! ## §6. Refutation of (i): the cap is not entailed by the exported bounds -/

theorem Css271_ge_one279 : (1 : ℝ) ≤ Css271 := by
  norm_num [Css271, C0268]

/-- The conjunction of the two exported bounds — `^4` budget
`(Dpar+2)^4 ≤ 525^4(d0+2)^8` (Sub344 T3) and one-step rank allowance
`r' ≤ 1 + 4·D263`, `D263 = 2·Css271·(Dpar+2)^4 + 4log2`
(Sub292/Sub344) — does **not** imply the Sub367 cap `11·r' ≤ Dpar+4`
(scaled sides, `b=11`). Instance `d0=2, Dpar=2, r'=256`. Hence (i)
needs input beyond every exported rank bound; the paper's
`Θ(ds^3/ε^2)` Cham spectrum increment (here `Θ(d0^8)` per step,
`O(d0^9)` terminal by Sub294 `rank_bound_c8_810`) genuinely exceeds
`48(d0+2)^2` at these parameters. -/
theorem rank_cap_not_entailed279 :
    ¬ ∀ (d0 : ℝ) (Dpar r' : ℕ), 0 ≤ d0
      → ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
      → (r' : ℝ) ≤ 1 + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
          + 4 * Real.log 2)
      → 11 * r' ≤ Dpar + 4 := by
  intro h
  have hrank : ((256 : ℕ) : ℝ)
      ≤ 1 + 4 * (2 * Css271 * (((2 : ℕ) : ℝ) + 2) ^ 4 + 4 * Real.log 2) := by
    have hCss := Css271_ge_one279
    have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    norm_num
    linarith [hCss, hlog]
  have h1 := h 2 2 256 (by norm_num) (by norm_num) hrank
  norm_num at h1

/-! ## §7. Refutation of (ii): diagonal count at large |G| -/

/-- Primes exceed any fixed exponential bound. -/
theorem exists_prime_gt279 (E : ℝ) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 : ℝ) ^ E < (p : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ E)
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes n
  exact ⟨p, hpprime, lt_of_lt_of_le hn (by exact_mod_cast hpge)⟩

/-- Diagonal insufficiency: if `2^E < p` then even the maximal
diagonal count `a ≤ p` (density `μ=1`) is below the terminal
threshold `2^{-E}p^2`. So at fixed rank/density the diagonal
argument fails for large prime sides `p` (`|G|=p`, resp.
`|G|=∏N_i` with one side large). -/
theorem diag_insufficient279 {a p E : ℝ} (ha : a ≤ p)
    (hp : (2 : ℝ) ^ E < p) (hp0 : 0 < p) :
    a < (2 : ℝ) ^ (-E) * p ^ 2 := by
  have h2E : (0 : ℝ) < (2 : ℝ) ^ E := Real.rpow_pos_of_pos (by norm_num) _
  have hgt : (1 : ℝ) < p * (2 : ℝ) ^ (-E) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
    exact (one_lt_div h2E).mpr hp
  calc a ≤ p := ha
    _ = p * 1 := by ring
    _ < p * (p * (2 : ℝ) ^ (-E)) := mul_lt_mul_of_pos_left hgt hp0
    _ = (2 : ℝ) ^ (-E) * p ^ 2 := by ring

/-- Diagonal sufficiency in the small-group regime: if
`|A| ≥ 2^{-d0}|G|` and `|G| ≤ 2^{E-d0}` then `|A| ≥ 2^{-E}|G|^2`.
This is the *only* regime where (ii) works — bounded `|G|`, not
provided by high rank. -/
theorem diag_sufficient279 {a p E d0 : ℝ}
    (ha : (2 : ℝ) ^ (-d0) * p ≤ a) (hp : p ≤ (2 : ℝ) ^ (E - d0))
    (hp0 : 0 ≤ p) :
    (2 : ℝ) ^ (-E) * p ^ 2 ≤ a := by
  have h2E : (0 : ℝ) ≤ (2 : ℝ) ^ (-E) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have h1 : p ^ 2 ≤ p * (2 : ℝ) ^ (E - d0) := by
    calc p ^ 2 = p * p := by ring
      _ ≤ p * (2 : ℝ) ^ (E - d0) := mul_le_mul_of_nonneg_left hp hp0
  have h2 : (2 : ℝ) ^ (-E) * (p * (2 : ℝ) ^ (E - d0)) = (2 : ℝ) ^ (-d0) * p := by
    rw [mul_comm p ((2 : ℝ) ^ (E - d0)), ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -E + (E - d0) = -d0 by ring]
  calc (2 : ℝ) ^ (-E) * p ^ 2 ≤ (2 : ℝ) ^ (-E) * (p * (2 : ℝ) ^ (E - d0)) :=
        mul_le_mul_of_nonneg_left h1 h2E
    _ = (2 : ℝ) ^ (-d0) * p := h2
    _ ≤ a := ha

/-- Packaged countermodel to (ii): a prime `p > 2^E` and a density
`a` (`2^{-d0}p ≤ a ≤ p`) whose diagonal count `a` is below the
threshold `2^{-E}p^2`. -/
theorem diag_not_terminal_at_large_prime279 (E d0 : ℝ) (hd0 : 0 ≤ d0) :
    ∃ (p : ℕ) (a : ℝ), Nat.Prime p ∧ (2 : ℝ) ^ (-d0) * (p : ℝ) ≤ a
      ∧ a ≤ (p : ℝ) ∧ a < (2 : ℝ) ^ (-E) * (p : ℝ) ^ 2 := by
  obtain ⟨p, hpprime, hpgt⟩ := exists_prime_gt279 E
  refine ⟨p, (p : ℝ), hpprime, ?_, le_refl _, ?_⟩
  · have hle : (2 : ℝ) ^ (-d0) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hd0)
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    calc (2 : ℝ) ^ (-d0) * (p : ℝ) ≤ 1 * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hle hp0
      _ = (p : ℝ) := one_mul _
  · exact diag_insufficient279 le_rfl hpgt (by exact_mod_cast hpprime.pos)

end Erdos787Analytic.Sub372RankCap

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub367Eta.eta_fit_rank_cap
#check @Erdos787Analytic.Sub294Km810.rank_bound_c8_810
#check @Erdos787Analytic.Sub292Km85Dyadic.exists_km85_budget_fixed263
#check @Erdos787Analytic.Sub312Bridges.rankBudget267
#check @Erdos787Analytic.Sub344EtaFit.Dpar_pow4_le274
#check @Erdos787Analytic.Sub344EtaFit.dexp_bound274
#check @Erdos787Analytic.Sub344EtaFit.rank_allowance274
#check @Erdos787Analytic.Sub294Km810.TerminalCfg810

#print axioms Erdos787Analytic.Sub372RankCap.inner_subInd_eq_locFunc279
#print axioms Erdos787Analytic.Sub372RankCap.abs_inner_subInd_shift_sub_le_loc279
#print axioms Erdos787Analytic.Sub372RankCap.stage3_translate_loc279
#print axioms Erdos787Analytic.Sub372RankCap.eta_loc_ge279
#print axioms Erdos787Analytic.Sub372RankCap.card_le_pow_mul_of_stage2_279
#print axioms Erdos787Analytic.Sub372RankCap.Dpar279_pow4_le279
#print axioms Erdos787Analytic.Sub372RankCap.ss51_loc279
#print axioms Erdos787Analytic.Sub372RankCap.local279
#print axioms Erdos787Analytic.Sub372RankCap.rank_cap_not_entailed279
#print axioms Erdos787Analytic.Sub372RankCap.diag_insufficient279
#print axioms Erdos787Analytic.Sub372RankCap.diag_sufficient279
#print axioms Erdos787Analytic.Sub372RankCap.diag_not_terminal_at_large_prime279
