import Erdos787Analytic.Sub349Ex73Adj
import Erdos787Analytic.Sub360RepairAdj
import Erdos787Analytic.Sub379Capstone9

/-!
# Sub283: discharge of the prescribed-cube repair field `hRepair278`

Scratch only: `C:\Temp\opencode\sub283_repair278.lean` (+ report
`C:\Temp\opencode\sub283_repair278.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub283_repair278.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Existence check (first step): no `sub282_repair*.lean`,
`sub283_repair*.lean`, or `*repair278*` file existed in
`C:\Temp\opencode` (only the earlier `sub277_repairadj.*`,
`sub279_repair.lean`, and the capstone9 copies `sub282_capstone9.*` /
integrated `Sub379Capstone9.lean`). Hence this file was written fresh.

## Verbatim field

`Erdos787Analytic.Sub379Capstone9.KmInputs279.hRepair279` (line 899) is
`Erdos787Analytic.Sub349Ex73Adj.hRepairAdjusted275` (Sub349 lines
393-412); the repaired bounded form is
`Erdos787Analytic.Sub379Capstone9.RepairAdjusted278` (Sub379 lines
690-711), i.e. 10 clauses for `∃ (v) (M) (δ')`:
(1) `0 < δ'`, (2) `δ' ≤ 1/2`,
(3) `∀ i, ((4*m' i+1:ℕ):ℝ) ≤ δ'*(N i:ℝ)`,
(4) `A₀ ⊆ upperBox262 δ' N`,
(5) `Set.InjOn (doubledPt264 N) ↑(cubeBox263 m')`,
(6) `Set.InjOn (modMap262 N) ↑A₀`,
(7) `∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v+b-b' ∈ M`,
(8) `∀ z ∈ A₀, z ∈ M → rPlus262 (A₀.image (modMap262 N))
      (modMap262 N z + modMap262 N z) = rPlus262 A₀ (z+z)`,
(9) `(A₀.image (modMap262 N)).card = A₀.card`,
(10) niceness-(3) at `cubeBox263 m'` with centre `v`, verbatim
`density261 A₀ (box261 N)/2 ≤ (∑∑ if v+b-b'∈A₀ then 1 else 0)
      / ((cubeBox263 m').card:ℝ)^2`.
Consumption site: Sub379 `step277` lines 3941-3943
(`h.hRepair279 hNice' hm'le` at `δ = (1/512)/(2r)`, `m'` from
`hEx73_273_discharge_full275`), outputs consumed at lines
4002-4006 (`prop89_of_hRepairAdjusted275`, safety via `hmrep`/`hA₀U`).

## What is proved here (per clause)

Under the repaired site bounds `0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ*(N i:ℝ)`
(`hlarge3`), `(r:ℝ)*δ ≤ 3/8` (`hrδ`), `IsNice810 δ N A₀`,
`∀ i, m' i ≤ shrunkM265 δ N i`:
* (1)-(4): `exists_delta283` with `δ' := δ` (margin by Sub346
  `adjusted_safe_margin274`; upper box from `IsNice810` clause
  `2δN ≤ x`, `A₀ ⊆ box261 N`).
* (5): `hinjCube_of_bounds283`, proved DIRECTLY under
  `0 ≤ δ ≤ 1/2`, `m' ≤ shrunkM265 δ N`, `0 < N i` (no
  `3 ≤ δN i`, no shrunk-cube `hinj` hypothesis: `4m' ≤ N/6 < N`).
  This strengthens Sub379 `hinj_at_adjusted279` (modulo shrunk `hinj`).
* (6),(9): `hinjMod_of_isNice283` / `cardIm_of_isNice283` from
  `A₀ ⊆ box261 N` alone.
* (7) at `v = paperV265 δ N`, `M = midBox265 δ N`:
  Sub349 `hvmid_at_adjusted275` (via `repair278_split_discharge283`).
* (8) at `M = midBox265 δ N`: `hRmid_of_isNice283`, proved here by
  the pair-counting bijection of Sub288
  `rPlus_image_eq_of_freiman2_add262`, with the inverse direction
  supplied coordinatewise by Sub288 `modEq_add_eq_of_mid262`
  (needs `N i/2 < z i` strict: from `N i` prime `≠ 2`, hence odd;
  and `2δN i ≤ a i,b i ≤ N i` from `IsNice810`). Clause (8) is
  therefore NOT remaining when `M = midBox265 δ N`.
* (10): `niceness3_at_m'_of_ratio283` at the Sub360 averaging centre
  `a + v810 δ (auxP277 δ N)`, under the VERBATIM ratio hypothesis
  `density/2 ≤ |A₀|/|transBox810 N (auxP277 δ N)|`; alignment
  (`2m' ≤ v810 ∧ v810 + 2m' ≤ p+1` at `mm = m'`, `p = auxP277`)
  is discharged by Sub360 `alignment_aux277` under only
  `0 ≤ δ ≤ 1/2`, `m' ≤ shrunkM265 δ N`. In the split theorem the
  ratio is instead derived from `hlarge3`+`hrδ` via Sub360
  `hRepairAdjusted275_discharge277` (`ratio_aux277`).

## Exact remaining hypotheses / obstructions

* Centre coupling (7)+(10): the averaging centre of (10) need not
  equal `paperV265 δ N`, and clause (7) at the averaging centre
  into `midBox265 δ N` is not available (Sub379 lines 741-751;
  Sub360 `niceness3_at_paperV277`). `repair278_split_discharge283`
  therefore concludes (1)-(9) at `(paperV265, midBox265)` plus
  (10) at *some* centre, as a split conjunction.
  `hRepair278_discharge283` closes the coupled field under the
  single exact remaining hypothesis (10) AT the paper centre,
  verbatim — this is also the hypothesis shape of Sub360
  `niceness3_at_paperV277` (there in μ₂-expectation form).
* Site ratio: at the `step277` site `δ = (1/512)/(2r)`,
  `hlarge3` (`3 ≤ δ*Ns' i`) is NOT available in general
  (RISK278-R3, Sub379 lines 721-724), and the ratio conclusion
  `1/2 ≤ |box261 Ns'|/|transBox810 Ns' (auxP277 δ Ns')|` itself
  can FAIL there: e.g. `r = r' = 5`, `Ns' = (3,5,7,11,13)`,
  `δ = 1/5120`, `auxP277 δ Ns' = 0`, ratio
  `= ∏ Ns'ᵢ/(Ns'ᵢ+1) = 15015/32256 ≈ 0.4655 < 1/2` (the `+1` in
  `pᵢ+1` and the product over coordinates defeat the
  `pᵢ ≤ δNᵢ ≤ Nᵢ/1024` heuristic). Hence the verbatim ratio
  hypothesis of `niceness3_at_m'_of_ratio283` is retained at the
  site; it is NOT discharged in `*_at_site` below, which retains
  `hlarge3site` explicitly.
* `0 < δ` (vs `0 ≤ δ` in `RepairAdjusted278`): at the site
  `δ = (1/512)/(2r) > 0` (`step277` line 3921, here
  `deltanice_pos283`); for `r > 0`, `hlarge3` also forces it.
-/

open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub346Width

namespace Erdos787Analytic.Sub383Repair278

/-! ## §1. Clause (6) `hinjMod` and clause (9) `cardIm` -/

/-- Clause (6): `modMap262 N` is injective on `A₀`, from
`A₀ ⊆ box261 N` (coordinates in `[1, Nᵢ]`, so coordinate differences
are `< Nᵢ` in absolute value and congruence forces equality). -/
theorem hinjMod_of_isNice283 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} (hNice : IsNice810 δ N A₀) :
    Set.InjOn (modMap262 N) ↑A₀ := by
  unfold IsNice810 at hNice
  obtain ⟨hprime, _, hAbox, _, _, _⟩ := hNice
  intro x hx y hy hxy
  have hxA : x ∈ A₀ := Finset.mem_coe.mp hx
  have hyA : y ∈ A₀ := Finset.mem_coe.mp hy
  funext i
  have hxi := (mem_box261 N x).mp (hAbox hxA) i
  have hyi := (mem_box261 N y).mp (hAbox hyA) i
  have hx1 := hxi.1
  have hx2 := hxi.2
  have hy1 := hyi.1
  have hy2 := hyi.2
  have hmod : x i ≡ y i [ZMOD ((N i : ℕ) : ℤ)] := by
    have hi := congrFun hxy i
    simp only [modMap262] at hi
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hi
  have hNi : 0 < N i := (hprime i).1.pos
  have habs : |x i - y i| < ((N i : ℕ) : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  exact eq_of_modEq_of_abs_lt262 hNi hmod habs

/-- Clause (9): card of the image under `modMap262 N` equals
`|A₀|`, from clause (6). -/
theorem cardIm_of_isNice283 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} (hNice : IsNice810 δ N A₀) :
    (A₀.image (modMap262 N)).card = A₀.card :=
  Finset.card_image_of_injOn (hinjMod_of_isNice283 hNice)

/-! ## §2. Clause (5): `hinj` at `m'`, proved directly -/

/-- Clause (5), direct form: doubled-point injectivity on
`cubeBox263 m'` under only `0 ≤ δ ≤ 1/2`, `m' ≤ shrunkM265 δ N`,
`0 < N i`. Per coordinate `2xᵢ ≡ 2yᵢ [ZMOD Nᵢ]` and
`|2xᵢ - 2yᵢ| ≤ 4m'ᵢ ≤ Nᵢ/6 < Nᵢ`, so `xᵢ = yᵢ`. No `3 ≤ δNᵢ`
and no shrunk-cube `hinj` hypothesis is needed. -/
theorem hinjCube_of_bounds283 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    {m' : Fin r → ℕ} (hNpos : ∀ i, 0 < N i) (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 2) (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i) :
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') := by
  intro x hx y hy hxy
  have hxmem : x ∈ cubeBox263 m' := Finset.mem_coe.mp hx
  have hymem : y ∈ cubeBox263 m' := Finset.mem_coe.mp hy
  rw [mem_cubeBox263] at hxmem hymem
  funext i
  have hxi := hxmem i
  have hyi := hymem i
  have hmR : ((m' i : ℕ) : ℝ) ≤ (N i : ℝ) / 24 := by
    have h1 : ((m' i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 := by
      have hle := hm'le i
      have hshr : shrunkM265 δ N i = ⌊δ * (N i : ℝ) / 12⌋₊ := rfl
      rw [hshr] at hle
      exact le_trans (by exact_mod_cast hle)
        (Nat.floor_le (div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _))
          (by norm_num)))
    have h2 : δ * (N i : ℝ) ≤ (1 / 2) * (N i : ℝ) :=
      mul_le_mul_of_nonneg_right hδle (Nat.cast_nonneg _)
    linarith
  have hmod : 2 * x i ≡ 2 * y i [ZMOD ((N i : ℕ) : ℤ)] := by
    have hi := congrFun hxy i
    simp only [doubledPt264, modMap262] at hi
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hi
  have habs : |2 * x i - 2 * y i| < ((N i : ℕ) : ℤ) := by
    have hNposR : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast hNpos i
    have hx1R : (-((m' i : ℕ) : ℝ)) ≤ (x i : ℝ) := by
      exact_mod_cast hxi.1
    have hx2R : (x i : ℝ) ≤ ((m' i : ℕ) : ℝ) := by exact_mod_cast hxi.2
    have hy1R : (-((m' i : ℕ) : ℝ)) ≤ (y i : ℝ) := by
      exact_mod_cast hyi.1
    have hy2R : (y i : ℝ) ≤ ((m' i : ℕ) : ℝ) := by exact_mod_cast hyi.2
    have hreal : |(((2 * x i - 2 * y i : ℤ)) : ℝ)| < (N i : ℝ) := by
      rw [abs_lt]
      push_cast
      constructor <;> linarith
    exact_mod_cast hreal
  have heq := eq_of_modEq_of_abs_lt262 (hNpos i) hmod habs
  omega

/-! ## §3. Clauses (1)-(4) with `δ' := δ` -/

/-- Clauses (1)-(4) with the choice `δ' := δ`: positivity/bound are
the site bounds, the margin (3) is Sub346
`adjusted_safe_margin274` under `3 ≤ δNᵢ`, and the upper-box
inclusion (4) follows from `IsNice810` (`A₀ ⊆ box261 N` and
`2δNᵢ ≤ xᵢ`). -/
theorem exists_delta283 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hNice : IsNice810 δ N A₀) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N := by
  unfold IsNice810 at hNice
  obtain ⟨_, _, hAbox, hupper, _, _⟩ := hNice
  refine ⟨δ, hδ0, hδle, adjusted_safe_margin274 hm'le hδ0.le hlarge3, ?_⟩
  intro x hx
  rw [mem_upperBox262]
  have hxbox := (mem_box261 N x).mp (hAbox hx)
  refine ⟨hxbox, fun i => ?_⟩
  have hup := hupper x hx i
  have hnn : (0 : ℝ) ≤ δ * (N i : ℝ) :=
    mul_nonneg hδ0.le (Nat.cast_nonneg _)
  linarith

/-! ## §4. Clause (8) at `M = midBox265 δ N` -/

/-- Clause (8) `hR` at `M = midBox265 δ N`, proved: the pair-counting
bijection of Sub288 `rPlus_image_eq_of_freiman2_add262` with
`φ = modMap262 N`, injectivity from clause (6)
(`hinjMod_of_isNice283`), and the inverse direction from Sub288
`modEq_add_eq_of_mid262` coordinatewise. The strict bound
`Nᵢ/2 < zᵢ` (needed there) follows from `z ∈ midBox265 δ N` and
`Nᵢ` prime `≠ 2` (hence odd). Hypotheses: `0 < δ`, `IsNice810`. -/
theorem hRmid_of_isNice283 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    (hδ0 : 0 < δ) (hNice : IsNice810 δ N A₀) :
    ∀ z ∈ A₀, z ∈ midBox265 δ N →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z) := by
  classical
  have hinjMod : Set.InjOn (modMap262 N) ↑A₀ :=
    hinjMod_of_isNice283 hNice
  have hφadd : ∀ a b, modMap262 N (a + b)
      = modMap262 N a + modMap262 N b :=
    fun a b => modMap_add264 a b
  unfold IsNice810 at hNice
  obtain ⟨hprime, _, hAbox, hupper, _, _⟩ := hNice
  intro z hzA hzM
  have hlocal : ∀ {a b : Fin r → ℤ}, a ∈ A₀ → b ∈ A₀ →
      modMap262 N a + modMap262 N b = modMap262 N z + modMap262 N z →
      a + b = z + z := by
    intro a b ha hb hsum
    funext i
    have hi := congrFun hsum i
    simp only [modMap262, Pi.add_apply] at hi
    have hcast : (((a i + b i : ℤ)) : ZMod (N i))
        = (((z i + z i : ℤ)) : ZMod (N i)) := by
      push_cast
      exact hi
    have hmod : a i + b i ≡ 2 * z i [ZMOD ((N i : ℕ) : ℤ)] := by
      rw [show (2 : ℤ) * z i = z i + z i by ring]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast
    have haBox := (mem_box261 N a).mp (hAbox ha) i
    have hbBox := (mem_box261 N b).mp (hAbox hb) i
    have hzmid := mem_midBox265.mp hzM i
    have hNiZ : (0 : ℤ) < ((N i : ℕ) : ℤ) := by
      exact_mod_cast (hprime i).1.pos
    have hzlt : (((N i : ℕ) : ℤ) : ℝ) / 2 < (z i : ℝ) := by
      have hle : (N i : ℝ) / 2 ≤ (z i : ℝ) := hzmid.1
      have hne : (N i : ℝ) / 2 ≠ (z i : ℝ) := by
        intro heq
        obtain ⟨k, hk⟩ := (hprime i).1.odd_of_ne_two (hprime i).2
        have hcastE : ((N i : ℕ) : ℤ) = 2 * z i := by
          have hR : (((N i : ℕ) : ℤ) : ℝ) = (((2 * z i : ℤ)) : ℝ) := by
            push_cast
            linarith [heq]
          exact_mod_cast hR
        have hkZ : ((N i : ℕ) : ℤ) = 2 * ((k : ℕ) : ℤ) + 1 := by
          exact_mod_cast hk
        omega
      have hlt := lt_of_le_of_ne hle hne
      simpa using hlt
    have heqi := modEq_add_eq_of_mid262 (N := ((N i : ℕ) : ℤ))
      (δ := δ) (x := a i) (y := b i) (z := z i) hNiZ hδ0
      (by push_cast; exact hupper a ha i)
      (by exact_mod_cast haBox.2)
      (by push_cast; exact hupper b hb i)
      (by exact_mod_cast hbBox.2)
      hzlt
      (by push_cast; exact hzmid.2)
      hmod
    simp only [Pi.add_apply]
    omega
  unfold rPlus262
  have hbij : ((A₀ ×ˢ A₀).filter (fun p : (Fin r → ℤ) × (Fin r → ℤ) =>
        p.1 + p.2 = z + z)).card
      = (((A₀.image (modMap262 N)) ×ˢ (A₀.image (modMap262 N))).filter
        (fun p : (∀ i, ZMod (N i)) × (∀ i, ZMod (N i)) =>
          p.1 + p.2 = modMap262 N z + modMap262 N z)).card := by
    apply Finset.card_bij (fun p _ => (modMap262 N p.1, modMap262 N p.2))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨Finset.mem_image.mpr ⟨p.1, hp.1.1, rfl⟩,
        Finset.mem_image.mpr ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
      rw [← hφadd, hp.2, hφadd]
    · intro p hp q hq hpq
      rw [Finset.mem_filter, Finset.mem_product] at hp hq
      have h1 : modMap262 N p.1 = modMap262 N q.1 :=
        congrArg Prod.fst hpq
      have h2 : modMap262 N p.2 = modMap262 N q.2 :=
        congrArg Prod.snd hpq
      exact Prod.ext
        (hinjMod (Finset.mem_coe.mpr hp.1.1) (Finset.mem_coe.mpr hq.1.1) h1)
        (hinjMod (Finset.mem_coe.mpr hp.1.2) (Finset.mem_coe.mpr hq.1.2) h2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hp.1.1
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hp.1.2
      have hsum : modMap262 N a + modMap262 N b
          = modMap262 N z + modMap262 N z := by
        have h := hp.2
        rw [← haeq, ← hbeq] at h
        exact h
      refine ⟨(a, b), ?_, Prod.ext haeq hbeq⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb⟩, hlocal ha hb hsum⟩
  exact hbij.symm

/-! ## §5. Clause (10) at the averaging centre, verbatim ratio -/

/-- Clause (10) niceness-(3) at the prescribed cube `m'`, at the
Sub360 averaging centre, under the VERBATIM ratio hypothesis
`density/2 ≤ |A₀| / |transBox810 N (auxP277 δ N)|`. Alignment at
`m'` for `p := auxP277 δ N` is discharged by Sub360
`alignment_aux277` under only `0 ≤ δ ≤ 1/2`, `m' ≤ shrunkM265 δ N`
(no `3 ≤ δNᵢ`, no `r·δ ≤ 3/8` here; those two are only sufficient
conditions for the ratio, via Sub360 `ratio_aux277`). -/
theorem niceness3_at_m'_of_ratio283 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hratio : density261 A₀ (box261 N) / 2
      ≤ (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N
            (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)) :
    ∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  have halign :=
    Erdos787Analytic.Sub360RepairAdj.alignment_aux277 hδ0 hδle hm'le
  exact Erdos787Analytic.Sub360RepairAdj.niceness3_at_adjusted_of_ratio277
    hNice hm'le halign.1 halign.2 hratio

/-! ## §6. Split discharge and full discharge -/

/-- **Split discharge** of `RepairAdjusted278` under the repaired
site bounds `0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ*(N i:ℝ)`, `(r:ℝ)*δ ≤ 3/8`,
`IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`: clauses
(1)-(4) for some `δ'`, clause (5), clause (6), clause (7) at
`paperV265 δ N` into `midBox265 δ N`, clause (8) at
`midBox265 δ N`, clause (9), and clause (10) at SOME centre
(the Sub360 averaging centre). The centres of (7) and (10) are
not asserted equal — see the header. -/
theorem repair278_split_discharge283 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8) :
    (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N) ∧
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
    Set.InjOn (modMap262 N) ↑A₀ ∧
    (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m',
      paperV265 δ N + b - b' ∈ midBox265 δ N) ∧
    (∀ z ∈ A₀, z ∈ midBox265 δ N →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z)) ∧
    (A₀.image (modMap262 N)).card = A₀.card ∧
    (∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2) := by
  have hNpos : ∀ i, 0 < N i := by
    intro i
    unfold IsNice810 at hNice
    exact (hNice.1 i).1.pos
  refine ⟨exists_delta283 hδ0 hδle hlarge3 hm'le hNice,
    hinjCube_of_bounds283 hNpos hδ0.le hδle hm'le,
    hinjMod_of_isNice283 hNice,
    Erdos787Analytic.Sub349Ex73Adj.hvmid_at_adjusted275 hm'le hδ0.le
      hlarge3,
    hRmid_of_isNice283 hδ0 hNice,
    cardIm_of_isNice283 hNice,
    Erdos787Analytic.Sub360RepairAdj.hRepairAdjusted275_discharge277
      hNice hm'le hδ0.le hδle hlarge3 hrδ⟩

/-- **`hRepair278_discharge283`**: the full field
`hRepairAdjusted275` / `RepairAdjusted278` body (10 clauses
verbatim, `∃ v M δ'`) at a prescribed adjusted cube `m'`, under
the repaired site bounds `0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ*(N i:ℝ)`,
`(r:ℝ)*δ ≤ 3/8`, `IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`,
and the single remaining hypothesis `h10paper`: clause (10)
niceness-(3) at the paper centre `paperV265 δ N` at `cubeBox263 m'`
verbatim. Witnesses: `v := paperV265 δ N`, `M := midBox265 δ N`,
`δ'` from `exists_delta283`. -/
theorem hRepair278_discharge283 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (h10paper : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2) :
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨⟨δ', h1, h2, h3, h4⟩, h5, h6, h7paper, h8, h9, _⟩ :=
    repair278_split_discharge283 hNice hm'le hδ0 hδle hlarge3 hrδ
  exact ⟨paperV265 δ N, midBox265 δ N, δ', h1, h2, h3, h4, h5, h6,
    h7paper, h8, h9, h10paper⟩

/-! ## §7. Site specialisation `δ = (1/512)/(2r₀)` -/

/-- Site positivity: `0 < (1/512)/(2r₀)` for `0 < r₀`. -/
theorem deltanice_pos283 {r0 : ℕ} (hr0 : 0 < r0) :
    (0 : ℝ) < (1 / 512) / (2 * (r0 : ℝ)) :=
  div_pos (by norm_num)
    (mul_pos (by norm_num) (by exact_mod_cast hr0))

/-- Site bound: `(1/512)/(2r₀) ≤ 1/2` for `0 < r₀`. -/
theorem deltanice_le283 {r0 : ℕ} (hr0 : 0 < r0) :
    (1 / 512 : ℝ) / (2 * (r0 : ℝ)) ≤ 1 / 2 := by
  have hr0posR : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
  rw [div_le_iff₀ (mul_pos (by norm_num) hr0posR)]
  have hr1R : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0
  linarith

/-- Site rank bound: `(r:ℝ) * ((1/512)/(2r₀)) ≤ 3/8` for
`0 < r₀`, `r ≤ r₀` (in fact `≤ 1/1024`). -/
theorem r_deltanice_le283 {r0 r : ℕ} (hr0 : 0 < r0) (hrle : r ≤ r0) :
    (r : ℝ) * ((1 / 512) / (2 * (r0 : ℝ))) ≤ 3 / 8 := by
  have hr0posR : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
  have hr0ne : (r0 : ℝ) ≠ 0 := ne_of_gt hr0posR
  have hrleR : (r : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hrle
  have heq : (r : ℝ) * ((1 / 512) / (2 * (r0 : ℝ)))
      = (r : ℝ) / (1024 * (r0 : ℝ)) := by
    field_simp
    ring
  rw [heq, div_le_iff₀ (mul_pos (by norm_num) hr0posR)]
  linarith

/-- **Site split form** at `δ_nice = (1/512)/(2r₀)`: the split
package of `repair278_split_discharge283` at the `step277`
repair-site configuration (`r ≤ r₀`, `IsNice810 δ_nice Ns' A₀`
from the Prop 8.10 outcome, `m' ≤ shrunkM265 δ_nice Ns'` from
the Ex73 discharge). The site bounds `0 < δ_nice ≤ 1/2` and
`(r:ℝ)*δ_nice ≤ 3/8` are discharged here; `hlarge3site`
(`∀ i, 3 ≤ δ_nice * (Ns' i:ℝ)`) is retained verbatim — it is
NOT available at general `step277` sites (RISK278-R3). -/
theorem repair278_split_at_site283 {r0 r : ℕ} (hr0 : 0 < r0)
    (hrle : r ≤ r0) {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {m' : Fin r → ℕ}
    (hNice : IsNice810 ((1 / 512) / (2 * (r0 : ℝ))) N A₀)
    (hm'le : ∀ i, m' i
      ≤ shrunkM265 ((1 / 512) / (2 * (r0 : ℝ))) N i)
    (hlarge3site : ∀ i, 3 ≤ ((1 / 512) / (2 * (r0 : ℝ))) * (N i : ℝ)) :
    (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N) ∧
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
    Set.InjOn (modMap262 N) ↑A₀ ∧
    (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m',
      paperV265 ((1 / 512) / (2 * (r0 : ℝ))) N + b - b'
        ∈ midBox265 ((1 / 512) / (2 * (r0 : ℝ))) N) ∧
    (∀ z ∈ A₀, z ∈ midBox265 ((1 / 512) / (2 * (r0 : ℝ))) N →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z)) ∧
    (A₀.image (modMap262 N)).card = A₀.card ∧
    (∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2) :=
  repair278_split_discharge283 hNice hm'le
    (deltanice_pos283 hr0) (deltanice_le283 hr0) hlarge3site
    (r_deltanice_le283 hr0 hrle)

/-- **Site full form**: `hRepair278_discharge283` at
`δ_nice = (1/512)/(2r₀)`, under the retained site hypotheses
`hlarge3site` and `h10paper` (niceness-(3) at the paper centre
at `cubeBox263 m'`, verbatim). -/
theorem hRepair278_discharge283_at_site {r0 r : ℕ} (hr0 : 0 < r0)
    (hrle : r ≤ r0) {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {m' : Fin r → ℕ}
    (hNice : IsNice810 ((1 / 512) / (2 * (r0 : ℝ))) N A₀)
    (hm'le : ∀ i, m' i
      ≤ shrunkM265 ((1 / 512) / (2 * (r0 : ℝ))) N i)
    (hlarge3site : ∀ i, 3 ≤ ((1 / 512) / (2 * (r0 : ℝ))) * (N i : ℝ))
    (h10paper : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if paperV265 ((1 / 512) / (2 * (r0 : ℝ))) N + b - b' ∈ A₀
            then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2) :
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 :=
  hRepair278_discharge283 (deltanice_pos283 hr0) (deltanice_le283 hr0)
    hlarge3site (r_deltanice_le283 hr0 hrle) hNice hm'le h10paper

end Erdos787Analytic.Sub383Repair278

#print axioms Erdos787Analytic.Sub383Repair278.hinjMod_of_isNice283
#print axioms Erdos787Analytic.Sub383Repair278.hinjCube_of_bounds283
#print axioms Erdos787Analytic.Sub383Repair278.hRmid_of_isNice283
#print axioms Erdos787Analytic.Sub383Repair278.niceness3_at_m'_of_ratio283
#print axioms Erdos787Analytic.Sub383Repair278.repair278_split_discharge283
#print axioms Erdos787Analytic.Sub383Repair278.hRepair278_discharge283
#print axioms Erdos787Analytic.Sub383Repair278.hRepair278_discharge283_at_site
