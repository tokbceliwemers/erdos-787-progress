import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub192WeakDenom

/-!
# Sub210: `hRepProd210` — `hRep` for produced tuples (arbitrary-host version)

Scratch only: `C:\Temp\opencode\sub210_hrepprod.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `sorry`/`native_decide`.

Goal (Sub204 `CountingInput204` hRep part, `Sub204HostContra.lean:917-926`):
for a produced tuple `(Xp, Dr, N, X'', f)` with the ssv87+embedding exports
```
Xp.Nonempty →
((Xp + Xp).card : ℝ) ≤ Dd kf * (Xp.card : ℝ) →
X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
```
conclude
```
Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
  (Sub57FinalAssembly.tau1Canon (X''.image f))
  (8 * Real.exp (363 * (kf : ℝ))) 1 0
```
binder-for-binder (theorem `hRepProd210` below; the seven tuple hypotheses
appear in exactly this order, the extra input `Hp1ForSubsets210 kf` is
prepended). Sub208 can therefore replace the hRep component of
`CountingInput204 kf` by `hRepProd210 hHp1 : ∀`-form, applied exactly as
`hRep204` is at `Sub204HostContra.lean:1008-1009`.

## (1) What `midAvgExtRep44_core181` actually consumes (verbatim extraction)

Definitions read verbatim:
* `MidAvgExtRep44 S τ₁ C M a`
  (`TuranConflict.lean:16685-16689`): `∀ s y, y ∈ goodPrefixes S
  (tau44 τ₁ (C * M ^ a)) (s+1) → |Ext(y)|²/(C*M^a) ≤ midRepSum44 (Ext(y))`,
  successor levels only, `Ext(y) = Sub38ExtensionEnergy.extSet38 S (s+1) y`.
* `goodPrefixes` (`TuranConflict.lean:10010-10015`): level `r+1` is
  `goodTuples (midpointGoodPred S) (r+1)` filtered by
  `τ (r+1) ≤ midpointExtCount S (r+1) y`; with
  `midpointExtCount = |Ext|` (`Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38`,
  `TuranConflict.lean:12135-12138`) this is the used form
  `tau44 τ₁ K (s+1) ≤ |Ext(y)|`
  (`Sub44Propagation.tau44_succ_le_card_extSet38_of_mem_goodPrefixes`,
  `TuranConflict.lean:14164-14170`).
* `extSet38 S r y = Finset.univ.filter (fun a => midpointGoodPred S r y a)`
  (`TuranConflict.lean:12117-12119`); `extSet38_subset : extSet38 S r y ⊆ S`
  (`:12168-12171`).
* `tau44 τ₁ K r = τ₁ / (2*K)^(r-1)` (`TuranConflict.lean:14059-14060`), so
  `tau44 τ₁ K (s+1) = τ₁ / (2*K)^s`.
* `tau1Canon S = midRepSum44 S / (2 * (S.card : ℝ))`
  (`Sub57FinalAssembly.tau1Canon`, `TuranConflict.lean:17102-17103`) —
  **not** a `|S|/N` density. Its level-1 lower bound from a level-1
  midpoint bound `|S|²/K ≤ midRepSum44 S` is
  `|S|/(2*K) ≤ tau1Canon S`
  (`Sub166AssemblyScale.tau1Canon_ge_of_level1_166`,
  `Sub166AssemblyScale.lean:720-733`).

`midAvgExtRep44_core181` (`Sub181HtHrep.lean:577-598`) consumes, for each
good `y` at a successor level, the disjunction `ExtStageOrSmall181`
(`:567-573`): either `|Ext(y)| ≤ K` (closed by the diagonal
`Sub166AssemblyScale.hp1_diag_166`, `Sub166AssemblyScale.lean:218-231`:
`|S|²/K ≤ |S| ≤ P40 S = midRepSum44 S`), or the **stage-union** condition
`StageUnion181 kf (X''.filter (· ∈ Ext(y)))`, closed by the assumed
`hstageBound` (`∀ Xext, StageUnion181 kf Xext → Freiman(Xext) →
|Xext.image f|²/K ≤ midRepSum44 (Xext.image f)`) after rewriting with
`freiman_restrict181` (Freiman restricts to subsets, `:533-549`) and
`image_filter_of_subset181` (`(X''.filter (·∈E)).image f = E` for
`E ⊆ X''.image f`, `:552-562`).

So the *exact* hp1-type input core181 consumes per extension is:
`|E_y|²/K ≤ midRepSum44 E_y` for `E_y = extSet38 (X''.image f) (s+1) y`
equivalently for its preimage image `(X''.filter (· ∈ E_y)).image f = E_y`,
*in the non-diagonal range* `|E_y| > K`. The stage-union hypothesis is one
sufficient route to that bound; it is **not** what the produced tuple
exports (`exists_odd_N_and_embedding`, `TuranConflict.lean:9802-9807`, and
`ssv87_of_thresholdData`, `:26977-26986`, give only `X'' ⊆ Xp`, half-size,
Freiman iso, doubling on `Xp`, threshold export — no stage equality for
`X''`, and none for the arbitrary filter subsets `E_y`).

`midAvgExtRep44_core210` below strips core181 to exactly this consumption:
`∀ good y, |E_y| ≤ K ∨ |E_y|²/K ≤ midRepSum44 E_y → MidAvgExtRep44 … 1 0`
at `K = 8·exp(363·kf)` (and any `K > 0`, any `τ₁`).

## (2) The hp1-for-subsets input and the floor computation (the gap)

`hp1_169` (`Sub169Hp1Midpoint.lean:447-540`) / its weak-init transport
`hp1_169_from_init_weak` (`Sub192WeakDenom.lean:548-641`) prove the bound
`|T|²/(8·exp(363·kf)) ≤ midRepSum44 T` for a Freiman image `T = X''.image f`
via a prime `p ∈ (4N, 8N]` and `hp1_prime169_from_init_weak`
(`Sub192WeakDenom.lean:316-323`), whose density hypothesis is
```
hαfloor : 1 / (34 * (Mdbl kf)^4) ≤ (T.card : ℝ) / (p : ℝ)      (α_p floor)
hα0le   : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2
```
plus `(2:ℝ)^88 ≤ kf`, `2 ≤ kf`, `InitMid167Weak186` (Sub192 form, in place
of the false `Mid167Hyp`, cf. Sub179), `T.Nonempty`. In `ZMod N` terms the
proof consumes the sufficient Dd-density hypothesis (verbatim form of
`hdensityDd` in `hp1_169`/`hp1_169_from_init_weak`):
```
hdensityDd : (1 / (17 * (Dd kf)^4)) * (N : ℝ) ≤ ((X''.image f).card : ℝ)
```
together with `hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ)` (only used for the
`4B < p` transfer, `B = N`). Note the tuple hypotheses `hdouble`,
`hhalf`, `hNbound`, `X'' ⊆ Xp` are *not* consumed by that proof except to
derive `X''.Nonempty` (from `hXpne`+`hhalf`); the prime proof itself needs
only Freiman on the set in question, the bound `|x| ≤ N` on it, its
nonemptiness, `Odd N`, the Dd-density floor, `hk88`, `hk2`,
`InitMid167Weak186`. This is why the proof below reproves it for an
arbitrary subset `Ty ⊆ X''` (where `hdouble`/`hhalf`/`hNbound` for `Ty`
are unavailable: `|Ty+Ty| ≤ Dd·|Ty|` and `N ≤ 8·Dd⁴·|Ty|+1` both fail in
general) as `hp1_subset_of_floor210`:

```
hp1_subset_of_floor210 (hfTy) (hBndTy) (hTyne) (hNodd)
  (hdensityDdTy : (1 / (17 * (Dd kf)^4)) * (N:ℝ) ≤ ((Ty.image f).card : ℝ))
  (hInit : InitMid167Weak186) (hk88) (hk2) :
  ((Ty.image f).card : ℝ)^2 / (8 * exp (363*kf)) ≤ midRepSum44 (Ty.image f)
```
(and the `Ty ⊆ X''` corollary `hp1_subset_of_X210`, where Freiman restricts
by `freiman_restrict210` and `hBnd` restricts by subset; and
`hp1_extSet_of_floor210` for `Ty = X''.filter (· ∈ E_y)` when `E_y` itself
meets the Dd floor). Sub209's `hP1prod` form for `X''` itself is the case
`Ty = X''`; it does **not** cover subsets, because the Dd floor for `X''`
(`|X''.image f| ≥ N/(17·Dd⁴)`, from the embedding package) does not pass
to `E_y ⊆ X''.image f`.

**Floor vs. tau bound — precisely.** Let `S = X''.image f`,
`K = 8·exp(363·kf)`, and assume the level-1 bound for `S`
(`|S|²/K ≤ midRepSum44 S`, the `hP1` component) and the Mdbl-density of
`S`, `(1/(17·(Mdbl kf)⁴))·N ≤ |S|` (from the Dd-density by
`sub81_density_M_of_density_D`, `Dd ≤ Mdbl`). Then
`tau1Canon_ge_density210` + `card_ext_ge210` below prove, for good `y` at
level `s+1`:
```
(N:ℝ) / (17 * (Mdbl kf)^4 * (2*K)^(s+1)) ≤ |E_y|,
i.e.  |E_y|/N ≥ 1 / (17 * (Mdbl kf)^4 * (2*K)^(s+1)).
```
The Dd-floor needed by `hp1_subset_of_floor210` (sufficient for the prime
α_p floor, with the factor-4 slack of `hp1_169`'s proof) is
`|E_y| ≥ (1/(17·Dd⁴))·N = 16·N/(17·Mdbl⁴)` (using `Mdbl = 2·Dd`).
The guaranteed tau-bound is below this needed floor by the exact factor
`16·(2*K)^(s+1)` (`tau_bound_lt_floor210` below: the guaranteed bound
equals the floor bound divided by `16·(2*K)^(s+1)`, hence is `<` the floor
whenever `N > 0`; at `s = 0` the factor is `32·K`). Against the *sharp*
prime floor `α_p = |E_y|/p ≥ 1/(34·Mdbl⁴)` with `p ≤ 8N`, the guaranteed
prime density is `≥ 1/(136·Mdbl⁴·(2*K)^(s+1))`, below the floor by the
factor `4·(2*K)^(s+1)` (`8·K` at `s = 0`). **In neither form does the tau
floor meet the α floor, at any level.**

Diagonal: `|E_y| ≤ K` is closed without any density hypothesis
(`hp1_diag_166`). But `|E_y| > K` gives only `|E_y|/N > K/N`, which meets
the Dd floor only if `17·Dd⁴·K < N` fails in the wrong direction —
`diag_lt_floor210` below: `17·Dd⁴·K < N → K < (1/(17·Dd⁴))·N` (the floor
card exceeds the diagonal threshold), and in the produced regime
`kf^13 ≤ log N` (Sub83, from the ssv87 threshold export) while
`log(17·Dd⁴·K) = O(kf + log kf)` (`log_Mdbl_le_166`: `≤ 250·log kf + 700`
times 4, plus `363·kf + log 40`), so `17·Dd⁴·K ≪ N`: the interval
`(K, (1/(17·Dd⁴))·N)` of cardinalities is wide open. Hence:

> **The intermediate range is exactly what remains.** For a good extension
> `E_y` with `K < |E_y| < (1/(17·Dd⁴))·N`, neither the diagonal nor the
> Sub209/`hp1_169` prime route (any of its in-tree forms: `Mid167Hyp`
> — false, Sub179; `InitMid167Weak186` — Sub192 transport, same α floor)
> applies. The tau44 threshold at level `s+1` is weaker still by
> `(2*K)^s`.

Accordingly the exact remaining input is stated in two equivalent-sharpness
forms:
* `Hp1ForSubsets210 kf` (for `hRepProd210`): for every produced tuple and
  every `Ty ⊆ X''` with `8·exp(363·kf) < |(Ty.image f)|`,
  `|Ty.image f|²/(8·exp(363·kf)) ≤ midRepSum44 (Ty.image f)`.
  No density floor, no `hBnd`, no `InitMid167Weak186` — the conjunction of
  this with the diagonal *is* `midAvgExtRep44_core210`'s consumption.
* `Hp1Intermediate210 kf` (for `hRepProd210_sharp`): the same bound only
  in the intermediate range
  `8·exp(363·kf) < |(Ty.image f)| < (1/(17·(Dd kf)^4))·(N:ℝ)`,
  at the cost of additionally assuming `InitMid167Weak186`, `hk88`,
  `hk2`, and the ∀-tuple bound `hBnd210` (`∀ x ∈ X'', |x| ≤ N` at produced
  tuples; this bound is Sub209's `hP1prod` problem — it does not follow
  from `ssv87`+embedding exports for arbitrary hosts, cf. Sub193's diam
  discussion). Under those, the floor range is discharged by
  `hp1_extSet_of_floor210` and only the intermediate range is assumed.

No other hypothesis is used: in particular `hRepProd210` does not consume
`hk88`, `hk2`, `InitMid167Weak186`, `hBnd`, any density of `S`, or the
level-1 `hP1` bound for `S` (those appear only in the sharp/floor
decomposition and in the tau-bound lemmas, which are recorded to show the
gap is real, not assumed away).

## Deliverables

* `freiman_restrict210`, `image_filter_of_subset210`: Sub181's two
  restriction lemmas (renamed; proofs verbatim).
* `midAvgExtRep44_core210`: core181 generalized (stage condition replaced
  by the exact per-extension bound).
* `hp1_of_floor_prime210` (`hp1_subset_of_floor210` is its `Ty ⊆ X''`
  corollary `hp1_subset_of_X210`), `hp1_extSet_of_floor210`:
  hp1-for-subsets under the Dd-density floor, modulo
  `InitMid167Weak186` + `hk88` + `hk2` + `hBnd` on the subset.
* `tau44_succ210`, `tau1Canon_ge_density210`, `card_ext_ge210`,
  `tau_bound_lt_floor210`, `diag_lt_floor210`: the floor computation.
* `Hp1ForSubsets210`, `Hp1Intermediate210`: the exact remaining inputs.
* `hRepProd210_tuple`, `hRepProd210` (∀-form, CountingInput204 shape),
  `hRepProd210_sharp_tuple`, `hRepProd210_sharp`.

Remaining hypotheses (verbatim in the statements): `Hp1ForSubsets210 kf`
for `hRepProd210`; `InitMid167Weak186`, `(2:ℝ)^88 ≤ (kf:ℝ)`, `2 ≤ kf`,
`hBnd210`, `Hp1Intermediate210 kf` for `hRepProd210_sharp`.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub210HRepProd

/-! ## Part 1: restriction lemmas (Sub181, renamed) -/

/-- Freiman order-2 iso restricts to subsets (image = subset's image).
Verbatim Sub181 `freiman_restrict181`. -/
theorem freiman_restrict210 {N : ℕ} [NeZero N] {X'' Xext : Finset ℤ}
    {f : ℤ → ZMod N} (hsub : Xext ⊆ X'')
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    IsAddFreimanIso 2 (↑Xext : Set ℤ) (↑(Xext.image f) : Set (ZMod N)) f := by
  have hsubSet : (↑Xext : Set ℤ) ⊆ (↑X'' : Set ℤ) :=
    Finset.coe_subset.mpr hsub
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact Finset.mem_coe.mpr
      (Finset.mem_image_of_mem f (Finset.mem_coe.mp hx))
  · exact hf.bijOn.injOn.mono hsubSet
  · intro b hb
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact ⟨x, Finset.mem_coe.mpr hx, hfx⟩
  · intro s t hs ht hscard tcard
    exact hf.map_sum_eq_map_sum (fun x hx => hsubSet (hs hx))
      (fun x hx => hsubSet (ht hx)) hscard tcard

/-- The preimage filter of `E ⊆ X''.image f` maps back onto `E`.
Verbatim Sub181 `image_filter_of_subset181`. -/
theorem image_filter_of_subset210 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N} {E : Finset (ZMod N)} (hE : E ⊆ X''.image f) :
    (X''.filter (fun x => f x ∈ E)).image f = E := by
  ext a
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨_hxX, hxE⟩, rfl⟩
    exact hxE
  · intro ha
    obtain ⟨x, hxX, hfx⟩ := Finset.mem_image.mp (hE ha)
    exact ⟨x, ⟨hxX, by rw [hfx]; exact ha⟩, hfx⟩

/-! ## Part 2: generalized core (what core181 consumes, exactly) -/

/-- **Generalized core (`midAvgExtRep44_core210`).** `MidAvgExtRep44` at
denominator `K` (in `(K,1,0)` form) from the exact per-extension
consumption of `midAvgExtRep44_core181`: for every good successor-level
`y`, either `|Ext(y)| ≤ K` (diagonal) or the midpoint bound
`|Ext(y)|²/K ≤ midRepSum44 (Ext(y))`. No stage condition, no Freiman
iso, no tuple data is consumed here. -/
theorem midAvgExtRep44_core210 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ1 K : ℝ} (hK : 0 < K)
    (hExt : ∀ s (y : Fin (s + 1) → ZMod N),
      y ∈ goodPrefixes S (Sub44Propagation.tau44 τ1 K) (s + 1) →
      ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) ≤ K ∨
      (((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) ^ 2 / K
        ≤ Sub44Propagation.midRepSum44
          (Sub38ExtensionEnergy.extSet38 S (s + 1) y)) :
    Sub59MidAvgExt.MidAvgExtRep44 S τ1 K 1 0 := by
  intro s y hy
  simp only [pow_zero, mul_one] at hy ⊢
  rcases hExt s y hy with hsmall | hbound
  · exact Sub166AssemblyScale.hp1_diag_166 hK hsmall
  · exact hbound

/-! ## Part 3: hp1 for subsets under the Dd-density floor (prime route)

Adaptation of `Sub192WeakDenom.hp1_169_from_init_weak`
(`Sub192WeakDenom.lean:548-641`) with `X''` replaced by an arbitrary
`Ty : Finset ℤ`: the `Xp`-tuple hypotheses are dropped (they are not
consumed by the prime proof except for nonemptiness, assumed directly
as `hTyne`); Freiman is assumed on `Ty` itself (`hfTy`), and `hBnd` on
`Ty`. -/

/-- **hp1 for an arbitrary subset under the Dd-density floor**
(prime-transfer form of `hp1_169_from_init_weak` for `Ty` in place of
`X''`): `InitMid167Weak186`, `2^88 ≤ kf`, `2 ≤ kf`, Freiman on `Ty`,
`|x| ≤ N` on `Ty`, `Ty.Nonempty`, `Odd N`, and
`(1/(17·(Dd kf)⁴))·N ≤ |Ty.image f|` imply the exp-denominator bound.
Proof verbatim from `hp1_169_from_init_weak` modulo the dropped unused
tuple hypotheses. -/
theorem hp1_of_floor_prime210 {N kf : ℕ} [NeZero N] {Ty : Finset ℤ}
    {f : ℤ → ZMod N}
    (hInitMid167Weak186 : Sub192WeakDenom.InitMid167Weak186)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hTyne : Ty.Nonempty)
    (hfTy : IsAddFreimanIso 2 (↑Ty : Set ℤ) (↑(Ty.image f) : Set (ZMod N)) f)
    (hNodd : Odd N)
    (hBndTy : ∀ x ∈ Ty, |x| ≤ (N : ℤ))
    (hdensityDdTy : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((Ty.image f).card : ℝ)) :
    ((Ty.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (Ty.image f) := by
  have hNpos : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  obtain ⟨p, hpprime, hpgt, hple⟩ :=
    Sub166AssemblyScale.prime_exists_166 N hNpos
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hpB : 4 * (N : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
  obtain ⟨hmid, hcard⟩ := Sub166AssemblyScale.midRepSum44_transfer_prime_166
    hfTy hBndTy hpB
  have hS'card : (Ty.image (fun x : ℤ => (x : ZMod p))).card
      = (Ty.image f).card := hcard.symm
  have hS'ne : (Ty.image (fun x : ℤ => (x : ZMod p))).Nonempty := by
    have hc := Sub166AssemblyScale.card_image_cast_166 hBndTy hpB
    have hcpos : 0 < (Ty.image (fun x : ℤ => (x : ZMod p))).card := by
      rw [hc]
      exact Finset.card_pos.mpr hTyne
    exact Finset.card_pos.mp hcpos
  have hS'leN : ((Ty.image (fun x : ℤ => (x : ZMod p))).card : ℝ) ≤ (N : ℝ) := by
    rw [hS'card]
    have h := Finset.card_le_univ (Ty.image f)
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hα'le : ((Ty.image (fun x : ℤ => (x : ZMod p))).card : ℝ) / (p : ℝ)
      ≤ 1 / 2 := by
    rw [div_le_iff₀ hpposR]
    have hpgtR : (4 : ℝ) * (N : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
    linarith [hS'leN, hpgtR, hNposR.le]
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd (by omega))
  have hα'floor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ ((Ty.image (fun x : ℤ => (x : ZMod p))).card : ℝ) / (p : ℝ) := by
    rw [hS'card]
    have hp_le8N : (p : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hple
    have hsnn : (0 : ℝ) ≤ ((Ty.image f).card : ℝ) := Nat.cast_nonneg _
    have hstep1 : ((Ty.image f).card : ℝ) / (8 * (N : ℝ))
        ≤ ((Ty.image f).card : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_left hsnn hpposR hp_le8N
    refine le_trans ?_ hstep1
    have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [hMdblEq]
    have h8Npos : (0 : ℝ) < 8 * (N : ℝ) := mul_pos (by norm_num) hNposR
    rw [le_div_iff₀ h8Npos]
    have hsN : (N : ℝ)
        ≤ ((Ty.image f).card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_right hdensityDdTy
        (show (0 : ℝ) ≤ 17 * (Sub69MdblBound.Dd kf) ^ 4 by positivity)
      have hne : (17 * (Sub69MdblBound.Dd kf) ^ 4 : ℝ) ≠ 0 :=
        (mul_pos (by norm_num) (pow_pos hDdpos 4)).ne'
      have heq : ((1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ))
          * (17 * (Sub69MdblBound.Dd kf) ^ 4) = (N : ℝ) := by
        field_simp
      rwa [heq] at hmul
    have hDd4pos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ 4 := pow_pos hDdpos 4
    have heq2 : (1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4)) * (8 * (N : ℝ))
        = (8 * (N : ℝ)) / (544 * (Sub69MdblBound.Dd kf) ^ 4) := by
      have hne : ((Sub69MdblBound.Dd kf) ^ 4 : ℝ) ≠ 0 := hDd4pos.ne'
      field_simp
      ring
    rw [heq2, div_le_iff₀ (by positivity : (0 : ℝ)
      < 544 * (Sub69MdblBound.Dd kf) ^ 4)]
    calc (8 : ℝ) * (N : ℝ)
        ≤ 8 * (((Ty.image f).card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4)) :=
          mul_le_mul_of_nonneg_left hsN (by norm_num)
      _ = ((Ty.image f).card : ℝ) * (136 * (Sub69MdblBound.Dd kf) ^ 4) := by
          ring
      _ ≤ ((Ty.image f).card : ℝ) * (544 * (Sub69MdblBound.Dd kf) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith [hDd4pos.le]) hsnn
  have hprime := Sub192WeakDenom.hp1_prime169_from_init_weak
    hInitMid167Weak186 hS'ne hk88 hk2 hα'le hα'floor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at hprime
  exact Sub166AssemblyScale.hp1_166_of_prime hfTy hBndTy hpB hprime

/-- **hp1 for subsets `Ty ⊆ X''` under the Dd-density floor**: Freiman
and `hBnd` restrict from `X''` to `Ty` (`freiman_restrict210`, subset
monotonicity); the rest is `hp1_of_floor_prime210`. -/
theorem hp1_subset_of_X210 {N kf : ℕ} [NeZero N] {X'' Ty : Finset ℤ}
    {f : ℤ → ZMod N}
    (hInitMid167Weak186 : Sub192WeakDenom.InitMid167Weak186)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hTySub : Ty ⊆ X'') (hTyne : Ty.Nonempty)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNodd : Odd N)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensityDdTy : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((Ty.image f).card : ℝ)) :
    ((Ty.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (Ty.image f) :=
  hp1_of_floor_prime210 hInitMid167Weak186 hk88 hk2 hTyne
    (freiman_restrict210 hTySub hf) hNodd
    (fun x hx => hBnd x (hTySub hx)) hdensityDdTy

/-- **hp1 for an extension set meeting the Dd floor**: if
`(1/(17·(Dd kf)⁴))·N ≤ |Ext(y)|`, then the exp-denominator bound holds
for `Ext(y)` itself (via its preimage `X''.filter (· ∈ Ext(y))`, whose
`f`-image is `Ext(y)` by `image_filter_of_subset210`). -/
theorem hp1_extSet_of_floor210 {N kf s : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N} {y : Fin (s + 1) → ZMod N}
    (hInitMid167Weak186 : Sub192WeakDenom.InitMid167Weak186)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNodd : Odd N)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hfloor : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)) :
    (((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44
        (Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y) := by
  have hNpos : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd (by omega))
  have hfloorpos : (0 : ℝ)
      < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
    mul_pos (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNposR
  have hEposR : (0 : ℝ)
      < ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ) :=
    lt_of_lt_of_le hfloorpos hfloor
  have hEne : (Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hEposR)
  have himg := image_filter_of_subset210 (X'' := X'') (f := f)
    (E := Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y)
    (Sub38ExtensionEnergy.extSet38_subset (X''.image f) (s + 1) y)
  have hTyne : (X''.filter
      (fun x => f x ∈ Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y)).Nonempty := by
    obtain ⟨a, ha⟩ := hEne
    rw [← himg] at ha
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp ha
    exact ⟨x, hx⟩
  have hb := hp1_subset_of_X210 hInitMid167Weak186 hk88 hk2
    (Finset.filter_subset _ _) hTyne hf hNodd hBnd (by rwa [himg])
  rwa [himg] at hb

/-! ## Part 4: the floor computation (tau bound vs. α floor vs. diagonal) -/

/-- `tau44 τ₁ K (s+1) = τ₁ / (2*K)^s` (definition, `s+1-1 = s`). -/
theorem tau44_succ210 (τ1 K : ℝ) (s : ℕ) :
    Sub44Propagation.tau44 τ1 K (s + 1) = τ1 / (2 * K) ^ s := by
  simp [Sub44Propagation.tau44]

/-- Level-1 tau bound in density form: from the level-1 bound
`|S|²/K ≤ midRepSum44 S` and the Mdbl-density
`(1/(17·(Mdbl kf)⁴))·N ≤ |S|`,
`N / (17·(Mdbl kf)⁴·(2*K)) ≤ tau1Canon S`. -/
theorem tau1Canon_ge_density210 {N kf : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {K : ℝ}
    (hS : 0 < S.card) (hK : 0 < K)
    (hLevel1 : ((S.card : ℝ)) ^ 2 / K ≤ Sub44Propagation.midRepSum44 S)
    (hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ)) :
    (N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4 * (2 * K))
      ≤ Sub57FinalAssembly.tau1Canon S := by
  have h2Kpos : (0 : ℝ) < 2 * K := mul_pos (by norm_num) hK
  have h1 := Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hS hK hLevel1
  have hdens' : (N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4) ≤ (S.card : ℝ) := by
    have heq2 : (N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)
        = (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) := by
      rw [div_eq_mul_inv, one_div, mul_comm]
    rw [heq2]
    exact hdensity
  have heq : (N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4 * (2 * K))
      = ((N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) / (2 * K) := by
    rw [div_div]
  refine le_trans ?_ h1
  rw [heq]
  exact (div_le_div_iff_of_pos_right h2Kpos).mpr hdens'

/-- Good-prefix cardinality bound at level `s+1` in density form: for
`y ∈ goodPrefixes S (tau44 τ₁ K) (s+1)`, under the level-1 bound and
Mdbl-density of `S`,
`N / (17·(Mdbl kf)⁴·(2*K)^(s+1)) ≤ |Ext(y)|`. -/
theorem card_ext_ge210 {N kf s : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {K : ℝ} {y : Fin (s + 1) → ZMod N}
    (hS : 0 < S.card) (hK : 0 < K)
    (hLevel1 : ((S.card : ℝ)) ^ 2 / K ≤ Sub44Propagation.midRepSum44 S)
    (hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ))
    (hy : y ∈ goodPrefixes S (Sub44Propagation.tau44
      (Sub57FinalAssembly.tau1Canon S) K) (s + 1)) :
    (N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4 * (2 * K) ^ (s + 1))
      ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
  have h2Kpos : (0 : ℝ) < 2 * K := mul_pos (by norm_num) hK
  have hτ1ge := tau1Canon_ge_density210 hS hK hLevel1 hdensity
  have hgood := Sub44Propagation.tau44_succ_le_card_extSet38_of_mem_goodPrefixes hy
  rw [tau44_succ210] at hgood
  have hdiv : ((N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4 * (2 * K)))
        / (2 * K) ^ s
      ≤ (Sub57FinalAssembly.tau1Canon S) / (2 * K) ^ s :=
    (div_le_div_iff_of_pos_right (pow_pos h2Kpos s)).mpr hτ1ge
  have heq : ((N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4 * (2 * K)))
        / (2 * K) ^ s
      = (N : ℝ) / (17 * (Sub69MdblBound.Mdbl kf) ^ 4 * (2 * K) ^ (s + 1)) := by
    rw [div_div, pow_succ]
    congr 1
    ring
  rw [heq] at hdiv
  exact le_trans hdiv hgood

/-- **The gap, exactly**: the guaranteed tau-bound
`N / (17·Mdbl⁴·(2*K)^(s+1))` (with `K = 8·exp(363·kf)`) equals the
Dd-floor cardinal `(1/(17·Dd⁴))·N` divided by `16·(2*K)^(s+1) > 1`;
hence it is **strictly below** the floor needed by
`hp1_subset_of_floor210`, at every level `s` (factor `32·K` at `s = 0`).
So `goodPrefixes` membership + level-1 + density of `S` never imply the
α/Dd floor for `Ext(y)`. -/
theorem tau_bound_lt_floor210 {kf : ℕ} (hk1 : 1 ≤ kf) {Nr : ℝ} (hNr : 0 < Nr)
    (s : ℕ) :
    Nr / (17 * (Sub69MdblBound.Mdbl kf) ^ 4
        * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1))
      < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * Nr := by
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
    Real.one_le_exp (by positivity)
  have h2K : (16 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by linarith
  have hpow1 : (1 : ℝ) ≤ (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) :=
    one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))))
  have hfactor : (1 : ℝ)
      < 16 * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := by
    calc (1 : ℝ) ≤ (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := hpow1
      _ < 16 * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := by
        have hpos : (0 : ℝ)
            < (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := by positivity
        linarith
  have hfloorpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * Nr :=
    mul_pos (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNr
  have heq : Nr / (17 * (Sub69MdblBound.Mdbl kf) ^ 4
        * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1))
      = ((1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * Nr)
        / (16 * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1)) := by
    have hM : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [hM]
    have hDdne : (Sub69MdblBound.Dd kf : ℝ) ≠ 0 := hDdpos.ne'
    have hKne : ((2 * (8 * Real.exp (363 * (kf : ℝ)))) : ℝ) ≠ 0 :=
      (mul_pos (by norm_num) hKpos).ne'
    field_simp
    ring
  rw [heq]
  exact div_lt_self hfloorpos hfactor

/-- **Diagonal vs. floor threshold**: if `17·Dd⁴·K < N` (with
`K = 8·exp(363·kf)`; this holds in the produced regime
`kf^13 ≤ log N`), then the diagonal threshold `K` is strictly below the
Dd-floor cardinal `(1/(17·Dd⁴))·N`, so the intermediate range
`(K, (1/(17·Dd⁴))·N)` is nonempty and is covered by neither mechanism. -/
theorem diag_lt_floor210 {kf : ℕ} (hk1 : 1 ≤ kf) {Nr : ℝ}
    (h : 17 * (Sub69MdblBound.Dd kf) ^ 4
        * (8 * Real.exp (363 * (kf : ℝ))) < Nr) :
    8 * Real.exp (363 * (kf : ℝ))
      < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * Nr := by
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hdenpos : (0 : ℝ) < 17 * (Sub69MdblBound.Dd kf) ^ 4 :=
    mul_pos (by norm_num) (pow_pos hDdpos 4)
  have heq : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * Nr
      = Nr / (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
    rw [one_div, div_eq_mul_inv, mul_comm]
  rw [heq, lt_div_iff₀ hdenpos]
  have e : (8 * Real.exp (363 * (kf : ℝ))) * (17 * (Sub69MdblBound.Dd kf) ^ 4)
      = 17 * (Sub69MdblBound.Dd kf) ^ 4
        * (8 * Real.exp (363 * (kf : ℝ))) := by ring
  rw [e]
  exact h

/-! ## Part 5: the exact remaining hp1-for-subsets inputs -/

/-- **Remaining input (`Hp1ForSubsets210`)**: for every produced tuple
(ssv87+embedding exports, verbatim `CountingInput204` hypotheses) and
every subset `Ty ⊆ X''` in the non-diagonal range
`8·exp(363·kf) < |(Ty.image f)|`, the exp-denominator midpoint bound.
This (with the diagonal) is exactly the per-extension consumption of
`midAvgExtRep44_core210` transported along
`(X''.filter (· ∈ E_y)).image f = E_y`. -/
def Hp1ForSubsets210 (kf : ℕ) : Prop :=
  ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
      (f : ℤ → ZMod N),
    Xp.Nonempty →
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
    X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
    ∀ Ty : Finset ℤ, Ty ⊆ X'' →
      (8 * Real.exp (363 * (kf : ℝ))) < ((Ty.image f).card : ℝ) →
      (((Ty.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (Ty.image f))

/-- **Remaining input, sharp form (`Hp1Intermediate210`)**: the same
bound only in the intermediate range
`8·exp(363·kf) < |(Ty.image f)| < (1/(17·(Dd kf)⁴))·N` — the range
covered by neither the diagonal `hp1_diag_166` nor the floor route
`hp1_subset_of_X210`. -/
def Hp1Intermediate210 (kf : ℕ) : Prop :=
  ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
      (f : ℤ → ZMod N),
    Xp.Nonempty →
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
    X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
    ∀ Ty : Finset ℤ, Ty ⊆ X'' →
      (8 * Real.exp (363 * (kf : ℝ))) < ((Ty.image f).card : ℝ) →
      ((Ty.image f).card : ℝ)
        < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) →
      (((Ty.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (Ty.image f))

/-! ## Part 6: assembly `hRepProd210` -/

/-- **`hRepProd210`, per-tuple form**: produced tuple (ssv87+embedding
exports, verbatim `CountingInput204` hypotheses) + hp1-for-subsets in
the non-diagonal range (`Hp1ForSubsets210` conclusion shape at this
tuple) gives `MidAvgExtRep44 … (8·exp(363·kf)) 1 0`. -/
theorem hRepProd210_tuple {kf N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hHp1Sub : ∀ Ty : Finset ℤ, Ty ⊆ X'' →
      (8 * Real.exp (363 * (kf : ℝ))) < ((Ty.image f).card : ℝ) →
      (((Ty.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (Ty.image f))) :
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) 1 0 := by
  apply midAvgExtRep44_core210 (by positivity)
  intro s y hy
  by_cases hsmall : ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)
      ≤ 8 * Real.exp (363 * (kf : ℝ))
  · exact Or.inl hsmall
  · push_neg at hsmall
    have himg := image_filter_of_subset210 (X'' := X'') (f := f)
      (E := Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y)
      (Sub38ExtensionEnergy.extSet38_subset (X''.image f) (s + 1) y)
    have hb := hHp1Sub
      (X''.filter (fun x =>
        f x ∈ Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y))
      (Finset.filter_subset _ _) (by rw [himg]; exact hsmall)
    rw [himg] at hb
    exact Or.inr hb

/-- **`hRepProd210` (main deliverable, ∀-form)**: from the single
remaining input `Hp1ForSubsets210 kf`, the hRep component of
`Sub204HostContra.CountingInput204 kf` (binder-for-binder: same
`(Xp, Dr, N, [NeZero N], X'', f)` and same seven tuple hypotheses in
the same order), at denominator `8·exp(363·kf)`, `M = 1`, `a = 0`. -/
theorem hRepProd210 {kf : ℕ} (hHp1 : Hp1ForSubsets210 kf) :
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
  exact hRepProd210_tuple hXpne hdouble hXsub hhalf hf hNbound hNodd
    (hHp1 Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd)

/-- **`hRepProd210`, sharp per-tuple form**: produced tuple +
`InitMid167Weak186` + `2^88 ≤ kf` + `2 ≤ kf` + `hBnd` on `X''` +
hp1-for-subsets only in the intermediate range. The floor range is
discharged by `hp1_extSet_of_floor210`, the diagonal range by
`hp1_diag_166` (inside `midAvgExtRep44_core210`). -/
theorem hRepProd210_sharp_tuple {kf N : ℕ} [NeZero N] {Xp X'' : Finset ℤ}
    {Dr : ℝ} {f : ℤ → ZMod N}
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hInitMid167Weak186 : Sub192WeakDenom.InitMid167Weak186)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hInter : ∀ Ty : Finset ℤ, Ty ⊆ X'' →
      (8 * Real.exp (363 * (kf : ℝ))) < ((Ty.image f).card : ℝ) →
      ((Ty.image f).card : ℝ)
        < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) →
      (((Ty.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (Ty.image f))) :
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) 1 0 := by
  apply midAvgExtRep44_core210 (by positivity)
  intro s y hy
  by_cases hsmall : ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)
      ≤ 8 * Real.exp (363 * (kf : ℝ))
  · exact Or.inl hsmall
  · push_neg at hsmall
    by_cases hfloor : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
        ≤ ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ)
    · exact Or.inr (hp1_extSet_of_floor210 hInitMid167Weak186 hk88 hk2 hf
        hNodd hBnd hfloor)
    · push_neg at hfloor
      have himg := image_filter_of_subset210 (X'' := X'') (f := f)
        (E := Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y)
        (Sub38ExtensionEnergy.extSet38_subset (X''.image f) (s + 1) y)
      have hb := hInter
        (X''.filter (fun x =>
          f x ∈ Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y))
        (Finset.filter_subset _ _) (by rw [himg]; exact hsmall)
        (by rw [himg]; exact hfloor)
      rw [himg] at hb
      exact Or.inr hb

/-- **`hRepProd210`, sharp ∀-form**: `InitMid167Weak186`, `hk88`, `hk2`,
the ∀-tuple bound `hBnd210` (verbatim `hBnd169` shape of
`Sub192WeakDenom.lean:665-674`, at free `kf`), and
`Hp1Intermediate210 kf` imply the `CountingInput204` hRep component
(binder-for-binder as in `hRepProd210`). -/
theorem hRepProd210_sharp {kf : ℕ}
    (hInitMid167Weak186 : Sub192WeakDenom.InitMid167Weak186)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hBnd210 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hInter : Hp1Intermediate210 kf) :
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
  exact hRepProd210_sharp_tuple hXpne hdouble hXsub hhalf hf hNbound hNodd
    hInitMid167Weak186 hk88 hk2
    (hBnd210 Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd)
    (hInter Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd)

end Erdos787Analytic.Sub210HRepProd

#print axioms Erdos787Analytic.Sub210HRepProd.freiman_restrict210
#print axioms Erdos787Analytic.Sub210HRepProd.image_filter_of_subset210
#print axioms Erdos787Analytic.Sub210HRepProd.midAvgExtRep44_core210
#print axioms Erdos787Analytic.Sub210HRepProd.hp1_of_floor_prime210
#print axioms Erdos787Analytic.Sub210HRepProd.hp1_subset_of_X210
#print axioms Erdos787Analytic.Sub210HRepProd.hp1_extSet_of_floor210
#print axioms Erdos787Analytic.Sub210HRepProd.tau44_succ210
#print axioms Erdos787Analytic.Sub210HRepProd.tau1Canon_ge_density210
#print axioms Erdos787Analytic.Sub210HRepProd.card_ext_ge210
#print axioms Erdos787Analytic.Sub210HRepProd.tau_bound_lt_floor210
#print axioms Erdos787Analytic.Sub210HRepProd.diag_lt_floor210
#print axioms Erdos787Analytic.Sub210HRepProd.hRepProd210_tuple
#print axioms Erdos787Analytic.Sub210HRepProd.hRepProd210
#print axioms Erdos787Analytic.Sub210HRepProd.hRepProd210_sharp_tuple
#print axioms Erdos787Analytic.Sub210HRepProd.hRepProd210_sharp
