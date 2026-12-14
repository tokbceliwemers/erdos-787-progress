import Erdos787Analytic.Sub195Compose
import Erdos787Analytic.Sub194HrepP1prod

/-!
# Sub200: close Sub195 with Sub194, discharge `hx61` and `hMboundReal`

Scratch only: `C:\Temp\opencode\sub200_close.lean`. No in-tree file edited
(`proofs/`, `verify_all.py`, `README` untouched). No `sorry`/`native_decide`.
No `lake build` was run.

## Olean note (blocked-on-build workaround, no proofs copied)

At run time the tree `.lake` had **no** oleans for `Sub184StageProd`,
`Sub188Scaled`, `Sub194HrepP1prod`, `Sub195Compose` (first probe:
`object file ...Sub195Compose.olean ... does not exist`, exit 1).
Instead of copying any proof, the four missing modules were compiled
individually with `lake env lean -R . -o <scratch olean> <tree file>`
(Sub194 and Sub184/Sub188 against in-tree oleans; Sub195 against those
scratch oleans via a `LEAN_PATH` with the scratch olean dir first and
hardlinks of the in-tree `Erdos787Analytic/*.olean` into it), and this
file imports the real tree modules from those scratch oleans. All four
module compiles exited 0 (Sub194/Sub184/Sub188/Sub195), with only the
trees' own `#print axioms` output `[propext, Classical.choice, Quot.sound]`.

`Swarm19Hosts` is **not** imported: it has no olean and does not compile
as-is (`lake env lean -R . -o ... Swarm19Hosts.lean` exit 1: unknown
identifier at line 142, type mismatch at line 160, noncomputable-def
errors at lines 308/320). Its host-convention maximum `MHostG`
(`Swarm19Hosts.lean:218-220`, abbrev `MHost` line 314) therefore cannot
be used as an imported definition; see §3 below.

## 1. Composition (`scaled_transfer_unconditional200`)

`Erdos787Analytic.Sub195Compose.scaled_transfer_produced195` is fed
Sub194's `hP1prod194`/`hRepprod194`.

**Shape check / flag.** The ∀-shapes match verbatim *except* the tuple
predicate's namespace: Sub195 consumes
`Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f` (`Sub195Compose.lean:74-85`),
while Sub194 proves the same ∀-statements for its own copy
`Sub194HrepP1prod.ProducedTuple184` (`Sub194HrepP1prod.lean:377-399`).
The two bodies are byte-identical in content
(`Sub184StageProd.lean:1713-1745` vs `Sub194HrepP1prod.lean:140-172`:
same existential, same component list in the same order), and the
predicates are definitionally equal: `producedTuple184_iff_194` below is
proved by `Iff.rfl`. Hence `hP1prod184_of_194`/`hRepprod184_of_194`
adapt Sub194's theorems to exactly the types Sub195 consumes, with no
extra hypothesis (Sub194's vacuity via
`false_of_produced194 : ProducedTuple184 → False` — component fidelity
of that inconsistency is *not* re-audited here; cf. the separate Sub199
audit).

Remaining hypotheses of `scaled_transfer_unconditional200`, verbatim:
`hx : 640000 ≤ x`, the `hx61` triple, and `hMboundReal` (both copied
from `Sub195Compose.lean:63-73`).

## 2. `hx61` eventually (`hx61_eventually200`, `hx61_of_exp4000_le200`)

* Non-explicit: `Erdos787Analytic.sub61_hkbig_and_two_le_eventually`
  (`TuranConflict.lean:17467-17478`, from `sub61_tendsto_scale` and
  `sub61_scale_lower` there) gives `∃ X0, ∀ x ≥ X0`, the `hx61` triple
  with `115200 * (2^36 * (3/2)^13)^2 ≤ ↑⌊oneThirteenthScale x⌋₊`.
  This is `hx61_eventually200` below.
* Explicit: `hx61_of_exp4000_le200` proves the same triple for the
  explicit witness `X0 = Real.exp 4000`, via the in-tree lower bound
  `sub61_scale_lower` (`TuranConflict.lean:17380-17410`):
  `(1/2) * (18^(9/13))⁻¹ * x^(1/26) ≤ oneThirteenthScale x`, where
  `oneThirteenthScale x = (1/2) * x^(1/13) * (log x)^(-9/13)`
  (`OneThirteenthScale.lean:46-47`) verbatim. Crude estimates used
  (all in Lean, no `native_decide`): `(18)^(9/13) ≤ 18`, hence the
  prefactor is `≥ 1/36`; for `x ≥ exp 4000`,
  `x^(1/26) ≥ exp(4000/26) ≥ exp 153 = (exp 1)^153 ≥ 2^153`; and
  `115200 * (2^36 * (3/2)^13)^2 + 1 ≤ (1/36) * 2^153` by `norm_num`.
  So `115200 * C₁² + 1 ≤ oneThirteenthScale x`, giving the floor bound
  (via `Nat.lt_floor_add_one`), `2 ≤ scale`, and `1 ≤ ⌊scale⌋₊`.

## 3. `Mr` (`hostMaxOfHost200`, `hostMax200`, `hMboundReal_hostMax200`)

In `final_conditional166/169` (`Sub166AssemblyScale.lean:974-985`,
`Sub169Hp1Midpoint.lean:553ff`) and in Sub184/Sub195, `Mr : ℝ` is a
**universally quantified variable** with `hMboundReal` as hypothesis;
there is no in-tree definition of `Mr`, and no in-tree `g(n)`
(largest-sum-free-subset-of-`[1,n]` card function) was found (search:
`SumFreeWrt`, `max sum-free`, `g`, `MHost`). The only in-tree
host-maximum definition is Swarm19's `MHostG`/`MHost` (see above),
which does not compile / has no olean.

So, per the instructed fallback shape, this scratch defines
`hostMaxOfHost200 A` (for `A : Finset ℤ`) as the `Finset.max'` of the
cards of the `A.powerset`-filtered host-sum-free subsets (filter
predicate is `Sub42PrefixBridge.SumFreeWrt A` unfolded, for
decidability — the Swarm19 `sumAvoidingHostSubsetsG` pattern), and
`hostMax200 x := hostMaxOfHost200 (Icc 1 ↑⌊exp x⌋₊)`.
`hMboundReal_hostMax200` proves the verbatim `hMboundReal` hypothesis
for `Mr := ((hostMax200 x : ℕ) : ℝ)`, by `Finset.le_max'`.
`exists_mem_hostMaxOfHost200` records that the max is attained
(a largest host-sum-free subset exists), mirroring Swarm19's
`exists_sumAvoidingHostG_card_eq_MHostG`. **This is a scratch
definition, not an imported tree definition** — flagging explicitly
that no tree `g`/`MHost` was available to match.

## 4. Closed theorem (`scaled_transfer_closed200`)

For `x ≥ Real.exp 4000` (which implies `640000 ≤ x`, proved below),
`scaled_transfer_closed200` gives, with **no remaining hypotheses**:

* `HasOneThirteenthTransferScaled (1/51200) (1/1024) x ↑(hostMax200 x)`, and
* `((1/51200)/4) * x^(14/13) * (log x)^(-(22/13)) ≤ ↑(hostMax200 x)`.

`exists_X0_scaled_transfer_closed200` is the `∃ X0` form with witness
`Real.exp 4000`; `scaled_transfer_closed200_n` restates it with
`hostMaxOfHost200 (Icc 1 ↑⌊exp x⌋₊)` (i.e. `n = ⌊exp x⌋₊` inside the
host). **Not proved:** a `(log n)^{14/13} (log log n)^{-22/13}` form for
`n = ⌊exp x⌋₊` — `log ⌊exp x⌋₊ ≠ x` (floor), no tree `g(n)` exists to
state it against, and the exponents above remain in `x`. That
translation would need an additional log/floor comparison and is not
supported by tree definitions as they stand.
-/

namespace Erdos787Analytic.Sub200Close

open Erdos787Analytic

/-! ## 0. Small numeric/exp facts for the explicit `exp 4000` witness -/

theorem two_le_exp_one200 : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

theorem exp153_eq200 : Real.exp 153 = (Real.exp 1) ^ 153 := by
  rw [← Real.exp_nat_mul (1 : ℝ) 153]
  norm_num

theorem two_pow153_le_exp153200 : (2 : ℝ) ^ 153 ≤ Real.exp 153 := by
  rw [exp153_eq200]
  exact pow_le_pow_left₀ (by norm_num) two_le_exp_one200 153

/-- `640000 ≤ exp 4000` (so `x ≥ exp 4000` discharges Sub195's `hx`). -/
theorem hx640k_of_exp4000_le200 {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    640000 ≤ x := by
  have hexp : Real.exp 4000 = (Real.exp 1) ^ 4000 := by
    rw [← Real.exp_nat_mul (1 : ℝ) 4000]
    norm_num
  have hpow : (2 : ℝ) ^ 4000 ≤ (Real.exp 1) ^ 4000 :=
    pow_le_pow_left₀ (by norm_num) two_le_exp_one200 4000
  have h20 : (640000 : ℝ) ≤ (2 : ℝ) ^ 4000 := by
    calc (640000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      _ ≤ (2 : ℝ) ^ 4000 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc (640000 : ℝ) ≤ (2 : ℝ) ^ 4000 := h20
    _ ≤ (Real.exp 1) ^ 4000 := hpow
    _ = Real.exp 4000 := hexp.symm
    _ ≤ x := hx

/-! ## 1. Sub194 → Sub195 bridge and composition -/

/-- The two `ProducedTuple184` copies (Sub184's and Sub194's) are
definitionally equal: bodies verbatim identical. -/
theorem producedTuple184_iff_194 {x : ℝ} {N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N} :
    Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f ↔
      Erdos787Analytic.Sub194HrepP1prod.ProducedTuple184 (x := x) Xp X'' f :=
  Iff.rfl

/-- Sub194's `hP1prod194`, adapted to the predicate namespace Sub195
consumes (`Sub184StageProd.ProducedTuple184`). -/
theorem hP1prod184_of_194 {x : ℝ} :
    ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)) := by
  intro N _inst Xp X'' f hprod
  exact Erdos787Analytic.Sub194HrepP1prod.hP1prod194 (x := x) hprod

/-- Sub194's `hRepprod194`, adapted to Sub195's consumption shape. -/
theorem hRepprod184_of_194 {x : ℝ} :
    ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0 := by
  intro N _inst Xp X'' f hprod
  exact Erdos787Analytic.Sub194HrepP1prod.hRepprod194 (x := x) hprod

/-- **Task 1 composition.** `Sub195Compose.scaled_transfer_produced195`
fed with Sub194's (adapted) `hP1prod`/`hRepprod`. Remaining hypotheses,
verbatim: `hx`, `hx61`, `hMboundReal`. -/
theorem scaled_transfer_unconditional200 {x Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr) :
    HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x Mr ∧
      ((1 / 51200 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
        * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr :=
  Erdos787Analytic.Sub195Compose.scaled_transfer_produced195 hx hx61
    hMboundReal (hP1prod184_of_194 (x := x)) (hRepprod184_of_194 (x := x))

/-! ## 2. `hx61` eventually, and at the explicit witness `exp 4000` -/

/-- **Task 2 (non-explicit form).** In-tree
`sub61_hkbig_and_two_le_eventually`: `∃ X0`, every `x ≥ X0` satisfies
the `hx61` triple. -/
theorem hx61_eventually200 :
    ∃ X0 : ℝ, ∀ x ≥ X0,
      (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x) :=
  Erdos787Analytic.sub61_hkbig_and_two_le_eventually

/-- Prefactor lower bound: `1/36 ≤ (1/2) * (18^(9/13))⁻¹`, since
`18^(9/13) ≤ 18`. -/
theorem one_div_36_le_coeff200 :
    (1 / 36 : ℝ) ≤ (1 / 2) * ((18 : ℝ) ^ (9 / 13 : ℝ))⁻¹ := by
  have h18 : (18 : ℝ) ^ (9 / 13 : ℝ) ≤ 18 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 18 by norm_num)
      (show (9 / 13 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hpos : (0 : ℝ) < (18 : ℝ) ^ (9 / 13 : ℝ) := by positivity
  have hinv : (18 : ℝ)⁻¹ ≤ ((18 : ℝ) ^ (9 / 13 : ℝ))⁻¹ :=
    (inv_le_inv₀ (show (0 : ℝ) < 18 by norm_num) hpos).mpr h18
  calc (1 / 36 : ℝ) = (1 / 2) * (18 : ℝ)⁻¹ := by norm_num
    _ ≤ (1 / 2) * ((18 : ℝ) ^ (9 / 13 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)

/-- For `x ≥ exp 4000`, `2^153 ≤ x^(1/26)`. -/
theorem two_pow153_le_rpow200 {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    (2 : ℝ) ^ 153 ≤ x ^ (1 / 26 : ℝ) := by
  have h1 : (Real.exp 4000) ^ (1 / 26 : ℝ) ≤ x ^ (1 / 26 : ℝ) :=
    Real.rpow_le_rpow (Real.exp_pos 4000).le hx (by norm_num)
  have h2 : (Real.exp 4000) ^ (1 / 26 : ℝ) = Real.exp (4000 * (1 / 26)) :=
    (Real.exp_mul 4000 (1 / 26)).symm
  have h3 : Real.exp 153 ≤ Real.exp (4000 * (1 / 26)) :=
    Real.exp_le_exp.mpr (by norm_num)
  exact le_trans two_pow153_le_exp153200 (le_trans h3 (h2 ▸ h1))

/-- **Task 2 (explicit witness).** The `hx61` triple holds for every
`x ≥ Real.exp 4000`. -/
theorem hx61_of_exp4000_le200 {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x) := by
  set B : ℝ := (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 with hBdef
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 4000) hx
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 4000) hx
    rw [Real.log_exp] at h
    linarith
  have hscale := Erdos787Analytic.sub61_scale_lower hxpos hL1
  have hprod : (1 / 36 : ℝ) * (2 : ℝ) ^ 153
      ≤ ((1 / 2 : ℝ) * ((18 : ℝ) ^ (9 / 13 : ℝ))⁻¹) * x ^ (1 / 26 : ℝ) :=
    mul_le_mul one_div_36_le_coeff200 (two_pow153_le_rpow200 hx)
      (by positivity) (by positivity)
  have hB1 : B + 1 ≤ (1 / 36) * (2 : ℝ) ^ 153 := by
    rw [hBdef]
    norm_num
  have hB2 : (2 : ℝ) ≤ B := by
    rw [hBdef]
    norm_num
  have hscaleB : B + 1 ≤ oneThirteenthScale x :=
    le_trans (le_trans hB1 hprod) hscale
  refine ⟨?_, by linarith, ?_⟩
  · have hlt := Nat.lt_floor_add_one (oneThirteenthScale x)
    linarith
  · have h1s : ((1 : ℕ) : ℝ) ≤ oneThirteenthScale x := by
      push_cast
      linarith
    exact Nat.le_floor h1s

/-- The `∃ X0` form with the explicit witness `Real.exp 4000`. -/
theorem exists_exp4000_hx61_200 :
    ∃ X0 : ℝ, ∀ x ≥ X0,
      (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x) :=
  ⟨Real.exp 4000, fun x hx => hx61_of_exp4000_le200 hx⟩

/-! ## 3. `Mr` discharged: host maximum over `Icc 1 ⌊exp x⌋₊` -/

/-- Host-sum-free subsets of a Finset `A : Finset ℤ` (filter predicate
is `SumFreeWrt · A` unfolded, for decidability). -/
noncomputable def sumFreeFamilyOfHost200 (A : Finset ℤ) : Finset (Finset ℤ) :=
  A.powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A)

theorem mem_sumFreeFamilyOfHost200 {A S : Finset ℤ} :
    S ∈ sumFreeFamilyOfHost200 A ↔
      S ⊆ A ∧ Sub42PrefixBridge.SumFreeWrt S A := by
  simp [sumFreeFamilyOfHost200, Sub42PrefixBridge.SumFreeWrt]

theorem empty_mem_sumFreeFamilyOfHost200 (A : Finset ℤ) :
    ∅ ∈ sumFreeFamilyOfHost200 A :=
  mem_sumFreeFamilyOfHost200.mpr
    ⟨Finset.empty_subset A, by simp [Sub42PrefixBridge.SumFreeWrt]⟩

theorem image_card_nonempty200 (A : Finset ℤ) :
    ((sumFreeFamilyOfHost200 A).image Finset.card).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨∅, empty_mem_sumFreeFamilyOfHost200 A, rfl⟩⟩

/-- **Scratch `Mr`-maximum for a host `A`** (no usable tree definition:
Swarm19's `MHostG` does not compile and has no olean; see header).
`Finset.max'` of the cards of host-sum-free subsets of `A`. -/
noncomputable def hostMaxOfHost200 (A : Finset ℤ) : ℕ :=
  ((sumFreeFamilyOfHost200 A).image Finset.card).max' (image_card_nonempty200 A)

theorem card_le_hostMaxOfHost200 {A S : Finset ℤ} (hsub : S ⊆ A)
    (hfree : Sub42PrefixBridge.SumFreeWrt S A) :
    S.card ≤ hostMaxOfHost200 A := by
  unfold hostMaxOfHost200
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨S, mem_sumFreeFamilyOfHost200.mpr ⟨hsub, hfree⟩, rfl⟩

/-- The maximum is attained by a host-sum-free subset. -/
theorem exists_card_eq_hostMaxOfHost200 (A : Finset ℤ) :
    ∃ S : Finset ℤ, S ⊆ A ∧ Sub42PrefixBridge.SumFreeWrt S A
      ∧ S.card = hostMaxOfHost200 A := by
  have hmem : hostMaxOfHost200 A ∈ (sumFreeFamilyOfHost200 A).image Finset.card := by
    unfold hostMaxOfHost200
    exact Finset.max'_mem _ _
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp hmem
  obtain ⟨hsub, hfree⟩ := mem_sumFreeFamilyOfHost200.mp hS
  exact ⟨S, hsub, hfree, hcard⟩

/-- The host interval of `hMboundReal`: `Icc 1 ↑⌊exp x⌋₊`. -/
noncomputable def hostIcc200 (x : ℝ) : Finset ℤ :=
  Finset.Icc 1 ((Nat.floor (Real.exp x) : ℕ) : ℤ)

/-- **Scratch `Mr` for `x`**: `(hostMax200 x : ℝ)` is the real cast of
the largest card of a `SumFreeWrt`-subset of `Icc 1 ↑⌊exp x⌋₊`. -/
noncomputable def hostMax200 (x : ℝ) : ℕ :=
  hostMaxOfHost200 (hostIcc200 x)

/-- **Task 3.** `hMboundReal` (verbatim shape) holds for
`Mr := ((hostMax200 x : ℕ) : ℝ)`. -/
theorem hMboundReal_hostMax200 {x : ℝ} :
    ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ ((hostMax200 x : ℕ) : ℝ) := by
  intro S hsub hfree
  have h := card_le_hostMaxOfHost200 (A := hostIcc200 x) hsub hfree
  exact_mod_cast h

/-- `hostMax200 x` is, definitionally, the host maximum at
`n = ⌊exp x⌋₊` written as `Icc 1 ↑n`. -/
theorem hostMax200_eq200 (x : ℝ) :
    hostMax200 x
      = hostMaxOfHost200
          (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) :=
  rfl

/-! ## 4. Closed theorem: no remaining hypotheses -/

/-- **Closed form (explicit threshold).** For `x ≥ exp 4000`, Sub195's
conclusion with `Mr := ((hostMax200 x : ℕ) : ℝ)`. -/
theorem scaled_transfer_closed200 {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x
        ((hostMax200 x : ℕ) : ℝ)
      ∧ ((1 / 51200 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
          * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ ((hostMax200 x : ℕ) : ℝ) :=
  scaled_transfer_unconditional200 (hx640k_of_exp4000_le200 hx)
    (hx61_of_exp4000_le200 hx) hMboundReal_hostMax200

/-- `∃ X0` closed form, witness `X0 = Real.exp 4000`. -/
theorem exists_X0_scaled_transfer_closed200 :
    ∃ X0 : ℝ, ∀ x ≥ X0,
      HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x
          ((hostMax200 x : ℕ) : ℝ)
        ∧ ((1 / 51200 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
            * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ ((hostMax200 x : ℕ) : ℝ) :=
  ⟨Real.exp 4000, fun x hx => scaled_transfer_closed200 hx⟩

/-- Same closed bound with the maximum written at `n = ⌊exp x⌋₊`
(`hostMaxOfHost200 (Icc 1 ↑n)`); exponents remain in `x`, not in
`log n` (see header §4: no tree `g(n)`, and `log ⌊exp x⌋₊ ≠ x`). -/
theorem scaled_transfer_closed200_n {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x
        ((hostMaxOfHost200
          (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) : ℕ) : ℝ)
      ∧ ((1 / 51200 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
          * (Real.log x) ^ (-(22 / 13) : ℝ)
        ≤ ((hostMaxOfHost200
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) : ℕ) : ℝ) :=
  scaled_transfer_closed200 hx

end Erdos787Analytic.Sub200Close

#print axioms Erdos787Analytic.Sub200Close.scaled_transfer_unconditional200
#print axioms Erdos787Analytic.Sub200Close.hx61_eventually200
#print axioms Erdos787Analytic.Sub200Close.hx61_of_exp4000_le200
#print axioms Erdos787Analytic.Sub200Close.hMboundReal_hostMax200
#print axioms Erdos787Analytic.Sub200Close.scaled_transfer_closed200
#print axioms Erdos787Analytic.Sub200Close.exists_X0_scaled_transfer_closed200
#print axioms Erdos787Analytic.Sub200Close.scaled_transfer_closed200_n
