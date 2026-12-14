import Erdos787Analytic.Sub245Dense
import Erdos787Analytic.Sub242InitFirst
import Erdos787Analytic.Sub161HstepDischarge
import Erdos787Analytic.Sub196InitCases

/-!
# Sub249: reachable traces — dense weak form, refined-class midpoint lemma,
# and a conditional proof under an explicit per-class principal hypothesis

Scratch only: `C:\Temp\opencode\sub249_reachdense.lean`
(+ `sub249_numeric.py`).  Built against in-tree oleans (Sub245Dense,
Sub243TraceAlt, Sub242InitFirst, Sub168Iteration162, Sub161HstepDischarge,
Sub196InitCases, Sub219ModelSq chain); no in-tree file edited.  Verify with
`lake env lean C:\Temp\opencode\sub249_reachdense.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Verdict (deliverable (i)-conditional + exact obstruction)

1. **Numerics** (`sub249_numeric.py`, exact complex-norm Bohr condition,
   `P40` = ordered midpoint pairs in `ZMod p`): no reachable-shape
   counterexample.  Minimum ratio `P40(Tr)/(|Tr|²β/Dalt196(d))` over the
   prescribed adversaries (random, greedy-swap steepest, val-window,
   level-set arcs, θ-edge, centred and translated):
   `≥742` (`d=1`, `p=10007`, `ρ₀=1/84`, `|B|=37`, all `k∈{1,3336,7,1429}`,
   `β∈{0.51,0.6,0.75,0.9}`; digit-restricted sets are infeasible at these
   densities, `|B∩digit|/|B|≤0.216`), `≥6.3·10⁵` (`d=2`, `ρ₀=1/126`;
   best `k₂` in `2..2999` is `k₂=2`, `|B|=13` at `p=10007`, `127` at
   `p=100003`), and `≥9.9·10⁸` (`d=3` spot, `p=100003`, `|B|=63`).
   Threshold shape (`d=2`, `β=0.01,0.1`): ratio `≥1.7·10⁶`.
   `IntMid(B)/|B|² = P40(B)/|B|² ≈ 0.500` in every case.
   At these scales the ratio is already forced by the diagonal
   `P40≥|Tr|` since `|Tr|≪Dalt196(d)`; the proof attempt below addresses
   the remaining large-`p` shape.

2. **Correction to the proposed refined-class lemma.**  With
   `m'γ(a)=⌊kγ·val(a−zγ)/p⌋₊` (`val∈[0,p)`) and signed `θγ`, the claim
   "`m'` mod 4 equal + `val` mod 2 equal ⇒ midpoint in `B`" is **false**:
   `p=10007`, `kγ=1`, `zγ=0`, `a=p−1`, `b=2` have `m'=0` for both, equal
   `val` parity (both even), `θa=−1/p`, `θb=2/p`, but
   `(a+b)/2=5004` has `γ(mid)=exp(2πi·5004/p)≈−1∉B`.
   The sign is governed by `qγ(a)=(kγ·val−uγ(a))/p∈ℤ` where
   `uγ(a)` is the signed representative of `kγ·val(a−zγ) mod p`:
   `γ(mid−zγ)=(−1)^{qγ(a)+qγ(b)}exp(πi(θa+θb))`, so the correct class is
   **`qγ mod 2` equal + `valγ` mod 2 equal** (4 options per character,
   `≤4^d` classes, better than the proposed `8^d`).  This corrected lemma
   is proved below (`theta_midpoint249`, `midpoint_mem_B249`), including
   the half-step side conditions (see §4).

3. **`Reach249`** (§3): inductive reachable-trace predicate from the
   `hstep161_discharge` successor forms verbatim — sector/spec are the
   same filter step `B'=B.filter(z−y∈bohrSet{ψ}(radius160 Γ₀ Γ/2))`,
   `Γ'=insert ψ Γ` (both insert; spec/sector differ only in trigger
   hypotheses, which do not affect `(Γ,B,Tr)` evolution), and half is
   `B'=B.filter(bohrψ ∧ sideψ)` with `sideψ` the rotated sign condition
   `0≤Re(w̄ψy)` / `Re(w̄ψy)<0` and closeness `‖ψy∓w‖≤dev` from
   `half_aligned159`'s construction (`B''=B_s.filter(bohr)`,
   `B_s=B.filter(side)`; Hstep161 records only `⊆filter`).
   Centres/radii per character (`zc γ`, `rc γ`: `Γ₀`-chars centre `z₀`
   radius `rho0160 Γ₀`; inserted `ψⱼ` centre `zⱼ` radius
   `radius160 Γ₀ Γⱼ/2`), side data `(wc,dv,sg,H)` for half characters.
   Proved (`reach_characterization249`): 
   `B = {y : ∀γ∈Γ, ‖γ(y−zcγ)−1‖≤rcγ ∧ ∀γ∈H, sideγ(y)}`,
   `rcγ≤1/42`, `H⊆Γ`, `Γ₀⊆Γ`, dissociated, `Tr⊆B∩T0`, `Inv161`.

4. **Unconditional principal bound** (§5): for reachable `B`,
   `P40(B) ≥ Σ_C |B_C|² ≥ |B|²/4^{|Γ|}` over corrected refined classes
   `C` (same-class pairs have midpoint in `B`: Bohr part by §2, side part
   since closeness `≤dv≤1/8` plus radius `≤1/42` gives
   `Re(w̄ψ(mid))≥1−dv−2r>0` resp. `<0`), and heredity
   `P40(Tr) ≥ Σ_C P40(Tr_C)`.

5. **Conditional dense weak** (§6): under the explicit remaining input

   > `Equidist249`: for every corrected refined class `C`,
   > `P40(Tr_C) ≥ |Tr_C|²/8`,

   reachable dense traces (`β_Tr>1/2`) satisfy the genuine weak form
   `(|Tr|²β_Tr)/Dalt196(|Γ|) ≤ P40 Tr`
   (`weak_of_reach_equidist249`), and the threshold variant
   (`α₀|M|≥4 ∧ β≥floor`) satisfies the same form
   (`weak_threshold_of_reach_equidist249`; there `α₀|M|≥4` is used only
   to exclude `|Γ|=0`, and the β-floor is not needed given Equidist).
   Conversion: `P40≥Σ_C|Tr_C|²/8≥|Tr|²/(8·4^d)` (Cauchy) and
   `Dalt196(d)≥8·4^d` for `d≥1` since `(210(d+1))^d≥420^d=4^d·105^d`;
   `d=0` dense is vacuous (`Γ=∅⇒B=univ, β=α_init≤α₀≤1/2` from Reach).
   Numerics for Equidist249: minimum per-class ratio
   `min_C P40(Tr_C)/|Tr_C|² = 0.1429 > 1/8` over all `d=1` adversaries
   (`k∈{1,3336,7,1429}`, `β∈{0.51,…,0.9}`), `≥0.195` for `d=2` dense,
   `0.20` for the `d=2` sparse threshold test; the constant `1/4` is
   **false** (min `0.1429`, classes with `P40(Tr_C)=|Tr_C|` diagonal only),
   and the interval model (`n=101,201`, `β=0.51`) gives
   `min A/m²≈0.143`.  Equidist249 is **not proved** here: it is exactly
   a per-class Roth/Varnavides-type principal-pair lower bound for
   dense subsets of Bohr slices `B_C`, which the numerics support at
   constant `1/8` but which does not follow from `Inv161`/alignment
   alone (Sub246) nor from the reflection bound
   `((2β_C−1)_+|I_C|)²/2` (degenerates as `β_C→1/2`).

6. **Iteration162 corollary / remaining branch** (§7): at an
   `iteration162` **dense** terminal (`hdense` branch in Sub168, which
   stops with `second_stop161`, the linear form), Reach249 +
   Equidist249 + TraceAlt242 floors give the first form at `T0` via
   `first_of_trace245` (`first_form_of_dense_terminal249`).
   The **Alt1b** terminal (`β_Tr≤1/2`, `75α_Tr<64α₀`, second form via
   diagonal) is **not** covered by the dense numerics: the conditional
   Lean proof above is β-agnostic (given Equidist249 and `|Γ|≥1` from
   the threshold), but Equidist249 at Alt1b terminals
   (`β_Tr∈[exp(−(ℓ+2s)),1/2]`, large sparse classes `|Tr_C|≫8`) is
   untested and unproved — that is the exact remaining statement.
   Likewise the fuel-exhaustion terminal (`terminal_at_fuel162`,
   threshold at `α₀`) is covered only modulo Equidist249 there.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open Erdos787Analytic.Sub160AlignedIteration
open Erdos787Analytic.Sub161HstepDischarge

namespace Erdos787Analytic.Sub249ReachDense

set_option maxHeartbeats 1600000

/-! ## §1. Character representation, signed representatives, `θ`/`q` -/

/-- The standard primitive root `ζ = exp(2πi/p)` in `ℂ`. -/
noncomputable def zeta249 {p : ℕ} : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

theorem zeta249_prim {p : ℕ} [Fact p.Prime] :
    IsPrimitiveRoot (zeta249 (p := p)) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

/-- `(γ 1)^p = 1` for characters of `ZMod p` (cf. `pow_gamma_one_eq_one142`). -/
theorem pow_gamma_one_eq_one249 {p : ℕ} [Fact p.Prime]
    (γ : AddChar (ZMod p) ℂ) : (γ 1) ^ p = 1 := by
  have hpx : p • (1 : ZMod p) = 0 := by
    rw [nsmul_eq_mul]
    simp
  calc (γ 1) ^ p = γ (p • (1 : ZMod p)) := (AddChar.map_nsmul_eq_pow γ p 1).symm
    _ = γ 0 := by rw [hpx]
    _ = 1 := by simp

/-- Every character of `ZMod p` is `ζ^k` at `1`, for a unique-ish `k<p`:
`∃ k < p, ζ^k = γ 1` (from `IsPrimitiveRoot.eq_pow_of_pow_eq_one`). -/
theorem exists_kappa249 {p : ℕ} [Fact p.Prime] (γ : AddChar (ZMod p) ℂ) :
    ∃ k : ℕ, k < p ∧ (zeta249 (p := p)) ^ k = γ 1 := by
  have h1 : (γ 1) ^ p = 1 := pow_gamma_one_eq_one249 γ
  obtain ⟨k, hklt, hk⟩ :=
    (zeta249_prim (p := p)).eq_pow_of_pow_eq_one h1
  exact ⟨k, hklt, hk⟩

/-- Chosen exponent `κγ` for each character (with `κ₀` giving `γ=0` a
valid, possibly nonzero-looking, exponent only through `ζ^κ=γ(1)=1`). -/
noncomputable def kappa249 {p : ℕ} [Fact p.Prime] (γ : AddChar (ZMod p) ℂ) : ℕ :=
  Classical.choose (exists_kappa249 γ)

theorem kappa249_lt {p : ℕ} [Fact p.Prime] (γ : AddChar (ZMod p) ℂ) :
    kappa249 γ < p :=
  (Classical.choose_spec (exists_kappa249 γ)).1

theorem zeta_pow_kappa249 {p : ℕ} [Fact p.Prime] (γ : AddChar (ZMod p) ℂ) :
    (zeta249 (p := p)) ^ (kappa249 γ) = γ 1 :=
  (Classical.choose_spec (exists_kappa249 γ)).2

/-- `γ x = exp(2πi·κγ·val(x)/p)` for every character `γ` of `ZMod p`. -/
theorem gamma_eq_exp_kappa249 {p : ℕ} [Fact p.Prime]
    (γ : AddChar (ZMod p) ℂ) (x : ZMod p) :
    γ x = Complex.exp
      ((((2 * Real.pi * ((kappa249 γ * x.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ)
        * Complex.I) := by
  have hpprime : p.Prime := Fact.out
  have hpne : ((p : ℝ)) ≠ 0 := by exact_mod_cast hpprime.pos.ne'
  have hγx : γ x = (γ 1) ^ x.val := by
    have hx : x.val • (1 : ZMod p) = x := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
    conv_lhs => rw [← hx]
    rw [AddChar.map_nsmul_eq_pow]
  rw [hγx, ← zeta_pow_kappa249 γ, ← pow_mul]
  have hexp : ∀ n : ℕ, (zeta249 (p := p)) ^ n =
      Complex.exp ((((2 * Real.pi * (n : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    intro n
    unfold zeta249
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hexp (kappa249 γ * x.val)]

/-- Signed representative of `k·v mod p` in `(-p/2, p/2]`:
`sval249 p k v = (k·v mod p)` if `2(k·v mod p) ≤ p`, else that minus `p`. -/
def sval249 (p k v : ℕ) : ℤ :=
  let t := (k * v) % p
  if 2 * t ≤ p then (t : ℤ) else (t : ℤ) - (p : ℤ)

/-- The quotient `q249 p k v` with `p·q249 + sval249 = k·v` (integer `q`). -/
def q249 (p k v : ℕ) : ℤ :=
  let t := (k * v) % p
  if 2 * t ≤ p then (((k * v) / p : ℕ) : ℤ) else (((k * v) / p : ℕ) : ℤ) + 1

/-- Signed angle `θ = sval/p ∈ (-1/2, 1/2]`. -/
noncomputable def theta249 (p k v : ℕ) : ℝ :=
  (sval249 p k v : ℝ) / (p : ℝ)

theorem p_mul_q249_add_sval249 {p k v : ℕ} (hp : 0 < p) :
    (p : ℤ) * q249 p k v + sval249 p k v = ((k * v : ℕ) : ℤ) := by
  unfold sval249 q249
  simp only []
  have hdivmod : p * ((k * v) / p) + (k * v) % p = k * v :=
    Nat.div_add_mod (k * v) p
  have hcast : (p : ℤ) * (((k * v) / p : ℕ) : ℤ) + (((k * v) % p : ℕ) : ℤ)
      = ((k * v : ℕ) : ℤ) := by exact_mod_cast hdivmod
  by_cases h : 2 * ((k * v) % p) ≤ p
  · rw [if_pos h, if_pos h]
    linear_combination hcast
  · rw [if_neg h, if_neg h]
    linear_combination hcast

theorem two_mul_abs_sval249_le {p k v : ℕ} (hp : 0 < p) :
    2 * |sval249 p k v| ≤ (p : ℤ) := by
  unfold sval249
  simp only []
  set t := (k * v) % p with htdef
  have htlt : t < p := Nat.mod_lt _ hp
  by_cases h : 2 * t ≤ p
  · rw [if_pos h]
    rw [abs_of_nonneg (by exact_mod_cast Nat.zero_le t)]
    have : (2 : ℤ) * (t : ℤ) ≤ (p : ℤ) := by exact_mod_cast h
    omega
  · rw [if_neg h]
    have htpos : p ≤ 2 * t := by omega
    have hneg : (t : ℤ) - (p : ℤ) ≤ 0 := by
      have : (t : ℤ) ≤ (p : ℤ) := by exact_mod_cast htlt.le
      omega
    rw [abs_of_nonpos hneg]
    have h1 : (2 : ℤ) * (t : ℤ) ≤ 2 * (p : ℤ) := by exact_mod_cast (by omega : 2 * t ≤ 2 * p)
    have h2 : (p : ℤ) ≤ 2 * (t : ℤ) := by exact_mod_cast htpos
    omega

theorem abs_theta249_le_half {p k v : ℕ} (hp : 0 < p) :
    |theta249 p k v| ≤ 1 / 2 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  unfold theta249
  rw [abs_div, abs_of_pos hpR]
  have h := two_mul_abs_sval249_le (p := p) (k := k) (v := v) hp
  have hR : (2 : ℝ) * |(sval249 p k v : ℝ)| ≤ (p : ℝ) := by
    exact_mod_cast h
  rw [div_le_iff₀ hpR]
  linarith [hR]

/-- `γ(x−z) = exp(2πi·θγ(x−z))` where `θγ` is `theta249` at `κγ, val(x−z)`. -/
theorem gamma_eq_exp_theta249 {p : ℕ} [Fact p.Prime]
    (γ : AddChar (ZMod p) ℂ) (x : ZMod p) :
    γ x = Complex.exp
      ((((2 * Real.pi * theta249 p (kappa249 γ) x.val) : ℝ) : ℂ) * Complex.I) := by
  have hpprime : p.Prime := Fact.out
  have hppos : 0 < p := hpprime.pos
  have hdecomp := p_mul_q249_add_sval249 (p := p) (k := kappa249 γ) (v := x.val) hppos
  have hpR : ((p : ℝ)) ≠ 0 := by exact_mod_cast hppos.ne'
  have hcast2 : (p : ℝ) * (q249 p (kappa249 γ) x.val : ℝ)
      + (sval249 p (kappa249 γ) x.val : ℝ)
      = ((kappa249 γ * x.val : ℕ) : ℝ) := by exact_mod_cast hdecomp
  have hθ : theta249 p (kappa249 γ) x.val
      = ((kappa249 γ * x.val : ℕ) : ℝ) / (p : ℝ)
        - (q249 p (kappa249 γ) x.val : ℝ) := by
    unfold theta249
    field_simp
    linarith [hcast2]
  have hinteq : ∀ q : ℤ, Complex.exp
      ((((2 * Real.pi * (-(q : ℝ))) : ℝ) : ℂ) * Complex.I) = 1 := by
    intro q
    have e : ((((2 * Real.pi * (-(q : ℝ))) : ℝ) : ℂ) * Complex.I)
        = ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [gamma_eq_exp_kappa249 γ x]
  have hexpθ : Complex.exp
        ((((2 * Real.pi * theta249 p (kappa249 γ) x.val) : ℝ) : ℂ) * Complex.I)
      = Complex.exp
          ((((2 * Real.pi * (((kappa249 γ * x.val : ℕ) : ℝ) / (p : ℝ))) : ℝ) : ℂ)
            * Complex.I)
        * Complex.exp
          ((((2 * Real.pi * (-(q249 p (kappa249 γ) x.val : ℝ))) : ℝ) : ℂ)
            * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hθ]
    push_cast
    ring
  rw [hexpθ, hinteq, mul_one]
  congr 1
  push_cast
  ring

/-- `‖exp(tI) − 1‖ = 2·|sin(t/2)|`. -/
theorem norm_exp_sub_one249 (t : ℝ) :
    ‖Complex.exp (((t : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp (((t : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      2 - 2 * Real.cos t := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.cos_sq_add_sin_sq t
  have hcos : 2 - 2 * Real.cos t = (2 * |Real.sin (t / 2)|) ^ 2 := by
    have h1 : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith [h, hsc]
    rw [h1]
    ring_nf
    rw [sq_abs]
  calc ‖Complex.exp (((t : ℝ) : ℂ) * Complex.I) - 1‖
      = Real.sqrt (‖Complex.exp (((t : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((2 * |Real.sin (t / 2)|) ^ 2) := by rw [hsq, hcos]
    _ = 2 * |Real.sin (t / 2)| :=
        Real.sqrt_sq (by positivity)

/-- `|sin(πθ)| = sin(π|θ|)` for `|θ|≤1/2`. -/
theorem abs_sin_pi_mul_abs249 {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
  have hπ := Real.pi_pos
  have hle : Real.pi * |θ| ≤ Real.pi / 2 := by
    have := mul_le_mul_of_nonneg_left hθ hπ.le
    calc Real.pi * |θ| ≤ Real.pi * (1 / 2) := this
      _ = Real.pi / 2 := by ring
  by_cases hθ0 : 0 ≤ θ
  · have hle2 : Real.pi * θ ≤ Real.pi / 2 := by
      rwa [abs_of_nonneg hθ0] at hle
    rw [abs_of_nonneg hθ0]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hπ.le hθ0) (by linarith [hle2, Real.pi_pos]))
  · have hθlt : θ < 0 := lt_of_not_ge hθ0
    have habs : |θ| = -θ := abs_of_neg hθlt
    have h1 : Real.sin (Real.pi * |θ|) = -Real.sin (Real.pi * θ) := by
      rw [habs, show Real.pi * (-θ) = -(Real.pi * θ) by ring, Real.sin_neg]
    have hsin_nonpos : Real.sin (Real.pi * θ) ≤ 0 := by
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hπ.le (abs_nonneg θ)) (show Real.pi * |θ| ≤ Real.pi by
          linarith [hle, Real.pi_pos])
      linarith [h1, hnn]
    rw [h1]
    exact abs_of_nonpos hsin_nonpos

/-! ## §2. The corrected refined-class midpoint lemma (per character)

For `a b m` with `m+m=a+b` in `ZMod p` (`p` odd), equal `val` parity and
equal `q249` parity (the corrected class, cf. header §2 for why
`⌊k·val/p⌋₊ mod 4` is the wrong invariant), the signed representatives
satisfy `sval(a)+sval(b)=2·sval(m)`, hence `θ(m)=(θ(a)+θ(b))/2` and
`γ(m−z)=exp(πi(θa+θb))` has norm-to-`1` at most `max` of the endpoints'. -/

/-- `val` addition with parity: `(a−z).val+(b−z).val=2(m−z).val`. -/
theorem val_add_eq_two_mul249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {z a b m : ZMod p} (hmm : m + m = a + b)
    (hpar : (a - z).val % 2 = (b - z).val % 2) :
    (a - z).val + (b - z).val = 2 * (m - z).val := by
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hppos : 0 < p := hpprime.pos
  obtain ⟨pk, hpk⟩ := hpodd
  set va := (a - z).val with hvadef
  set vb := (b - z).val with hvbdef
  set vm := (m - z).val with hvmdef
  have hva_lt : va < p := ZMod.val_lt _
  have hvb_lt : vb < p := ZMod.val_lt _
  have hvm_lt : vm < p := ZMod.val_lt _
  have hsumZ : (a - z) + (b - z) = (m - z) + (m - z) := by
    linear_combination -hmm
  have hmodeq : va + vb ≡ 2 * vm [MOD p] := by
    have e1 : ((va : ℕ) : ZMod p) = a - z := ZMod.natCast_zmod_val _
    have e2 : ((vb : ℕ) : ZMod p) = b - z := ZMod.natCast_zmod_val _
    have e3 : ((vm : ℕ) : ZMod p) = m - z := ZMod.natCast_zmod_val _
    have hcast : (((va + vb : ℕ)) : ZMod p) = (((2 * vm : ℕ)) : ZMod p) := by
      calc (((va + vb : ℕ)) : ZMod p) = (a - z) + (b - z) := by
            push_cast
            rw [e1, e2]
        _ = (m - z) + (m - z) := hsumZ
        _ = (((2 * vm : ℕ)) : ZMod p) := by
            push_cast
            rw [e3]
            ring
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hmodeq2 : (va + vb) % p = (2 * vm) % p := hmodeq
  have hSlt : va + vb < 2 * p := by omega
  have hVlt : 2 * vm < 2 * p := by omega
  have hseven : (va + vb) % 2 = 0 := by omega
  by_cases hS : va + vb < p
  · by_cases hV : 2 * vm < p
    · rw [Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hV] at hmodeq2
      exact hmodeq2
    · have hmodS : (va + vb) % p = va + vb := Nat.mod_eq_of_lt hS
      have hmodV : (2 * vm) % p = 2 * vm - p := by
        rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2 * vm), Nat.mod_eq_of_lt (by omega)]
      rw [hmodS, hmodV] at hmodeq2
      omega
  · by_cases hV : 2 * vm < p
    · have hmodS : (va + vb) % p = va + vb - p := by
        rw [Nat.mod_eq_sub_mod (by omega : p ≤ va + vb), Nat.mod_eq_of_lt (by omega)]
      have hmodV : (2 * vm) % p = 2 * vm := Nat.mod_eq_of_lt hV
      rw [hmodS, hmodV] at hmodeq2
      omega
    · have hmodS : (va + vb) % p = va + vb - p := by
        rw [Nat.mod_eq_sub_mod (by omega : p ≤ va + vb), Nat.mod_eq_of_lt (by omega)]
      have hmodV : (2 * vm) % p = 2 * vm - p := by
        rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2 * vm), Nat.mod_eq_of_lt (by omega)]
      rw [hmodS, hmodV] at hmodeq2
      omega

/-- `sval` addition under equal `val` sum and equal `q249` parity. -/
theorem sval_add_eq_two_mul249 {p k va vb vm : ℕ} (hpodd : Odd p) (hp : 0 < p)
    (hval : va + vb = 2 * vm)
    (hqpar : q249 p k va % 2 = q249 p k vb % 2) :
    sval249 p k va + sval249 p k vb = 2 * sval249 p k vm := by
  obtain ⟨pk, hpk⟩ := hpodd
  have hpI : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hda := p_mul_q249_add_sval249 (p := p) (k := k) (v := va) hp
  have hdb := p_mul_q249_add_sval249 (p := p) (k := k) (v := vb) hp
  have hdm := p_mul_q249_add_sval249 (p := p) (k := k) (v := vm) hp
  have hsum2 : ((k * va : ℕ) : ℤ) + ((k * vb : ℕ) : ℤ)
      = 2 * ((k * vm : ℕ) : ℤ) := by
    have hcast : ((va + vb : ℕ) : ℤ) = ((2 * vm : ℕ) : ℤ) := by exact_mod_cast hval
    push_cast at hcast
    have hmul : ((k : ℤ)) * ((va : ℤ) + (vb : ℤ)) = (k : ℤ) * (2 * (vm : ℤ)) := by
      rw [hcast]
    push_cast
    linear_combination hmul
  have hmodeq : q249 p k va ≡ q249 p k vb [ZMOD 2] := hqpar
  obtain ⟨t, ht_eq⟩ := (Int.modEq_iff_dvd.mp hmodeq)
  have hbound : ∀ x : ℤ, 2 * |x| ≤ (p : ℤ) → (p : ℤ) % 2 = 1 → 2 * |x| ≤ (p : ℤ) - 1 := by
    intro x hx hpmod
    omega
  have hpa : 2 * |sval249 p k va| ≤ (p : ℤ) := two_mul_abs_sval249_le hp
  have hpb : 2 * |sval249 p k vb| ≤ (p : ℤ) := two_mul_abs_sval249_le hp
  have hpm : 2 * |sval249 p k vm| ≤ (p : ℤ) := two_mul_abs_sval249_le hp
  have hpmod : (p : ℤ) % 2 = 1 := by
    have hpkZ : (p : ℤ) = 2 * (pk : ℤ) + 1 := by exact_mod_cast hpk
    omega
  have hpa1 : 2 * |sval249 p k va| ≤ (p : ℤ) - 1 := hbound _ hpa hpmod
  have hpb1 : 2 * |sval249 p k vb| ≤ (p : ℤ) - 1 := hbound _ hpb hpmod
  have hpm1 : 2 * |sval249 p k vm| ≤ (p : ℤ) - 1 := hbound _ hpm hpmod
  have hkey : sval249 p k va + sval249 p k vb - 2 * sval249 p k vm
      = 2 * (p : ℤ) * ((q249 p k vm) - (q249 p k va) - t) := by
    linear_combination hda + hdb - 2 * hdm + hsum2 - (p : ℤ) * ht_eq
  have hlt2 : |sval249 p k va + sval249 p k vb - 2 * sval249 p k vm| < 2 * (p : ℤ) := by
    calc |sval249 p k va + sval249 p k vb - 2 * sval249 p k vm|
        ≤ |sval249 p k va| + |sval249 p k vb| + 2 * |sval249 p k vm| := by
          have h1 : |sval249 p k va + sval249 p k vb - 2 * sval249 p k vm|
              ≤ |sval249 p k va + sval249 p k vb| + |2 * sval249 p k vm| := by
            have := abs_add_le (sval249 p k va + sval249 p k vb) (-(2 * sval249 p k vm))
            simpa [sub_eq_add_neg] using this
          have h2 : |2 * sval249 p k vm| = 2 * |sval249 p k vm| := by
            rw [abs_mul]; norm_num
          have h3 : |sval249 p k va + sval249 p k vb|
              ≤ |sval249 p k va| + |sval249 p k vb| := abs_add_le _ _
          linarith [h1, h2, h3]
      _ < 2 * (p : ℤ) := by linarith [hpa1, hpb1, hpm1, hpI]
  rw [hkey] at hlt2
  have habs_eq : |2 * (p : ℤ) * ((q249 p k vm) - (q249 p k va) - t)|
      = (2 * (p : ℤ)) * |(q249 p k vm) - (q249 p k va) - t| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * (p : ℤ))]
  rw [habs_eq] at hlt2
  have hult : |(q249 p k vm) - (q249 p k va) - t| < 1 := by
    by_contra hc
    push Not at hc
    have hge : (2 * (p : ℤ)) * 1 ≤ (2 * (p : ℤ)) * |(q249 p k vm) - (q249 p k va) - t| :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    linarith [hlt2, hge]
  have hu0 : (q249 p k vm) - (q249 p k va) - t = 0 := by
    have h := abs_lt.mp hult
    omega
  rw [hu0, mul_zero] at hkey
  linarith [hkey]

/-- **Theta midpoint lemma** (per character, corrected class): same
`val` parity and same `q249` parity, endpoints in the `r`-arc around
`z` ⇒ midpoint in the `r`-arc; also `sval` additivity. -/
theorem theta_midpoint249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (γ : AddChar (ZMod p) ℂ) (z a b m : ZMod p) (r : ℝ)
    (hmm : m + m = a + b)
    (ha : ‖γ (a - z) - 1‖ ≤ r) (hb : ‖γ (b - z) - 1‖ ≤ r)
    (hvalpar : (a - z).val % 2 = (b - z).val % 2)
    (hqpar : q249 p (kappa249 γ) (a - z).val % 2
      = q249 p (kappa249 γ) (b - z).val % 2) :
    ‖γ (m - z) - 1‖ ≤ r ∧
    sval249 p (kappa249 γ) (a - z).val + sval249 p (kappa249 γ) (b - z).val
      = 2 * sval249 p (kappa249 γ) (m - z).val := by
  have hpprime : p.Prime := Fact.out
  have hppos : 0 < p := hpprime.pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
  set k := kappa249 γ with hkdef
  set va := (a - z).val with hvadef
  set vb := (b - z).val with hvbdef
  set vm := (m - z).val with hvmdef
  have hv : va + vb = 2 * vm := val_add_eq_two_mul249 hpodd hmm hvalpar
  have hs : sval249 p k va + sval249 p k vb = 2 * sval249 p k vm :=
    sval_add_eq_two_mul249 hpodd hppos hv hqpar
  refine ⟨?_, hs⟩
  have hθsum0 : theta249 p k va + theta249 p k vb = 2 * theta249 p k vm := by
    have hcR : ((sval249 p k va : ℤ) : ℝ) + ((sval249 p k vb : ℤ) : ℝ)
        = 2 * ((sval249 p k vm : ℤ) : ℝ) := by exact_mod_cast hs
    have hpRne : ((p : ℝ)) ≠ 0 := by exact_mod_cast hppos.ne'
    unfold theta249
    field_simp
    linarith [hcR]
  set θa := theta249 p k va with hθadef
  set θb := theta249 p k vb with hθbdef
  set θm := theta249 p k vm with hθmdef
  have hθsum : θa + θb = 2 * θm := hθsum0
  have hθa_half : |θa| ≤ 1 / 2 := abs_theta249_le_half hppos
  have hθb_half : |θb| ≤ 1 / 2 := abs_theta249_le_half hppos
  have hθm_half : |θm| ≤ 1 / 2 := abs_theta249_le_half hppos
  have hγa : γ (a - z) = Complex.exp
      ((((2 * Real.pi * θa) : ℝ) : ℂ) * Complex.I) :=
    gamma_eq_exp_theta249 γ (a - z)
  have hγb : γ (b - z) = Complex.exp
      ((((2 * Real.pi * θb) : ℝ) : ℂ) * Complex.I) :=
    gamma_eq_exp_theta249 γ (b - z)
  have hγm : γ (m - z) = Complex.exp
      ((((Real.pi * (θa + θb)) : ℝ) : ℂ) * Complex.I) := by
    have h1 := gamma_eq_exp_theta249 γ (m - z)
    rw [h1]
    congr 2
    have h2 : (2 * Real.pi * θm : ℝ) = Real.pi * (θa + θb) := by
      linear_combination -Real.pi * hθsum
    rw [h2]
  have hnorma : 2 * Real.sin (Real.pi * |θa|) ≤ r := by
    have h1 : ‖γ (a - z) - 1‖ = 2 * |Real.sin (Real.pi * θa)| := by
      rw [hγa, norm_exp_sub_one249, show (2 * Real.pi * θa) / 2 = Real.pi * θa by ring]
    rw [h1, abs_sin_pi_mul_abs249 hθa_half] at ha
    exact ha
  have hnormb : 2 * Real.sin (Real.pi * |θb|) ≤ r := by
    have h1 : ‖γ (b - z) - 1‖ = 2 * |Real.sin (Real.pi * θb)| := by
      rw [hγb, norm_exp_sub_one249, show (2 * Real.pi * θb) / 2 = Real.pi * θb by ring]
    rw [h1, abs_sin_pi_mul_abs249 hθb_half] at hb
    exact hb
  have hnormm : ‖γ (m - z) - 1‖ = 2 * Real.sin (Real.pi * |θa + θb| / 2) := by
    rw [hγm, norm_exp_sub_one249]
    have hhalf : |(θa + θb) / 2| ≤ 1 / 2 := by
      have htri : |θa + θb| ≤ |θa| + |θb| := abs_add_le _ _
      have h2 : |θa + θb| ≤ 1 := by linarith [htri, hθa_half, hθb_half]
      rw [abs_div]
      have : |(2 : ℝ)| = 2 := by norm_num
      rw [this]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      linarith [h2]
    have e1 : Real.pi * (θa + θb) / 2 = Real.pi * ((θa + θb) / 2) := by ring
    rw [e1, abs_sin_pi_mul_abs249 hhalf]
    congr 2
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    ring
  rw [hnormm]
  set M : ℝ := max |θa| |θb| with hMdef
  have hMhalf : M ≤ 1 / 2 := by
    rw [hMdef]
    exact max_le hθa_half hθb_half
  have hargle : Real.pi * |θa + θb| / 2 ≤ Real.pi * M := by
    have htri : |θa + θb| ≤ |θa| + |θb| := abs_add_le _ _
    have hMa : |θa| ≤ M := le_max_left _ _
    have hMb : |θb| ≤ M := le_max_right _ _
    have hπ := Real.pi_pos.le
    have h3 : |θa + θb| ≤ 2 * M := by linarith [htri, hMa, hMb]
    have h4 : Real.pi * |θa + θb| ≤ Real.pi * (2 * M) :=
      mul_le_mul_of_nonneg_left h3 hπ
    have e4 : Real.pi * (2 * M) = 2 * (Real.pi * M) := by ring
    linarith [h4, e4]
  have hsinle : Real.sin (Real.pi * |θa + θb| / 2) ≤ Real.sin (Real.pi * M) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by have h0 : (0 : ℝ) ≤ Real.pi * |θa + θb| / 2 := by positivity
          linarith [h0, Real.pi_pos])
      (by calc Real.pi * M ≤ Real.pi * (1 / 2) :=
            mul_le_mul_of_nonneg_left hMhalf Real.pi_pos.le
          _ = Real.pi / 2 := by ring)
      hargle
  have hsinM_le : Real.sin (Real.pi * M) ≤ r / 2 := by
    rcases max_choice |θa| |θb| with hM | hM
    · rw [hMdef, hM] at *
      linarith [hnorma]
    · rw [hMdef, hM] at *
      linarith [hnormb]
  linarith [hsinle, hsinM_le]

/-! ## §3. `Reach249`: reachable traces from `hstep161_discharge` steps

Inductive predicate over states `(zc, rc, wc, dv, sg, H, Γ, B, Tr)`:
`zc γ`/`rc γ` are centre/radius per character, `(wc, dv, sg)` side data
(unit centre, deviation, sign) for half-inserted characters in `H`.
Base: `Γ=Γ₀`, `B=Binit` a translate of `bohrSet Γ₀ (rho0160 Γ₀)`,
`Tr=Tinit=T0∩Binit`, centres all `z0`, radii all `rho0160 Γ₀`, `H=∅`.
`stepFilter` (sector and spec steps of `Hstep161`, which have identical
`(Γ,B,Tr)` evolution): insert `ψ`, filter by
`z−y∈bohrSet{ψ}(radius160 Γ₀ Γ/2)`, radii of `Γ₀`-chars unchanged,
inserted radius `radius160 Γ₀ Γ/2`.
`stepHalf`: insert `ψ` with `ψ+ψ∈signedSpan108 Γ`, filter by the Bohr
condition **and** the rotated side condition
(`0≤Re(w̄ψy)` resp. `Re(w̄ψy)<0`), with closeness `‖ψy∓w‖≤dv0≤1/8`
from `half_aligned159`'s construction. -/

/-- Side (sector) condition for a half-inserted character. -/
def SideCond249 {p : ℕ}
    (wc : AddChar (ZMod p) ℂ → ℂ) (sg : AddChar (ZMod p) ℂ → Bool)
    (γ : AddChar (ZMod p) ℂ) (y : ZMod p) : Prop :=
  if sg γ then 0 ≤ ((starRingEnd ℂ) (wc γ) * γ y).re
  else ((starRingEnd ℂ) (wc γ) * γ y).re < 0

/-- Closeness consequence of the side condition on a half trace. -/
def CloseCond249 {p : ℕ}
    (wc : AddChar (ZMod p) ℂ → ℂ) (dv : AddChar (ZMod p) ℂ → ℝ)
    (sg : AddChar (ZMod p) ℂ → Bool)
    (γ : AddChar (ZMod p) ℂ) (y : ZMod p) : Prop :=
  if sg γ then ‖γ y - wc γ‖ ≤ dv γ else ‖γ y + wc γ‖ ≤ dv γ

noncomputable instance decidableSideCond249 {p : ℕ}
    (wc : AddChar (ZMod p) ℂ → ℂ) (sg : AddChar (ZMod p) ℂ → Bool)
    (γ : AddChar (ZMod p) ℂ) (y : ZMod p) :
    Decidable (SideCond249 wc sg γ y) :=
  Classical.propDecidable _

/-- `‖ψ(u−v)−1‖ = ‖ψ(v−u)−1‖` (inversion + unit norm). -/
theorem norm_char_sub249 {p : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (u v : ZMod p) :
    ‖ψ (u - v) - 1‖ = ‖ψ (v - u) - 1‖ := by
  have hw : ‖ψ (u - v)‖ = 1 := AddChar.norm_apply _ _
  have hne : ψ (u - v) ≠ 0 := by
    intro h0
    rw [h0] at hw
    simp at hw
  have h1 : ψ (v - u) = (ψ (u - v))⁻¹ := by
    have e : v - u = -(u - v) := by abel
    rw [e, AddChar.map_neg_eq_inv]
  have h2 : (ψ (u - v))⁻¹ - 1 = (ψ (u - v))⁻¹ * (1 - ψ (u - v)) := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ hne]
  rw [h1, h2, norm_mul, norm_inv, hw]
  simp only [inv_one, one_mul]
  exact norm_sub_rev _ _

/-- `z−y ∈ bohrSet {ψ} r ↔ ‖ψ(y−z)−1‖ ≤ r`. -/
theorem mem_bohr_singleton_iff249 {p : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (z y : ZMod p) (r : ℝ) :
    z - y ∈ bohrSet {ψ} r ↔ ‖ψ (y - z) - 1‖ ≤ r := by
  rw [mem_bohrSet]
  constructor
  · intro h
    have h1 := h ψ (Finset.mem_singleton_self ψ)
    rwa [norm_char_sub249 ψ z y] at h1
  · intro h γ hγ
    rw [Finset.mem_singleton] at hγ
    rw [hγ]
    rwa [norm_char_sub249 ψ y z] at h

/-- **Reachable traces** `Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr`
from the `hstep161_discharge` successor forms (see section header). -/
inductive Reach249 {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) (T0 Binit Tinit : Finset (ZMod p)) :
    (AddChar (ZMod p) ℂ → ZMod p) → (AddChar (ZMod p) ℂ → ℝ) →
    (AddChar (ZMod p) ℂ → ℂ) → (AddChar (ZMod p) ℂ → ℝ) →
    (AddChar (ZMod p) ℂ → Bool) →
    Finset (AddChar (ZMod p) ℂ) → Finset (AddChar (ZMod p) ℂ) →
    Finset (ZMod p) → Finset (ZMod p) → Prop where
  | base (z0 : ZMod p)
      (hBinit : Binit = (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b))
      (hTinit : Tinit = T0 ∩ Binit)
      (hdis : DissociatedSet Γ0)
      (hInv : Inv161 Γ0 Γ0 Binit)
      (hα0 : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
      (hTne : Tinit.Nonempty) :
      Reach249 Γ0 T0 Binit Tinit (fun _ => z0) (fun _ => rho0160 Γ0)
        (fun _ => 1) (fun _ => 0) (fun _ => true) ∅ Γ0 Binit Tinit
  | stepFilter {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
      {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
      {sg : AddChar (ZMod p) ℂ → Bool}
      {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
      (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
      (ψ : AddChar (ZMod p) ℂ) (z : ZMod p)
      (hψM : ψ ∉ signedSpan108 Γ)
      (hInv : Inv161 Γ0 (insert ψ Γ)
        (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2))))
      (hdis : DissociatedSet (insert ψ Γ))
      (hTne : (Tr.filter
        (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2))).Nonempty) :
      Reach249 Γ0 T0 Binit Tinit
        (Function.update zc ψ z) (Function.update rc ψ (radius160 Γ0 Γ / 2))
        wc dv sg H (insert ψ Γ)
        (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2)))
        (Tr.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2)))
  | stepHalf {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
      {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
      {sg : AddChar (ZMod p) ℂ → Bool}
      {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
      (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
      (ψ : AddChar (ZMod p) ℂ) (z : ZMod p) (w : ℂ) (sgn : Bool) (dv0 : ℝ)
      (hψM : ψ ∉ signedSpan108 Γ) (h2ψM : ψ + ψ ∈ signedSpan108 Γ)
      (hw1 : ‖w‖ = 1) (hdv0 : dv0 ≤ 1 / 8)
      (hclose : ∀ y ∈ B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
          (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
           else ((starRingEnd ℂ) w * ψ y).re < 0)),
        if sgn then ‖ψ y - w‖ ≤ dv0 else ‖ψ y + w‖ ≤ dv0)
      (hInv : Inv161 Γ0 (insert ψ Γ)
        (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
          (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
           else ((starRingEnd ℂ) w * ψ y).re < 0))))
      (hdis : DissociatedSet (insert ψ Γ))
      (hTne : (Tr.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
          (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
           else ((starRingEnd ℂ) w * ψ y).re < 0))).Nonempty) :
      Reach249 Γ0 T0 Binit Tinit
        (Function.update zc ψ z) (Function.update rc ψ (radius160 Γ0 Γ / 2))
        (Function.update wc ψ w) (Function.update dv ψ dv0)
        (Function.update sg ψ sgn) (insert ψ H) (insert ψ Γ)
        (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
          (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
           else ((starRingEnd ℂ) w * ψ y).re < 0)))
        (Tr.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
          (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
           else ((starRingEnd ℂ) w * ψ y).re < 0)))

/-- `ψ ∉ signedSpan108 Γ → ψ ∉ Γ`. -/
theorem not_mem_of_not_mem_signedSpan249 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ψ : AddChar (ZMod p) ℂ}
    (hψM : ψ ∉ signedSpan108 Γ) : ψ ∉ Γ :=
  fun hψΓ => hψM
    (Erdos787Analytic.Sub143TracedTrichotomy.subset_signedSpan108143 Γ hψΓ)

/-- **Characterization of reachable states** (`reach_characterization249`):
Bohr conditions with per-character centres/radii `≤1/42`, side+close
conditions on half characters, `H⊆Γ`, `Γ₀⊆Γ`, dissociated, `Tr⊆B∩T0`
nonempty, `Inv161`, `α₀≤1/2`, and `B` is exactly the Bohr/side filter set. -/
theorem reach_characterization249 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    (∀ y ∈ B, ∀ γ ∈ Γ, ‖γ (y - zc γ) - 1‖ ≤ rc γ) ∧
    (∀ y ∈ B, ∀ γ ∈ H, SideCond249 wc sg γ y) ∧
    (∀ y ∈ B, ∀ γ ∈ H, CloseCond249 wc dv sg γ y) ∧
    (∀ γ ∈ Γ, rc γ ≤ 1 / 42 ∧ 0 ≤ rc γ) ∧
    (∀ γ ∈ H, dv γ ≤ 1 / 8 ∧ ‖wc γ‖ = 1) ∧
    H ⊆ Γ ∧ Γ0 ⊆ Γ ∧ DissociatedSet Γ ∧ Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
    Inv161 Γ0 Γ B ∧ ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 ∧
    B = Finset.univ.filter (fun y => (∀ γ ∈ Γ, ‖γ (y - zc γ) - 1‖ ≤ rc γ) ∧
      (∀ γ ∈ H, SideCond249 wc sg γ y)) := by
  induction hR with
  | base z0 hBinit hTinit hdis hInv hα0 hTne =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdis, ?_, ?_, hTne, hInv, hα0, ?_⟩
      · intro y hy γ hγ
        rw [hBinit] at hy
        obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hy
        have hsub : y - z0 = b := by
          have : z0 + b = y := hby
          rw [← this]
          simp
        have h1 : ‖γ b - 1‖ ≤ rho0160 Γ0 := mem_bohrSet.mp hb γ hγ
        rw [hsub] at *
        exact h1
      · intro y _ γ hγ
        simp at hγ
      · intro y _ γ hγ
        simp at hγ
      · intro γ _
        exact ⟨rho0160_le_one_div_42 Γ0, rho0160_nonneg Γ0⟩
      · intro γ hγ
        simp at hγ
      · exact Finset.empty_subset _
      · exact Finset.Subset.refl _
      · rw [hTinit]
        exact Finset.inter_subset_right
      · rw [hTinit]
        exact Finset.inter_subset_left
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hy
          rw [hBinit] at hy
          obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hy
          refine ⟨fun γ hγ => ?_, fun γ hγ => by simp at hγ⟩
          have hsub : y - (fun _ => z0) γ = b := by
            simp only []
            rw [← hby]
            simp
          rw [hsub]
          exact mem_bohrSet.mp hb γ hγ
        · rintro ⟨hbohr, hside⟩
          have hbohr' : y - z0 ∈ bohrSet Γ0 (rho0160 Γ0) := by
            rw [mem_bohrSet]
            intro γ hγ
            exact hbohr γ hγ
          rw [hBinit]
          exact Finset.mem_image.mpr ⟨y - z0, hbohr', by simp⟩
  | stepFilter hR ψ z hψM hInv hdis hTne ih =>
      rename_i zcOld rcOld wcOld dvOld sgOld Hold Γold Bold TrOld
      obtain ⟨ihBohr, ihSide, ihClose, ihRc, ihDv, ihHΓ, ihΓ0Γ, ihDis, ihTrB, ihTrT0,
        ihTrNe, ihInv, ihα0, ihBeq⟩ := ih
      have hψΓ : ψ ∉ Γold := not_mem_of_not_mem_signedSpan249 hψM
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdis, ?_, ?_, hTne, hInv, ihα0, ?_⟩
      · intro y hy γ hγ
        have hyB : y ∈ Bold := (Finset.mem_filter.mp hy).1
        have hbohrψ : z - y ∈ bohrSet {ψ} (radius160 Γ0 Γold / 2) :=
          (Finset.mem_filter.mp hy).2
        rcases Finset.mem_insert.mp hγ with hγeq | hγΓ
        · rw [hγeq, Function.update_self, Function.update_self]
          exact (mem_bohr_singleton_iff249 ψ z y _).mp hbohrψ
        · have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact ihBohr y hyB γ hγΓ
      · intro y hy γ hγ
        exact ihSide y (Finset.mem_filter.mp hy).1 γ hγ
      · intro y hy γ hγ
        exact ihClose y (Finset.mem_filter.mp hy).1 γ hγ
      · intro γ hγ
        rcases Finset.mem_insert.mp hγ with hγeq | hγΓ
        · rw [hγeq, Function.update_self]
          have h1 := radius160_le_rho0 Γ0 Γold
          have h2 := rho0160_le_one_div_42 Γ0
          have h3 := radius160_nonneg Γ0 Γold
          constructor <;> linarith
        · have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
          rw [Function.update_of_ne hne]
          exact ihRc γ hγΓ
      · exact ihDv
      · exact ihHΓ.trans (Finset.subset_insert _ _)
      · exact ihΓ0Γ.trans (Finset.subset_insert _ _)
      · intro y hy
        exact Finset.mem_filter.mpr ⟨ihTrB (Finset.mem_filter.mp hy).1,
          (Finset.mem_filter.mp hy).2⟩
      · exact (Finset.filter_subset _ _).trans ihTrT0
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hyB, hbohrψ⟩
          rw [ihBeq] at hyB
          obtain ⟨holdBohr, holdSide⟩ := (Finset.mem_filter.mp hyB).2
          refine ⟨fun γ hγ => ?_, holdSide⟩
          rcases Finset.mem_insert.mp hγ with hγeq | hγΓ
          · rw [hγeq, Function.update_self, Function.update_self]
            exact (mem_bohr_singleton_iff249 ψ z y _).mp hbohrψ
          · have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
            rw [Function.update_of_ne hne, Function.update_of_ne hne]
            exact holdBohr γ hγΓ
        · rintro ⟨hBohrNew, hSideNew⟩
          have holdBohr : ∀ γ ∈ Γold, ‖γ (y - zcOld γ) - 1‖ ≤ rcOld γ := by
            intro γ hγΓ
            have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
            have h1 := hBohrNew γ (Finset.mem_insert_of_mem hγΓ)
            rwa [Function.update_of_ne hne, Function.update_of_ne hne] at h1
          have hbohrψ : z - y ∈ bohrSet {ψ} (radius160 Γ0 Γold / 2) := by
            have h1 := hBohrNew ψ (Finset.mem_insert_self ψ Γold)
            rw [Function.update_self, Function.update_self] at h1
            exact (mem_bohr_singleton_iff249 ψ z y _).mpr h1
          have hyB : y ∈ Bold := by
            rw [ihBeq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, holdBohr, hSideNew⟩
          exact ⟨hyB, hbohrψ⟩
  | stepHalf hR ψ z w sgn dv0 hψM h2ψM hw1 hdv0 hclose hInv hdis hTne ih =>
      rename_i zcOld rcOld wcOld dvOld sgOld Hold Γold Bold TrOld
      obtain ⟨ihBohr, ihSide, ihClose, ihRc, ihDv, ihHΓ, ihΓ0Γ, ihDis, ihTrB, ihTrT0,
        ihTrNe, ihInv, ihα0, ihBeq⟩ := ih
      have hψΓ : ψ ∉ Γold := not_mem_of_not_mem_signedSpan249 hψM
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdis, ?_, ?_, hTne, hInv, ihα0, ?_⟩
      · intro y hy γ hγ
        have hyB : y ∈ Bold := (Finset.mem_filter.mp hy).1
        have hbohrψ : z - y ∈ bohrSet {ψ} (radius160 Γ0 Γold / 2) :=
          (Finset.mem_filter.mp hy).2.1
        rcases Finset.mem_insert.mp hγ with hγeq | hγΓ
        · rw [hγeq, Function.update_self, Function.update_self]
          exact (mem_bohr_singleton_iff249 ψ z y _).mp hbohrψ
        · have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact ihBohr y hyB γ hγΓ
      · intro y hy γ hγ
        have hyB : y ∈ Bold := (Finset.mem_filter.mp hy).1
        rcases Finset.mem_insert.mp hγ with hγeq | hγH
        · rw [hγeq]
          simp only [SideCond249, Function.update_self]
          exact (Finset.mem_filter.mp hy).2.2
        · have hγΓ : γ ∈ Γold := ihHΓ hγH
          have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
          unfold SideCond249
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact ihSide y hyB γ hγH
      · intro y hy γ hγ
        have hyB : y ∈ Bold := (Finset.mem_filter.mp hy).1
        rcases Finset.mem_insert.mp hγ with hγeq | hγH
        · rw [hγeq]
          simp only [CloseCond249, Function.update_self]
          exact hclose y hy
        · have hγΓ : γ ∈ Γold := ihHΓ hγH
          have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
          unfold CloseCond249
          rw [Function.update_of_ne hne, Function.update_of_ne hne,
            Function.update_of_ne hne]
          exact ihClose y hyB γ hγH
      · intro γ hγ
        rcases Finset.mem_insert.mp hγ with hγeq | hγΓ
        · rw [hγeq, Function.update_self]
          have h1 := radius160_le_rho0 Γ0 Γold
          have h2 := rho0160_le_one_div_42 Γ0
          have h3 := radius160_nonneg Γ0 Γold
          constructor <;> linarith
        · have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
          rw [Function.update_of_ne hne]
          exact ihRc γ hγΓ
      · intro γ hγ
        rcases Finset.mem_insert.mp hγ with hγeq | hγH
        · rw [hγeq, Function.update_self, Function.update_self]
          exact ⟨hdv0, hw1⟩
        · have hγΓ : γ ∈ Γold := ihHΓ hγH
          have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact ihDv γ hγH
      · exact Finset.insert_subset (Finset.mem_insert_self _ _)
          (ihHΓ.trans (Finset.subset_insert _ _))
      · exact ihΓ0Γ.trans (Finset.subset_insert _ _)
      · intro y hy
        exact Finset.mem_filter.mpr ⟨ihTrB (Finset.mem_filter.mp hy).1,
          (Finset.mem_filter.mp hy).2⟩
      · exact (Finset.filter_subset _ _).trans ihTrT0
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hyB, hbohrψ, hsideψ⟩
          rw [ihBeq] at hyB
          obtain ⟨holdBohr, holdSide⟩ := (Finset.mem_filter.mp hyB).2
          refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
          · rcases Finset.mem_insert.mp hγ with hγeq | hγΓ
            · rw [hγeq, Function.update_self, Function.update_self]
              exact (mem_bohr_singleton_iff249 ψ z y _).mp hbohrψ
            · have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
              rw [Function.update_of_ne hne, Function.update_of_ne hne]
              exact holdBohr γ hγΓ
          · rcases Finset.mem_insert.mp hγ with hγeq | hγH
            · rw [hγeq]
              simp only [SideCond249, Function.update_self]
              exact hsideψ
            · have hγΓ : γ ∈ Γold := ihHΓ hγH
              have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
              unfold SideCond249
              rw [Function.update_of_ne hne, Function.update_of_ne hne]
              exact holdSide γ hγH
        · rintro ⟨hBohrNew, hSideNew⟩
          have holdBohr : ∀ γ ∈ Γold, ‖γ (y - zcOld γ) - 1‖ ≤ rcOld γ := by
            intro γ hγΓ
            have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
            have h1 := hBohrNew γ (Finset.mem_insert_of_mem hγΓ)
            rwa [Function.update_of_ne hne, Function.update_of_ne hne] at h1
          have holdSide : ∀ γ ∈ Hold, SideCond249 wcOld sgOld γ y := by
            intro γ hγH
            have hγΓ : γ ∈ Γold := ihHΓ hγH
            have hne : γ ≠ ψ := fun h => hψΓ (h ▸ hγΓ)
            have h1 := hSideNew γ (Finset.mem_insert_of_mem hγH)
            simp only [SideCond249, Function.update_of_ne hne] at h1
            exact h1
          have hbohrψ : z - y ∈ bohrSet {ψ} (radius160 Γ0 Γold / 2) := by
            have h1 := hBohrNew ψ (Finset.mem_insert_self ψ Γold)
            rw [Function.update_self, Function.update_self] at h1
            exact (mem_bohr_singleton_iff249 ψ z y _).mpr h1
          have hsideψ : (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
              else ((starRingEnd ℂ) w * ψ y).re < 0) := by
            have h1 := hSideNew ψ (Finset.mem_insert_self ψ Hold)
            simp only [SideCond249, Function.update_self] at h1
            exact h1
          have hyB : y ∈ Bold := by
            rw [ihBeq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, holdBohr, holdSide⟩
          exact ⟨hyB, hbohrψ, hsideψ⟩

/-! ## §4. Refined classes and midpoint closure in reachable `B`

The corrected class of `a` over `Γ` is
`(q249 p (κγ) (a−zcγ).val mod 2, (a−zcγ).val mod 2)_{γ∈Γ}` (`≤4^|Γ|`
classes).  Same-class endpoints in `B` have midpoint in `B`: Bohr part
by `theta_midpoint249` (§2), side part by closeness (`dv≤1/8`) plus
radius (`≤1/42`): `Re(w̄ψ(mid))≥1−dv−2r>0` resp. `<0`. -/

/-- `(2 : ZMod p) ≠ 0` for odd prime `p`. -/
theorem two_ne_zero249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  obtain ⟨pk, hpk⟩ := hpodd
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := (Fact.out : p.Prime).two_le
    omega
  exact_mod_cast h2

/-- The ZMod midpoint `(a+b)/2` (via `2⁻¹`). -/
noncomputable def mid249 {p : ℕ} [Fact p.Prime] (a b : ZMod p) : ZMod p :=
  (2 : ZMod p)⁻¹ * (a + b)

theorem mid249_add_self249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (a b : ZMod p) : mid249 a b + mid249 a b = a + b := by
  unfold mid249
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero249 hpodd
  calc (2 : ZMod p)⁻¹ * (a + b) + (2 : ZMod p)⁻¹ * (a + b)
      = 2 * ((2 : ZMod p)⁻¹ * (a + b)) := by ring
    _ = (2 * (2 : ZMod p)⁻¹) * (a + b) := by rw [mul_assoc]
    _ = a + b := by rw [mul_inv_cancel₀ h2, one_mul]

/-- Corrected refined class key of `a` over `Γ` (values in `ZMod 2`). -/
noncomputable def classKey249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (a : ZMod p) : (Γ → ZMod 2 × ZMod 2) :=
  fun γ => (((q249 p (kappa249 γ.1) (a - zc γ.1).val : ℤ) : ZMod 2),
    (((a - zc γ.1).val : ℕ) : ZMod 2))

/-- Same-class predicate: equal `val` parity and equal `q249` parity
at every `γ∈Γ`. -/
def SameClass249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (a b : ZMod p) : Prop :=
  ∀ γ ∈ Γ, (a - zc γ).val % 2 = (b - zc γ).val % 2 ∧
    q249 p (kappa249 γ) (a - zc γ).val % 2
      = q249 p (kappa249 γ) (b - zc γ).val % 2

theorem classKey_eq_iff249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (a b : ZMod p) :
    classKey249 Γ zc a = classKey249 Γ zc b ↔ SameClass249 Γ zc a b := by
  constructor
  · intro h γ hγ
    have h1 := congrFun h ⟨γ, hγ⟩
    have hq : ((q249 p (kappa249 γ) (a - zc γ).val : ℤ) : ZMod 2)
        = ((q249 p (kappa249 γ) (b - zc γ).val : ℤ) : ZMod 2) := congrArg Prod.fst h1
    have hv : (((a - zc γ).val : ℕ) : ZMod 2) = (((b - zc γ).val : ℕ) : ZMod 2) :=
      congrArg Prod.snd h1
    constructor
    · exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
    · exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hq
  · intro h
    funext γ
    obtain ⟨γ, hγ⟩ := γ
    obtain ⟨hv, hq⟩ := h γ hγ
    apply Prod.ext
    · exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hq
    · exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv

/-- `‖ψz − ψa‖ = ‖ψ(a−z) − 1‖`. -/
theorem norm_char_center249 {p : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (z a : ZMod p) :
    ‖ψ z - ψ a‖ = ‖ψ (a - z) - 1‖ := by
  have e : ψ z = ψ a * ψ (z - a) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  have e2 : ψ z - ψ a = ψ a * (ψ (z - a) - 1) := by
    rw [e]
    ring
  rw [e2, norm_mul, AddChar.norm_apply, one_mul, norm_char_sub249 ψ z a]

/-- `‖conj(w)·u − 1‖ = ‖u − w‖` for unit `w`. -/
theorem norm_conj_mul_sub_one249 {w : ℂ} (hw : ‖w‖ = 1) (u : ℂ) :
    ‖(starRingEnd ℂ) w * u - 1‖ = ‖u - w‖ := by
  have hconj : (starRingEnd ℂ) w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have e : (starRingEnd ℂ) w * u - 1 = (starRingEnd ℂ) w * (u - w) := by
    rw [mul_sub, hconj]
  rw [e, norm_mul, Complex.norm_conj, hw, one_mul]

/-- `‖conj(w)·u + 1‖ = ‖u + w‖` for unit `w`. -/
theorem norm_conj_mul_add_one249 {w : ℂ} (hw : ‖w‖ = 1) (u : ℂ) :
    ‖(starRingEnd ℂ) w * u + 1‖ = ‖u + w‖ := by
  have hconj : (starRingEnd ℂ) w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have e : (starRingEnd ℂ) w * u + 1 = (starRingEnd ℂ) w * (u + w) := by
    rw [mul_add, hconj]
  rw [e, norm_mul, Complex.norm_conj, hw, one_mul]

/-- **Midpoint closure in reachable `B`** (`midpoint_mem_B249`):
same-class `a b ∈ B` ⇒ the ZMod midpoint lies in `B`. -/
theorem midpoint_mem_B249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {a b : ZMod p} (ha : a ∈ B) (hb : b ∈ B)
    (hSame : SameClass249 Γ zc a b) :
    ∃ m ∈ B, m + m = a + b := by
  obtain ⟨hBohr, hSide, hClose, hRc, hDv, hHΓ, -, -, -, -, -, -, -, hBeq⟩ :=
    reach_characterization249 hR
  refine ⟨mid249 a b, ?_, mid249_add_self249 hpodd a b⟩
  have hmm : mid249 a b + mid249 a b = a + b := mid249_add_self249 hpodd a b
  have hBohrMid : ∀ γ ∈ Γ, ‖γ (mid249 a b - zc γ) - 1‖ ≤ rc γ := by
    intro γ hγ
    exact (theta_midpoint249 hpodd γ (zc γ) a b (mid249 a b) (rc γ) hmm
      (hBohr a ha γ hγ) (hBohr b hb γ hγ) (hSame γ hγ).1 (hSame γ hγ).2).1
  rw [hBeq]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBohrMid, fun γ hγH => ?_⟩
  have hγΓ : γ ∈ Γ := hHΓ hγH
  have hrcγ : rc γ ≤ 1 / 42 := (hRc γ hγΓ).1
  have hdvγ : dv γ ≤ 1 / 8 := (hDv γ hγH).1
  have hw1 : ‖wc γ‖ = 1 := (hDv γ hγH).2
  have hcenter : ‖γ (zc γ) - γ a‖ ≤ rc γ := by
    rw [norm_char_center249 γ (zc γ) a]
    exact hBohr a ha γ hγΓ
  have hmidcenter : ‖γ (mid249 a b) - γ (zc γ)‖ ≤ rc γ := by
    have e : γ (mid249 a b) - γ (zc γ)
        = γ (zc γ) * (γ (mid249 a b - zc γ) - 1) := by
      have e1 : γ (mid249 a b) = γ (zc γ) * γ (mid249 a b - zc γ) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        abel
      rw [e1]
      ring
    rw [e, norm_mul, AddChar.norm_apply, one_mul]
    exact hBohrMid γ hγΓ
  by_cases hsg : sg γ = true
  · have hcloseA : ‖γ a - wc γ‖ ≤ dv γ := by
      have h1 := hClose a ha γ hγH
      unfold CloseCond249 at h1
      rwa [if_pos hsg] at h1
    have hcenterW : ‖γ (zc γ) - wc γ‖ ≤ dv γ + rc γ := by
      calc ‖γ (zc γ) - wc γ‖ = ‖(γ (zc γ) - γ a) + (γ a - wc γ)‖ := by
            congr 1
            abel
        _ ≤ ‖γ (zc γ) - γ a‖ + ‖γ a - wc γ‖ := norm_add_le _ _
        _ ≤ dv γ + rc γ := by linarith [hcenter, hcloseA]
    have hmidW : ‖γ (mid249 a b) - wc γ‖ ≤ dv γ + 2 * rc γ := by
      calc ‖γ (mid249 a b) - wc γ‖
          = ‖(γ (mid249 a b) - γ (zc γ)) + (γ (zc γ) - wc γ)‖ := by
            congr 1
            abel
        _ ≤ ‖γ (mid249 a b) - γ (zc γ)‖ + ‖γ (zc γ) - wc γ‖ := norm_add_le _ _
        _ ≤ dv γ + 2 * rc γ := by linarith [hmidcenter, hcenterW]
    have hnorm1 : ‖(starRingEnd ℂ) (wc γ) * γ (mid249 a b) - 1‖
        = ‖γ (mid249 a b) - wc γ‖ :=
      norm_conj_mul_sub_one249 hw1 _
    have hre : (1 : ℝ) - (dv γ + 2 * rc γ)
        ≤ ((starRingEnd ℂ) (wc γ) * γ (mid249 a b)).re := by
      have habs := Complex.abs_re_le_norm
        ((starRingEnd ℂ) (wc γ) * γ (mid249 a b) - 1)
      rw [hnorm1] at habs
      have hre1 : ((starRingEnd ℂ) (wc γ) * γ (mid249 a b) - 1).re
          = ((starRingEnd ℂ) (wc γ) * γ (mid249 a b)).re - 1 := by simp
      rw [hre1] at habs
      have hle := (abs_le.mp habs).1
      linarith [hle, hmidW]
    unfold SideCond249
    rw [if_pos hsg]
    linarith [hre, hdvγ, hrcγ]
  · have hcloseA : ‖γ a + wc γ‖ ≤ dv γ := by
      have h1 := hClose a ha γ hγH
      unfold CloseCond249 at h1
      rwa [if_neg hsg] at h1
    have hcenterW : ‖γ (zc γ) + wc γ‖ ≤ dv γ + rc γ := by
      calc ‖γ (zc γ) + wc γ‖ = ‖(γ (zc γ) - γ a) + (γ a + wc γ)‖ := by
            congr 1
            abel
        _ ≤ ‖γ (zc γ) - γ a‖ + ‖γ a + wc γ‖ := norm_add_le _ _
        _ ≤ dv γ + rc γ := by linarith [hcenter, hcloseA]
    have hmidW : ‖γ (mid249 a b) + wc γ‖ ≤ dv γ + 2 * rc γ := by
      calc ‖γ (mid249 a b) + wc γ‖
          = ‖(γ (mid249 a b) - γ (zc γ)) + (γ (zc γ) + wc γ)‖ := by
            congr 1
            abel
        _ ≤ ‖γ (mid249 a b) - γ (zc γ)‖ + ‖γ (zc γ) + wc γ‖ := norm_add_le _ _
        _ ≤ dv γ + 2 * rc γ := by linarith [hmidcenter, hcenterW]
    have hnorm1 : ‖(starRingEnd ℂ) (wc γ) * γ (mid249 a b) + 1‖
        = ‖γ (mid249 a b) + wc γ‖ :=
      norm_conj_mul_add_one249 hw1 _
    have hre : ((starRingEnd ℂ) (wc γ) * γ (mid249 a b)).re
        ≤ (dv γ + 2 * rc γ) - 1 := by
      have habs := Complex.abs_re_le_norm
        ((starRingEnd ℂ) (wc γ) * γ (mid249 a b) + 1)
      rw [hnorm1] at habs
      have hre1 : ((starRingEnd ℂ) (wc γ) * γ (mid249 a b) + 1).re
          = ((starRingEnd ℂ) (wc γ) * γ (mid249 a b)).re + 1 := by simp
      rw [hre1] at habs
      have hle := (abs_le.mp habs).2
      linarith [hle, hmidW]
    unfold SideCond249
    rw [if_neg hsg]
    linarith [hre, hdvγ, hrcγ]

/-! ## §5. Heredity over classes and the unconditional principal bound

`P40(Tr) ≥ Σ_C P40(Tr_C)` by `rep40` monotonicity and the fiberwise
sum over classes; `Σ_{m∈B} rep40(B_C)(m+m) = |B_C|²` since every
same-class pair has midpoint in `B` (unique `m`), whence
`P40(B) ≥ Σ_C |B_C|² ≥ |B|²/4^{|Γ|}` by Cauchy–Schwarz. -/

/-- Number of refined class keys: `4^{|Γ|}`. -/
theorem card_classKeys249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) :
    (Finset.univ : Finset (Γ → ZMod 2 × ZMod 2)).card = 4 ^ Γ.card := by
  rw [Finset.card_univ, Fintype.card_pi]
  simp [Fintype.card_coe]

/-- Class sizes sum to `|B|`. -/
theorem sum_card_class249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (B : Finset (ZMod p)) :
    (∑ C : Γ → ZMod 2 × ZMod 2, (B.filter (fun a => classKey249 Γ zc a = C)).card)
      = B.card := by
  have h := Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.univ)
    (g := classKey249 Γ zc) (f := fun _ => (1 : ℕ))
    (fun x _ => Finset.mem_univ _)
  simpa using h

/-- **Heredity** (`P40_ge_sum_class249`): `Σ_C P40(Tr_C) ≤ P40(Tr)`. -/
theorem P40_ge_sum_class249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (Tr : Finset (ZMod p)) :
    (∑ C : Γ → ZMod 2 × ZMod 2,
      P40 (Tr.filter (fun a => classKey249 Γ zc a = C))) ≤ P40 Tr := by
  have h1 : ∀ C : Γ → ZMod 2 × ZMod 2,
      P40 (Tr.filter (fun a => classKey249 Γ zc a = C))
        ≤ ∑ m ∈ Tr.filter (fun a => classKey249 Γ zc a = C), rep40 Tr (m + m) := by
    intro C
    unfold P40
    exact Finset.sum_le_sum fun m _ =>
      Erdos787Analytic.Sub92RothZMod.rep40_mono (Finset.filter_subset _ _) _
  calc (∑ C : Γ → ZMod 2 × ZMod 2,
        P40 (Tr.filter (fun a => classKey249 Γ zc a = C)))
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ m ∈ Tr.filter (fun a => classKey249 Γ zc a = C), rep40 Tr (m + m) :=
        Finset.sum_le_sum fun C _ => h1 C
    _ = ∑ m ∈ Tr, rep40 Tr (m + m) :=
        Finset.sum_fiberwise_of_maps_to (s := Tr) (t := Finset.univ)
          (g := classKey249 Γ zc) (f := fun m => rep40 Tr (m + m))
          (fun x _ => Finset.mem_univ _)
    _ = P40 Tr := rfl

/-- `Σ_{m∈B} rep40(B_C)(m+m) = |B_C|²` for reachable `B`. -/
theorem sum_rep40_class_eq_sq249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (C : Γ → ZMod 2 × ZMod 2) :
    (∑ m ∈ B, rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m))
      = (B.filter (fun a => classKey249 Γ zc a = C)).card ^ 2 := by
  set Bc := B.filter (fun a => classKey249 Γ zc a = C) with hBcdef
  have hmid : ∀ a ∈ Bc, ∀ b ∈ Bc, ∃ m ∈ B, m + m = a + b := by
    intro a ha b hb
    have haB : a ∈ B := (Finset.mem_filter.mp ha).1
    have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
    have hkey : classKey249 Γ zc a = C := (Finset.mem_filter.mp ha).2
    have hkeyb : classKey249 Γ zc b = C := (Finset.mem_filter.mp hb).2
    have hSame : SameClass249 Γ zc a b :=
      (classKey_eq_iff249 Γ zc a b).mp (hkey.trans hkeyb.symm)
    exact midpoint_mem_B249 hpodd hR haB hbB hSame
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero249 hpodd
  calc (∑ m ∈ B, rep40 Bc (m + m))
      = ∑ m ∈ B, ∑ q ∈ Bc ×ˢ Bc, (if q.1 + q.2 = m + m then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro m _
        unfold rep40
        rw [Finset.card_filter]
    _ = ∑ q ∈ Bc ×ˢ Bc, ∑ m ∈ B, (if q.1 + q.2 = m + m then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ _q ∈ Bc ×ˢ Bc, 1 := by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        obtain ⟨m0, hm0B, hm0eq⟩ := hmid q.1 hq1 q.2 hq2
        have hsum := Finset.sum_eq_single m0 (s := B)
          (f := fun m => if q.1 + q.2 = m + m then (1 : ℕ) else 0) (by
            intro m _ hmne
            apply if_neg
            intro heq
            apply hmne
            have hmm : m + m = m0 + m0 := heq.symm.trans hm0eq.symm
            have h3 : (m - m0) + (m - m0) = 0 := by linear_combination hmm
            have h4 : (2 : ZMod p) * (m - m0) = 0 := by linear_combination h3
            rcases mul_eq_zero.mp h4 with h20 | hsub0
            · exact absurd h20 h2ne
            · exact sub_eq_zero.mp hsub0) (by
            intro hcontra
            exact absurd hm0B hcontra)
        rw [hsum, if_pos hm0eq.symm]
    _ = Bc.card ^ 2 := by
        rw [Finset.sum_const, Finset.card_product]
        simp [pow_two]

/-- **Principal bound** (`P40_B_ge_sum_sq249`): `Σ_C |B_C|² ≤ P40(B)`
for reachable `B` (unconditional). -/
theorem P40_B_ge_sum_sq249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    (∑ C : Γ → ZMod 2 × ZMod 2,
      (B.filter (fun a => classKey249 Γ zc a = C)).card ^ 2) ≤ P40 B := by
  have hper : ∀ m : ZMod p,
      (∑ C : Γ → ZMod 2 × ZMod 2,
        rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m))
        ≤ rep40 B (m + m) := by
    intro m
    have hsub : (Finset.univ.biUnion (fun C =>
          ((B.filter (fun a => classKey249 Γ zc a = C)) ×ˢ
            (B.filter (fun a => classKey249 Γ zc a = C))).filter
            (fun q => q.1 + q.2 = m + m)))
        ⊆ (B ×ˢ B).filter (fun q => q.1 + q.2 = m + m) := by
      intro q hq
      obtain ⟨C, -, hqC⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqBC, hqsum⟩ := Finset.mem_filter.mp hqC
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqBC
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq1).1,
          (Finset.mem_filter.mp hq2).1⟩, hqsum⟩
    have hdisj : ((Finset.univ : Finset (Γ → ZMod 2 × ZMod 2)) :
        Set (Γ → ZMod 2 × ZMod 2)).Pairwise
        (Function.onFun Disjoint (fun C =>
          ((B.filter (fun a => classKey249 Γ zc a = C)) ×ˢ
            (B.filter (fun a => classKey249 Γ zc a = C))).filter
            (fun q => q.1 + q.2 = m + m))) := by
      intro C _ C' _ hne
      refine Finset.disjoint_left.mpr ?_
      rintro q hqC hqC'
      obtain ⟨hq1, -⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqC).1
      obtain ⟨hq1', -⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqC').1
      have e1 : classKey249 Γ zc q.1 = C := (Finset.mem_filter.mp hq1).2
      have e2 : classKey249 Γ zc q.1 = C' := (Finset.mem_filter.mp hq1').2
      exact hne (e1.symm.trans e2)
    calc (∑ C : Γ → ZMod 2 × ZMod 2,
          rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m))
        = (Finset.univ.biUnion (fun C =>
            ((B.filter (fun a => classKey249 Γ zc a = C)) ×ˢ
              (B.filter (fun a => classKey249 Γ zc a = C))).filter
              (fun q => q.1 + q.2 = m + m))).card := by
          rw [Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun C _ => rfl
      _ ≤ ((B ×ˢ B).filter (fun q => q.1 + q.2 = m + m)).card :=
          Finset.card_le_card hsub
      _ = rep40 B (m + m) := rfl
  calc (∑ C : Γ → ZMod 2 × ZMod 2,
        (B.filter (fun a => classKey249 Γ zc a = C)).card ^ 2)
      = ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ m ∈ B, rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m) :=
        Finset.sum_congr rfl fun C _ => (sum_rep40_class_eq_sq249 hpodd hR C).symm
    _ = ∑ m ∈ B, ∑ C : Γ → ZMod 2 × ZMod 2,
          rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m) :=
        Finset.sum_comm
    _ ≤ ∑ m ∈ B, rep40 B (m + m) :=
        Finset.sum_le_sum fun m _ => hper m
    _ = P40 B := rfl

/-- **Principal fraction** (`P40_B_ge249`): `|B|²/4^{|Γ|} ≤ P40(B)`
for reachable `B` (unconditional; Cauchy over the `≤4^{|Γ|}` classes). -/
theorem P40_B_ge249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    ((B.card : ℝ) ^ 2) / (4 : ℝ) ^ Γ.card ≤ ((P40 B : ℕ) : ℝ) := by
  have hsumNat := P40_B_ge_sum_sq249 hpodd hR
  have hsumCard := sum_card_class249 Γ zc B
  have hkeysF : Fintype.card (Γ → ZMod 2 × ZMod 2) = 4 ^ Γ.card := by
    rw [← Finset.card_univ]
    exact card_classKeys249 Γ
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Γ → ZMod 2 × ZMod 2 => (1 : ℝ))
    (fun C => ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
  have hsumR : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)) = (B.card : ℝ) := by
    have hcast : (((∑ C : Γ → ZMod 2 × ZMod 2,
        (B.filter (fun a => classKey249 Γ zc a = C)).card) : ℕ) : ℝ)
        = ((B.card : ℕ) : ℝ) := by exact_mod_cast hsumCard
    push_cast at hcast
    exact hcast
  have hsqR : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2)
      = ((∑ C : Γ → ZMod 2 × ZMod 2,
          (B.filter (fun a => classKey249 Γ zc a = C)).card ^ 2 : ℕ) : ℝ) := by
    push_cast
    rfl
  simp only [Finset.sum_const, Finset.card_univ, one_pow, nsmul_eq_mul, mul_one,
    one_mul] at hCS
  rw [hsumR, hkeysF] at hCS
  have hP40R : ((∑ C : Γ → ZMod 2 × ZMod 2,
        (B.filter (fun a => classKey249 Γ zc a = C)).card ^ 2 : ℕ) : ℝ)
      ≤ ((P40 B : ℕ) : ℝ) := by exact_mod_cast hsumNat
  rw [← hsqR] at hP40R
  push_cast at hCS
  have hpowpos : (0 : ℝ) < (4 : ℝ) ^ Γ.card := by positivity
  rw [div_le_iff₀ hpowpos]
  calc (B.card : ℝ) ^ 2 ≤ (4 : ℝ) ^ Γ.card
        * (∑ C : Γ → ZMod 2 × ZMod 2,
            ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2) := hCS
    _ ≤ (4 : ℝ) ^ Γ.card * ((P40 B : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hP40R hpowpos.le
    _ = ((P40 B : ℕ) : ℝ) * (4 : ℝ) ^ Γ.card := by rw [mul_comm]

/-! ## §6. The conditional dense weak form under `Equidist249`

`Equidist249` is the exact remaining input: a per-class principal-pair
lower bound `P40(Tr_C) ≥ |Tr_C|²/8` for every corrected refined class
`C`.  Numerics (§header): minimum observed ratio `0.1429>1/8`; the
constant `1/4` is false.  Given it, heredity (§5) + Cauchy +
`Dalt196(d)≥8·4^d` (`d≥1`) give the genuine weak form at every
reachable trace; `d=0` dense is vacuous and `d=0` threshold is
impossible. -/

/-- **Equidistribution input** (`Equidist249`): every corrected refined
class `C` of `Tr` carries at least `|Tr_C|²/8` midpoint triples. -/
def Equidist249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (Tr : Finset (ZMod p)) : Prop :=
  ∀ C : Γ → ZMod 2 × ZMod 2,
    ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2 / 8
      ≤ ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ)

/-- `8·4^d ≤ Dalt196(d)` for `d≥1`. -/
theorem eight_mul_pow_four_le_Dalt249 {d : ℕ} (hd : 1 ≤ d) :
    (8 : ℝ) * (4 : ℝ) ^ d ≤ Dalt196 d := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase : (420 : ℝ) ≤ 210 * ((d : ℝ) + 1) := by linarith
  have h1 : (420 : ℝ) ^ d ≤ (210 * ((d : ℝ) + 1)) ^ d :=
    pow_le_pow_left₀ (by norm_num) hbase d
  have h2 : (420 : ℝ) ^ d = (4 : ℝ) ^ d * (105 : ℝ) ^ d := by
    rw [show (420 : ℝ) = 4 * 105 by norm_num, mul_pow]
  have h3 : (105 : ℝ) ≤ (105 : ℝ) ^ d := by
    calc (105 : ℝ) = (105 : ℝ) ^ 1 := by norm_num
      _ ≤ (105 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h105 : (8 : ℝ) ≤ (256 / 43) * (105 : ℝ) ^ d := by
    calc (8 : ℝ) ≤ (256 / 43) * 105 := by norm_num
      _ ≤ (256 / 43) * (105 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hpos4 : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
  calc (8 : ℝ) * (4 : ℝ) ^ d ≤ ((256 / 43) * (105 : ℝ) ^ d) * (4 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right h105 hpos4
    _ = (256 / 43) * (420 : ℝ) ^ d := by
        have e : ((256 / 43) * (105 : ℝ) ^ d) * (4 : ℝ) ^ d
            = (256 / 43) * (420 : ℝ) ^ d := by
          rw [h2]
          ring
        exact e
    _ ≤ (256 / 43) * (210 * ((d : ℝ) + 1)) ^ d :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = Dalt196 d := rfl

/-- Cauchy over classes: `|S|²/4^{|Γ|} ≤ Σ_C |S_C|²`. -/
theorem sum_sq_class_ge249 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (S : Finset (ZMod p)) :
    ((S.card : ℝ) ^ 2) / (4 : ℝ) ^ Γ.card
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((S.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2 := by
  have hsumCard := sum_card_class249 Γ zc S
  have hkeysF : Fintype.card (Γ → ZMod 2 × ZMod 2) = 4 ^ Γ.card := by
    rw [← Finset.card_univ]
    exact card_classKeys249 Γ
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Γ → ZMod 2 × ZMod 2 => (1 : ℝ))
    (fun C => ((S.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
  have hsumR : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((S.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)) = (S.card : ℝ) := by
    have hcast : (((∑ C : Γ → ZMod 2 × ZMod 2,
        (S.filter (fun a => classKey249 Γ zc a = C)).card) : ℕ) : ℝ)
        = ((S.card : ℕ) : ℝ) := by exact_mod_cast hsumCard
    push_cast at hcast
    exact hcast
  simp only [Finset.sum_const, Finset.card_univ, one_pow, nsmul_eq_mul, mul_one,
    one_mul] at hCS
  rw [hsumR, hkeysF] at hCS
  push_cast at hCS
  have hpowpos : (0 : ℝ) < (4 : ℝ) ^ Γ.card := by positivity
  rw [div_le_iff₀ hpowpos]
  calc (S.card : ℝ) ^ 2 ≤ (4 : ℝ) ^ Γ.card
        * (∑ C : Γ → ZMod 2 × ZMod 2,
            ((S.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2) := hCS
    _ = (∑ C : Γ → ZMod 2 × ZMod 2,
            ((S.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2)
          * (4 : ℝ) ^ Γ.card := by rw [mul_comm]

/-- At `|Γ|=0` a reachable trace has `β≤1/2` (`B=univ`, `Tr⊆T0`,
`α₀≤1/2`): the dense case `β>1/2` is vacuous at `d=0`. -/
theorem beta_le_half_of_card_eq_zero249 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hΓcard : Γ.card = 0) :
    ((Tr.card : ℝ) / (B.card : ℝ)) ≤ 1 / 2 := by
  obtain ⟨-, -, -, -, -, hHΓ, -, -, -, hTrT0, -, -, hα0, hBeq⟩ :=
    reach_characterization249 hR
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hΓeq : Γ = ∅ := Finset.card_eq_zero.mp hΓcard
  have hHeq : H = ∅ := Finset.subset_empty.mp (hHΓ.trans (by rw [hΓeq]))
  have hBuniv : B = Finset.univ := by
    rw [hBeq]
    ext y
    simp [hΓeq, hHeq]
  have hBcard : (B.card : ℝ) = (p : ℝ) := by
    rw [hBuniv, Finset.card_univ, ZMod.card p]
  rw [hBcard]
  refine le_trans ?_ hα0
  exact (div_le_div_iff_of_pos_right hpposR).mpr
    (by exact_mod_cast Finset.card_le_card hTrT0)

/-- **Conditional genuine weak form at reachable traces**
(`weak_of_reach_equidist249`): Reach249 + Equidist249 + (`|Γ|≥1` or
`β≤1/2`) ⇒ `(|Tr|²β)/Dalt196(|Γ|) ≤ P40(Tr)`. -/
theorem weak_of_reach_equidist249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hEq : Equidist249 Γ zc Tr)
    (hdpos : 0 < Γ.card ∨ ((Tr.card : ℝ) / (B.card : ℝ)) ≤ 1 / 2) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, hTrB, -, hTrNe, -, -, -⟩ :=
    reach_characterization249 hR
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hBne : B.Nonempty := hTrNe.mono hTrB
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hTrposR : (0 : ℝ) < (Tr.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTrNe
  have hβle1 : (Tr.card : ℝ) / (B.card : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card hTrB) hBposR.le
  have hβnn : (0 : ℝ) ≤ (Tr.card : ℝ) / (B.card : ℝ) :=
    div_nonneg hTrposR.le hBposR.le
  have hP40ge : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
      ≤ ((P40 Tr : ℕ) : ℝ) := by
    have hNat := P40_ge_sum_class249 Γ zc Tr
    have hcast : (((∑ C : Γ → ZMod 2 × ZMod 2,
        P40 (Tr.filter (fun a => classKey249 Γ zc a = C))) : ℕ) : ℝ)
        ≤ ((P40 Tr : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast at hcast
    exact hcast
  have hsumEq : ((∑ C : Γ → ZMod 2 × ZMod 2,
        ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2) / 8)
      ≤ ((P40 Tr : ℕ) : ℝ) := by
    calc ((∑ C : Γ → ZMod 2 × ZMod 2,
          ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2) / 8)
        = ∑ C : Γ → ZMod 2 × ZMod 2,
            (((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2 / 8) := by
          rw [Finset.sum_div]
      _ ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
            ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun C _ => hEq C
      _ ≤ ((P40 Tr : ℕ) : ℝ) := hP40ge
  have hCauchy := sum_sq_class_ge249 Γ zc Tr
  have hmain : ((Tr.card : ℝ) ^ 2) / (8 * (4 : ℝ) ^ Γ.card)
      ≤ ((P40 Tr : ℕ) : ℝ) := by
    have hpos8 : (0 : ℝ) < (8 : ℝ) * (4 : ℝ) ^ Γ.card := by positivity
    have h1 : ((Tr.card : ℝ) ^ 2) / (8 * (4 : ℝ) ^ Γ.card)
        = (((Tr.card : ℝ) ^ 2) / (4 : ℝ) ^ Γ.card) / 8 := by
      rw [div_div]
      congr 1
      ring
    rw [h1]
    exact le_trans (div_le_div_of_nonneg_right hCauchy (by norm_num)) hsumEq
  refine le_trans ?_ hmain
  have hDaltpos : (0 : ℝ) < Dalt196 Γ.card := Dalt196_pos _
  have hpowpos : (0 : ℝ) < (8 : ℝ) * (4 : ℝ) ^ Γ.card := by positivity
  rw [div_le_div_iff₀ hDaltpos hpowpos]
  rcases hdpos with hdpos | hβle12
  · have hDge : (8 : ℝ) * (4 : ℝ) ^ Γ.card ≤ Dalt196 Γ.card :=
      eight_mul_pow_four_le_Dalt249 hdpos
    have h1 : ((Tr.card : ℝ) / (B.card : ℝ)) * (8 * (4 : ℝ) ^ Γ.card)
        ≤ Dalt196 Γ.card :=
      le_trans (by simpa using mul_le_mul_of_nonneg_right hβle1 hpowpos.le) hDge
    calc ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
          * (8 * (4 : ℝ) ^ Γ.card)
        = (Tr.card : ℝ) ^ 2
            * (((Tr.card : ℝ) / (B.card : ℝ)) * (8 * (4 : ℝ) ^ Γ.card)) := by ring
      _ ≤ (Tr.card : ℝ) ^ 2 * Dalt196 Γ.card :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  · -- `β ≤ 1/2` case: then `|Γ|=0`-conversion also holds directly even
    -- without `|Γ|=0` when `Dalt196(|Γ|) ≥ 16·4^{|Γ|}` fails at `d=0`
    -- only in the weaker form; use `β ≤ 1/2` with the `d=0` value when
    -- `|Γ|=0`, and the `d≥1` conversion otherwise.
    rcases Nat.eq_zero_or_pos Γ.card with hd0 | hdpos
    · rw [hd0]
      have hDalt0 : Dalt196 0 = 256 / 43 := by
        unfold Dalt196
        norm_num
      rw [hDalt0]
      have h1 : ((Tr.card : ℝ) / (B.card : ℝ)) * (8 * (4 : ℝ) ^ 0)
          = ((Tr.card : ℝ) / (B.card : ℝ)) * 8 := by norm_num
      have h2 : ((Tr.card : ℝ) / (B.card : ℝ)) * 8 ≤ 256 / 43 := by
        linarith [hβle12]
      calc ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
            * (8 * (4 : ℝ) ^ 0)
          = (Tr.card : ℝ) ^ 2
              * (((Tr.card : ℝ) / (B.card : ℝ)) * 8) := by
            have e : (8 : ℝ) * (4 : ℝ) ^ 0 = 8 := by norm_num
            rw [e]
            ring
        _ ≤ (Tr.card : ℝ) ^ 2 * (256 / 43) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    · have hDge : (8 : ℝ) * (4 : ℝ) ^ Γ.card ≤ Dalt196 Γ.card :=
        eight_mul_pow_four_le_Dalt249 hdpos
      have h1 : ((Tr.card : ℝ) / (B.card : ℝ)) * (8 * (4 : ℝ) ^ Γ.card)
          ≤ Dalt196 Γ.card :=
        le_trans (by simpa using mul_le_mul_of_nonneg_right hβle1 hpowpos.le) hDge
      calc ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
            * (8 * (4 : ℝ) ^ Γ.card)
          = (Tr.card : ℝ) ^ 2
              * (((Tr.card : ℝ) / (B.card : ℝ)) * (8 * (4 : ℝ) ^ Γ.card)) := by ring
        _ ≤ (Tr.card : ℝ) ^ 2 * Dalt196 Γ.card :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- **Dense weak form at reachable traces** (`weak_dense_of_reach_equidist249`):
Reach249 + Equidist249 + `β_Tr>1/2` ⇒ genuine weak form. -/
theorem weak_dense_of_reach_equidist249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hEq : Equidist249 Γ zc Tr)
    (hβdense : (1 / 2 : ℝ) < (Tr.card : ℝ) / (B.card : ℝ)) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos Γ.card with hd0 | hdpos
  · have hle := beta_le_half_of_card_eq_zero249 hR hd0
    linarith [hle, hβdense]
  · exact weak_of_reach_equidist249 hpodd hR hEq (Or.inl hdpos)

/-- **Threshold weak form at reachable traces**
(`weak_threshold_of_reach_equidist249`): Reach249 + Equidist249 +
`4 ≤ α₀·|signedSpan108 Γ|` (+ β-floor, unused given Equidist) ⇒
genuine weak form.  The threshold is used only to exclude `|Γ|=0`
(`α₀≤1/2`, `|signedSpan108 ∅|=1`). -/
theorem weak_threshold_of_reach_equidist249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hEq : Equidist249 Γ zc Tr)
    (hthresh : 4 ≤ ((T0.card : ℝ) / (p : ℝ))
      * ((signedSpan108 Γ).card : ℝ))
    (_hβfloor : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
        + 2 * ((Γ.card - Γ0.card : ℕ) : ℝ)))
      ≤ (Tr.card : ℝ) / (B.card : ℝ)) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hα0, -⟩ :=
    reach_characterization249 hR
  have hdpos : 0 < Γ.card := by
    rcases Nat.eq_zero_or_pos Γ.card with hd0 | hdpos
    · exfalso
      have hΓeq : Γ = ∅ := Finset.card_eq_zero.mp hd0
      rw [hΓeq, Erdos787Analytic.Sub183HMcardHunif.signedSpan108_empty183] at hthresh
      simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hthresh
      linarith [hthresh, hα0]
    · exact hdpos
  exact weak_of_reach_equidist249 hpodd hR hEq (Or.inl hdpos)

/-! ## §7. First-form corollary at dense `iteration162` terminals

At a dense terminal trace (the `hdense` branch of `iteration162`,
which stops with the linear `second_stop161` form), Reach249 +
Equidist249 + the TraceAlt242 floors give the genuine weak form at
the trace (§6), hence the first form at `T0` by `first_of_trace245`.
The Alt1b terminal (`β≤1/2`) is covered by the same Lean proof
*given* Equidist249 there (`weak_threshold_of_reach_equidist249`
with the fuel threshold `α₀|M|≥4`), but Equidist249 at Alt1b
terminals is not established by the numerics — see header. -/

/-- **First form from a dense reachable terminal**
(`first_form_of_dense_terminal249`). -/
theorem first_form_of_dense_terminal249 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p) (T0 : Finset (ZMod p))
    (hT0ne : T0.Nonempty)
    (hαle : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ)
      ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0
      ((bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b))
      (T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b))
      zc rc wc dv sg H Γ B Tr)
    (hEq : Equidist249 Γ zc Tr)
    (hβdense : (1 / 2 : ℝ) < (Tr.card : ℝ) / (B.card : ℝ))
    (s : ℕ) (D : ℝ)
    (hΓcard : Γ.card = Γ0.card + s)
    (hs : (s : ℝ)
      ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2)
    (hfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ))
    (hDle : D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
    (hβfloor : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
        + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) / (B.card : ℝ)) :
    (T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hTrT0, -, -, -, -⟩ :=
    reach_characterization249 hR
  exact Erdos787Analytic.Sub245Dense.first_of_trace245 hT0ne hαle
    hΓ0le hΓcard hs hfloor hDle hβfloor hTrT0
    (weak_dense_of_reach_equidist249 hpodd hR hEq hβdense)

end Erdos787Analytic.Sub249ReachDense

#print axioms Erdos787Analytic.Sub249ReachDense.theta_midpoint249
#print axioms Erdos787Analytic.Sub249ReachDense.reach_characterization249
#print axioms Erdos787Analytic.Sub249ReachDense.midpoint_mem_B249
#print axioms Erdos787Analytic.Sub249ReachDense.P40_ge_sum_class249
#print axioms Erdos787Analytic.Sub249ReachDense.P40_B_ge249
#print axioms Erdos787Analytic.Sub249ReachDense.weak_dense_of_reach_equidist249
#print axioms Erdos787Analytic.Sub249ReachDense.weak_threshold_of_reach_equidist249
#print axioms Erdos787Analytic.Sub249ReachDense.first_form_of_dense_terminal249
