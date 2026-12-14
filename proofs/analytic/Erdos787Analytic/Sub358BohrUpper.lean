import Erdos787Analytic.Sub355DblEta2
import Erdos787Analytic.BohrSets
import Erdos787Analytic.Sub249ReachDense

/-!
# Sub277: `|Bohr(Γ,t)| ≤ |G|/17` in `ZMod p` from one coordinate

Scratch only: `C:\Temp\opencode\sub277_bohrupper.lean` (+ report
`C:\Temp\opencode\sub277_bohrupper.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub277_bohrupper.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub358BohrUpper`.

Route (see report for why the suggested product formula is **not** used):
the in-tree `DissociatedSet` (ChangDissociated: subset sums distinct,
coefficients `0/1` only) does **not** imply joint surjectivity of
`x ↦ (γx)_{γ∈Γ}` (e.g. `{χ, 2χ}` is dissociated for `p > 3` but its
evaluation image is the diagonal `{(z, z²)}`), so no product formula
`∏(2t + 1/p)` is available.  The `/17` bound is instead proved from a
**single coordinate**: `Bohr(Γ,t) ⊆ Bohr({γ},t)`, and for one nontrivial
`γ` on `ZMod p` (prime) the signed representative
`sval249 p (kappa249 γ) x.val ∈ ℤ` of `γx` (Sub249) is injective in `x`,
satisfies `4·|sval| ≤ t·p` on the Bohr set (Jordan), and hence the
Bohr set injects into `Icc (-⌊tp/4⌋₊) ⌊tp/4⌋₊`, of cardinal
`≤ tp/2 + 1`.  At `t ≤ 1/25` and `p ≥ 100` this is `≤ p/50 + 1 ≤ p/17`.
Dissociativity is used only to extract `γ ≠ 0` from a nonempty `Γ`
(`0 ∈ Γ` would give subset sums `{0} = ∅`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub249ReachDense

namespace Erdos787Analytic.Sub358BohrUpper

set_option maxHeartbeats 800000

/-! ## §1. The signed representative: cast formula and injectivity -/

/-- The signed representative `sval249 p k v`, cast to `ZMod p`, is
`k·v mod p` (from `p·q249 + sval249 = k·v`). -/
theorem sval249_cast277 {p k v : ℕ} (hp : 0 < p) :
    ((sval249 p k v : ℤ) : ZMod p) = ((k : ZMod p)) * ((v : ℕ) : ZMod p) := by
  have h := p_mul_q249_add_sval249 (p := p) (k := k) (v := v) hp
  have h2 := congrArg (fun z : ℤ => (z : ZMod p)) h
  push_cast at h2
  simpa using h2

/-- **Injectivity of the signed representative** at a unit frequency
`0 < k < p` (`p` prime): `sval249 p k v` determines `v < p`.  Proof:
cast to `ZMod p`, cancel `k ≠ 0`, take `ZMod.val`. -/
theorem sval249_inj277 {p k v w : ℕ} (hp : p.Prime) (hk0 : k ≠ 0) (hklt : k < p)
    (hv : v < p) (hw : w < p) (h : sval249 p k v = sval249 p k w) : v = w := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hc := congrArg (fun z : ℤ => (z : ZMod p)) h
  rw [sval249_cast277 hp.pos, sval249_cast277 hp.pos] at hc
  have hkne : ((k : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
    omega
  have hvcast : ((v : ℕ) : ZMod p) = ((w : ℕ) : ZMod p) :=
    mul_left_cancel₀ hkne hc
  have hval := congrArg ZMod.val hvcast
  rwa [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hw] at hval

/-- `kappa249 γ ≠ 0` for a nontrivial character `γ` of `ZMod p`
(if `κ = 0` then `γ x = exp(0) = 1` for all `x`). -/
theorem kappa249_ne_zero277 {p : ℕ} [Fact p.Prime] {γ : AddChar (ZMod p) ℂ}
    (hγ : γ ≠ 0) : kappa249 γ ≠ 0 := by
  intro hk
  apply hγ
  apply AddChar.ext
  intro x
  rw [gamma_eq_exp_kappa249, hk]
  simp

/-! ## §2. Jordan bound for the signed representative on a Bohr set -/

/-- **Jordan bound**: `x ∈ Bohr({γ}, t)` implies
`4·|sval249 p (kappa249 γ) x.val| ≤ t·p` (real form).  From
`‖γx - 1‖ = 2·sin(π|θ|)`, `sin(π|θ|) ≥ 2|θ|` (`Real.mul_le_sin`),
`θ = sval/p` (Sub249; pattern of Sub273 `abs_sval_le259`). -/
theorem four_mul_abs_sval_le277 {p : ℕ} [Fact p.Prime] {γ : AddChar (ZMod p) ℂ}
    {t : ℝ} {x : ZMod p} (hx : x ∈ bohrSet {γ} t) :
    (4 : ℝ) * |(sval249 p (kappa249 γ) x.val : ℝ)| ≤ t * (p : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hppos : 0 < p := hpprime.pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
  have hnorm : ‖γ x - 1‖ ≤ t :=
    mem_bohrSet.mp hx γ (Finset.mem_singleton_self γ)
  set θ : ℝ := theta249 p (kappa249 γ) x.val with hθdef
  have hθhalf : |θ| ≤ 1 / 2 := abs_theta249_le_half hppos
  have hnormeq : ‖γ x - 1‖ = 2 * Real.sin (Real.pi * |θ|) := by
    rw [gamma_eq_exp_theta249, norm_exp_sub_one249,
      show (2 * Real.pi * θ) / 2 = Real.pi * θ by ring,
      abs_sin_pi_mul_abs249 hθhalf]
  have hjordan := Real.mul_le_sin (x := Real.pi * |θ|)
    (mul_nonneg Real.pi_pos.le (abs_nonneg θ))
    (by have h := mul_le_mul_of_nonneg_left hθhalf Real.pi_pos.le
        linarith [h])
  have hid : (2 : ℝ) / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by
    rw [div_mul_eq_mul_div, show (2 : ℝ) * (Real.pi * |θ|) = (2 * |θ|) * Real.pi by ring,
      mul_div_cancel_right₀ _ Real.pi_ne_zero]
  rw [hid] at hjordan
  have h4θ : (4 : ℝ) * |θ| ≤ t := by linarith [hjordan, hnorm, hnormeq]
  have heq : (4 : ℝ) * |θ| * (p : ℝ) = 4 * |(sval249 p (kappa249 γ) x.val : ℝ)| := by
    rw [hθdef]
    unfold theta249
    rw [abs_div, abs_of_pos hpR]
    field_simp
  have hmul := mul_le_mul_of_nonneg_right h4θ hpR.le
  rw [heq] at hmul
  exact hmul

/-! ## §3. Singleton bound: counting signed representatives -/

/-- **Singleton counting bound**: for `γ ≠ 0` on `ZMod p` (prime),
`0 ≤ c`, `t ≤ c`,
`|Bohr({γ},t)| ≤ (p·c)/2 + 1` (real).  The map
`x ↦ sval249 p (kappa249 γ) x.val` is injective and lands in
`Icc (-⌊pc/4⌋₊) ⌊pc/4⌋₊` on the Bohr set. -/
theorem card_bohrSet_singleton_le277_aux {p : ℕ} [Fact p.Prime]
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) {t c : ℝ} (hc0 : 0 ≤ c) (htc : t ≤ c) :
    ((bohrSet {γ} t).card : ℝ) ≤ (p : ℝ) * c / 2 + 1 := by
  classical
  have hpprime : p.Prime := Fact.out
  have hppos : 0 < p := hpprime.pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  set κ : ℕ := kappa249 γ with hκdef
  set M : ℕ := ⌊(p : ℝ) * c / 4⌋₊ with hMdef
  have hκ0 : κ ≠ 0 := kappa249_ne_zero277 hγ
  have hκlt : κ < p := kappa249_lt γ
  have hMge : (0 : ℝ) ≤ (p : ℝ) * c / 4 :=
    div_nonneg (mul_nonneg hpR.le hc0) (by norm_num)
  have hmaps : ∀ x ∈ bohrSet {γ} t,
      sval249 p κ x.val ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro x hx
    rw [Finset.mem_Icc]
    have h4 : (4 : ℝ) * |(sval249 p κ x.val : ℝ)| ≤ t * (p : ℝ) :=
      four_mul_abs_sval_le277 hx
    have htcp : t * (p : ℝ) ≤ c * (p : ℝ) :=
      mul_le_mul_of_nonneg_right htc hpR.le
    have hsvalR : |(sval249 p κ x.val : ℝ)| ≤ (p : ℝ) * c / 4 := by
      have heq : (p : ℝ) * c / 4 = c * (p : ℝ) / 4 := by ring
      rw [heq]
      linarith [h4, htcp]
    have hnatle : (sval249 p κ x.val).natAbs ≤ M := by
      have hcast : (((sval249 p κ x.val).natAbs : ℕ) : ℝ)
          = |(sval249 p κ x.val : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hMdef]
      apply Nat.le_floor
      rw [hcast]
      exact hsvalR
    have habsint : |sval249 p κ x.val| ≤ (M : ℤ) := by
      have h1 : (((sval249 p κ x.val).natAbs : ℕ) : ℤ) ≤ (M : ℤ) := by
        exact_mod_cast hnatle
      rwa [Int.natCast_natAbs] at h1
    exact abs_le.mp habsint
  have hinjOn : Set.InjOn (fun x : ZMod p => sval249 p κ x.val) ↑(bohrSet {γ} t) := by
    intro x _ y _ hxy
    have hval : x.val = y.val :=
      sval249_inj277 hpprime hκ0 hκlt (ZMod.val_lt x) (ZMod.val_lt y) hxy
    have hxeq : ((x.val : ℕ) : ZMod p) = x := by
      rw [ZMod.natCast_val]
      exact ZMod.cast_id p x
    have hyeq : ((y.val : ℕ) : ZMod p) = y := by
      rw [ZMod.natCast_val]
      exact ZMod.cast_id p y
    rw [← hxeq, ← hyeq, hval]
  have hcardle : (bohrSet {γ} t).card ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
    Finset.card_le_card_of_injOn _ hmaps hinjOn
  have hIcccard : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  have hcardR : ((bohrSet {γ} t).card : ℝ) ≤ (2 : ℝ) * (M : ℝ) + 1 := by
    have hle : (bohrSet {γ} t).card ≤ 2 * M + 1 := by rwa [hIcccard] at hcardle
    have hcast : ((bohrSet {γ} t).card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    push_cast at hcast
    linarith [hcast]
  have hMle : (M : ℝ) ≤ (p : ℝ) * c / 4 := Nat.floor_le hMge
  linarith [hcardR, hMle]

/-- **Singleton `/17` bound at `t ≤ 1/25`**: `p ≥ 100` prime,
`γ ≠ 0` on `ZMod p` gives `|Bohr({γ},t)| ≤ p/50 + 1 ≤ p/17`. -/
theorem card_bohrSet_singleton_le_div277 {p : ℕ} [Fact p.Prime] (hp100 : 100 ≤ p)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) {t : ℝ} (ht : t ≤ 1 / 25) :
    ((bohrSet {γ} t).card : ℝ) ≤ (p : ℝ) / 17 := by
  have h := card_bohrSet_singleton_le277_aux hγ (by norm_num : (0 : ℝ) ≤ 1 / 25) ht
  have hp100R : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp100
  linarith [h, hp100R]

/-- **Singleton `/17` bound at `t ≤ 1/50`** (the assigned threshold;
a corollary of the `1/25` form). -/
theorem card_bohrSet_singleton_le_div277_50 {p : ℕ} [Fact p.Prime] (hp100 : 100 ≤ p)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) {t : ℝ} (ht : t ≤ 1 / 50) :
    ((bohrSet {γ} t).card : ℝ) ≤ (p : ℝ) / 17 :=
  card_bohrSet_singleton_le_div277 hp100 hγ (by linarith [ht])

/-! ## §4. From one coordinate to `Γ`: dissociativity extracts `γ ≠ 0` -/

/-- A member of a dissociated set of characters is nontrivial:
`0 ∈ Γ` would give the distinct subset sums `{0}` and `∅`, both `0`. -/
theorem ne_zero_of_mem_dissociated277 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Γ : Finset (AddChar G ℂ)} (hdis : DissociatedSet Γ) {γ : AddChar G ℂ}
    (hγ : γ ∈ Γ) : γ ≠ 0 := by
  intro hγ0
  subst hγ0
  have hsum : (∑ a ∈ ({0} : Finset (AddChar G ℂ)), a)
      = ∑ a ∈ (∅ : Finset (AddChar G ℂ)), a := by simp
  have h := hdis {0} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hγ))
    ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _)) hsum
  simp at h

/-- **General-`Γ` form (no dissociativity needed)**: one nontrivial
`γ ∈ Γ` on `ZMod p` (`p ≥ 100` prime), `t ≤ 1/25`, gives
`|Bohr(Γ,t)| ≤ |G|/17` by monotonicity `Bohr(Γ,t) ⊆ Bohr({γ},t)`.
This is the form applicable to the arbitrary `Γ` of Sub291 stage1. -/
theorem bohr_card_le_div277_of_exists {p : ℕ} [Fact p.Prime] (hp100 : 100 ≤ p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {t : ℝ} (ht : t ≤ 1 / 25)
    (hex : ∃ γ ∈ Γ, γ ≠ 0) :
    ((bohrSet Γ t).card : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) / 17 := by
  obtain ⟨γ, hγ, hγne⟩ := hex
  have hsub : bohrSet Γ t ⊆ bohrSet {γ} t := by
    intro x hx
    rw [mem_bohrSet] at hx ⊢
    intro ψ hψ
    have hψγ : ψ = γ := Finset.mem_singleton.mp hψ
    exact hx ψ (by rw [hψγ]; exact hγ)
  have hcardle : ((bohrSet Γ t).card : ℝ) ≤ ((bohrSet {γ} t).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsing := card_bohrSet_singleton_le_div277 hp100 hγne ht
  rw [ZMod.card p]
  exact le_trans hcardle hsing

/-- **`bohr_card_le_div277` (assigned form)**: `p ≥ 100` prime,
`Γ ⊆ AddChar (ZMod p) ℂ` dissociated (in-tree `DissociatedSet`) and
nonempty, `t ≤ 1/50`, gives `|Bohr(Γ,t)| ≤ |G|/17`.  (Proved via the
stronger `t ≤ 1/25`/`∃γ≠0` form above; dissociativity supplies
`γ ≠ 0`.) -/
theorem bohr_card_le_div277 {p : ℕ} [Fact p.Prime] (hp100 : 100 ≤ p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ)
    (hne : Γ.Nonempty) {t : ℝ} (ht : t ≤ 1 / 50) :
    ((bohrSet Γ t).card : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) / 17 := by
  obtain ⟨γ, hγ⟩ := hne
  exact bohr_card_le_div277_of_exists hp100 (by linarith [ht])
    ⟨γ, hγ, ne_zero_of_mem_dissociated277 hdis hγ⟩

#print axioms bohr_card_le_div277
#print axioms bohr_card_le_div277_of_exists
#print axioms card_bohrSet_singleton_le_div277

end Erdos787Analytic.Sub358BohrUpper
