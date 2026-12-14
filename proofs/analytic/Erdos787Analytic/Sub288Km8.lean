import Erdos787Analytic.Sub281Km6
import Erdos787Analytic.Sub282Km58

/-!
# Sub262 (KM §8 assignment): Lemma 8.4 (`svr-local`), Proposition 8.9
(embedding), Proposition 8.10 -- transport core modulo named inputs

Scratch only: `C:\Temp\opencode\sub262_km8.lean` (+ report
`C:\Temp\opencode\sub262_km8.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub262_km8.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §8 (see report for verbatim
Prop 8.9, Lem 8.4, Prop 8.10, plus Def 8.6/8.7/8.8 and Lem 8.5).

What is proved unconditionally here (tree inputs: Sub281Km6 boxes/
Freiman-2, Sub282Km58 Lem 5.8/5.9 local, Sub270Km44 density layer,
Sub276Km5 convolution/spectral layer):

* §1 density basics for `densR259`/`starDens259`;
* §2 the sub-level extraction ending the paper's proof of Lem 8.4:
  `⟨P',f⟩ ≤ ε/4` (for `f = 𝟙{(A⋆A) ≤ 1+ε}`) implies
  `⟨P',A⋆A⟩ ≥ 1+ε/2` (`inner_star_ge_of_inner_ind_le262`);
* §3 the translate extraction ending Lem 8.4: `⟨P',A⋆A⟩ ≥ 1+η`
  implies some translate `P'+b` (`b ∈ A`) has density
  `≥ (1+η)·|A|/|G|` (`exists_translate_density_ge262`);
* §4 Freiman 2-homomorphisms over general abelian groups, safety,
  and representation-count preservation `R_{φ(A)}(2φz) = R_A(2z)`;
* §5 the middle-slice arithmetic (Def 8.6) behind safety:
  `x+y ≡ 2z (mod N)` forces `x+y = 2z` for `x,y` in the upper
  portion and `z` in the middle slice;
* §6 convolution counting `(A*A)(x) = |G|/|A|²·R_A^+(x)` and the
  pointwise bound `(φ(A)*φ(A))(2φz) ≤ 1/4` from niceness criterion
  (4) (paper eq. after Def 8.8, Prop 8.9 proof);
* §7 the Prop 8.9 local-norm transport via Sub282 Lem 5.8 + Lem 5.9:
  `‖φ(A)*φ(A)-1‖_{k,T_θ(B⋆B)} ≥ 1/2` implies
  `‖φ(A)⋆φ(A)‖_{k',B⋆B} ≥ 1+1/4` with `k' ≤ 22k`
  (`prop89_transport262`), and the averaging-to-deviation step
  (`deviation_of_locExpect_ge262`, paper's `2^{(d+1)/k} ≤ 3/2` choice);
* §8 proper generalized progressions (new definition), translation
  closure, and the Lem 8.4 assembly (`lemma84_of_inputs262`) modulo
  three explicitly-named stage inputs packaging Cor 7.10 (smoothing),
  Cor 4.13 (local sifting), and Lem 8.5 + Prop 7.7 (Schoen--Sisask
  invariance + large progression in a Bohr set); §9 chains
  Prop 8.9's conclusion (as a stage input) through Lem 8.4 to a
  Freiman-2 pullback.

Not proved here (see report): the three stage inputs themselves
(Cor 7.10 smoothing chain, Cor 4.13 local sifting, Lem 8.5
Schoen--Sisask + Prop 7.7), the derivation of the Prop 8.9 averaging
bound `⟨D,|φ(A)*φ(A)-1|^k⟩ ≥ 2^{-(d+1)}(3/4)^k` from niceness (3)
(including the Bohr identification of `B = {2φ(b)}` and its
regularity), the `ZMod`-product assembly of §5 into safety for
`Prop 7.17`, and Prop 8.10 itself. Nothing here discharges
`KMInput230` (Sub230).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub281Km6

namespace Erdos787Analytic.Sub288Km8

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Notation helpers

`innerExp259 W f` (KM `⟨W,f⟩`) is definitionally Sub282's
`locExpect261 W f`; `starDens259 A` is `A⋆A` for the density of `A`;
`convR260` is `*`. -/

theorem innerExp_eq_locExpect262 (W f : G → ℝ) :
    innerExp259 W f = locExpect261 W f := rfl

theorem starDens_eq_cross262 (A : Finset G) :
    starDens259 A = crossCorrR259 (densR259 A) (densR259 A) := rfl

theorem innerExp_comm262 (f g : G → ℝ) :
    innerExp259 f g = innerExp259 g f := by
  unfold innerExp259 expectReal259
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **Sub-level indicator** of Lem 8.4's proof:
`f(x) = 𝟙{(A⋆A)(x) ≤ 1+ε}`. -/
noncomputable def subInd262 (A : Finset G) (ε : ℝ) : G → ℝ :=
  fun x => if starDens259 A x ≤ 1 + ε then (1 : ℝ) else 0

/-! ## §1. Density basics -/

theorem densR262_nonneg (A : Finset G) (x : G) : 0 ≤ densR259 A x := by
  unfold densR259
  split_ifs <;> positivity

/-- `densR259 A` is a KM density function (`𝔼_x A(x) = 1`). -/
theorem isDensity_densR262 {A : Finset G} (hA : A.Nonempty) :
    isDensity260 (densR259 A) := by
  refine ⟨fun x => densR262_nonneg A x, ?_⟩
  have hAne : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
  have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
  unfold expectReal259 densR259
  rw [Finset.sum_ite_mem Finset.univ A
    (fun x => (Fintype.card G : ℝ) / (A.card : ℝ))]
  rw [Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- `starDens259 B = B⋆B` is a KM density function. -/
theorem isDensity_starDens262 {B : Finset G} (hB : B.Nonempty) :
    isDensity260 (starDens259 B) :=
  ⟨fun x => starDens259_nonneg hB x, expectReal_starDens259 hB⟩

/-- `B⋆B` is spectrally positive (Sub276 `specPos_cross_self260`). -/
theorem specPos_starDens262 (B : Finset G) :
    specPos260 (starDens259 B) :=
  specPos_cross_self260 (densR259 B)

/-- Monotonicity of `⟨W,·⟩` for `W ≥ 0` (via Sub282 `locExpect261_mono`). -/
theorem innerExp_mono262 {W : G → ℝ} (hW : ∀ x, 0 ≤ W x) {f g : G → ℝ}
    (hfg : ∀ x, f x ≤ g x) : innerExp259 W f ≤ innerExp259 W g :=
  locExpect261_mono hW hfg

/-! ## §2. Sub-level extraction (end of the paper's Lem 8.4 proof)

Paper (lines 2943-2950): `⟨P',f⟩ ≤ ε/4` for
`f(x) = 𝟙{(A⋆A)(x) ≤ 1+ε}` gives
`⟨P',A⋆A⟩ ≥ (1-ε/4)(1+ε) ≥ 1+ε/2`. -/

theorem inner_star_ge_of_inner_ind_le262 {A P : Finset G}
    (hA : A.Nonempty) (hP : P.Nonempty) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hPf : innerExp259 (densR259 P) (subInd262 A ε) ≤ ε / 4) :
    1 + ε / 2 ≤ innerExp259 (densR259 P) (starDens259 A) := by
  have hpoint : ∀ x, (1 + ε) * (1 - subInd262 A ε x) ≤ starDens259 A x := by
    intro x
    unfold subInd262
    by_cases hx : starDens259 A x ≤ 1 + ε
    · rw [if_pos hx]
      have hnn := starDens259_nonneg hA x
      simp only [sub_self, mul_zero]
      exact hnn
    · rw [if_neg hx]
      have hgt : 1 + ε < starDens259 A x := lt_of_not_ge hx
      simp only [sub_zero, mul_one]
      exact hgt.le
  have hmono : innerExp259 (densR259 P)
        (fun x => (1 + ε) * (1 - subInd262 A ε x))
      ≤ innerExp259 (densR259 P) (starDens259 A) :=
    innerExp_mono262 (fun x => densR262_nonneg P x) hpoint
  have hLHS : innerExp259 (densR259 P)
        (fun x => (1 + ε) * (1 - subInd262 A ε x))
      = (1 + ε) * (1 - innerExp259 (densR259 P) (subInd262 A ε)) := by
    have hD : isDensity260 (densR259 P) := isDensity_densR262 hP
    rw [innerExp_eq_locExpect262, innerExp_eq_locExpect262]
    have h1 : locExpect261 (densR259 P) (fun _ => (1 : ℝ)) = 1 :=
      locExpect261_const hD 1
    have hsub_eq : (fun x => (1 + ε) * (1 - subInd262 A ε x))
        = fun x => (1 + ε) * ((fun _ => (1 : ℝ)) x - subInd262 A ε x) := rfl
    rw [hsub_eq, locExpect261_const_mul, locExpect261_sub, h1]
  rw [hLHS] at hmono
  have hge : (1 + ε) * (1 - ε / 4)
      ≤ (1 + ε) * (1 - innerExp259 (densR259 P) (subInd262 A ε)) :=
    mul_le_mul_of_nonneg_left (by linarith [hPf]) (by linarith)
  have hfinal : 1 + ε / 2 ≤ (1 + ε) * (1 - ε / 4) := by
    nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hε1)]
  exact le_trans hfinal (le_trans hge hmono)

/-! ## §3. Translate extraction (end of the paper's Lem 8.4 proof)

Paper (line 2950): `⟨P',A⋆A⟩ ≥ 1+η` implies
`⟨P'',A⟩ ≥ 1+η` for some further translate `P''` of `P'`, i.e.
`|A∩P''|/|P''| ≥ (1+η)|A|/|G|`. Counting proof: with
`S = #{(a,b) ∈ A² : a-b ∈ P'} = ∑_{b∈A} |A ∩ (P'+b)|`, the inner
product is `|G|·S/(|A|²|P'|)`, so some `b` has
`|A∩(P'+b)| ≥ S/|A|`. -/

/-- For fixed `b`, the number of `a ∈ A` with `a-b ∈ P` is
`|A ∩ (P+b)|`. -/
theorem card_filter_sub_mem_eq262 {A P : Finset G} (b : G) :
    (A.filter (fun a => a - b ∈ P)).card
      = (A ∩ P.image (fun p => p + b)).card := by
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨haA, hab⟩
    exact ⟨haA, a - b, hab, by abel⟩
  · rintro ⟨haA, p, hp, rfl⟩
    refine ⟨haA, ?_⟩
    have heq : p + b - b = p := by abel
    rw [heq]
    exact hp

theorem exists_translate_density_ge262 {A P : Finset G}
    (hA : A.Nonempty) (hP : P.Nonempty) {η : ℝ}
    (h : 1 + η ≤ innerExp259 (densR259 P) (starDens259 A)) :
    ∃ b ∈ A, (1 + η) * (A.card : ℝ) * (P.card : ℝ)
      ≤ ((A ∩ P.image (fun p => p + b)).card : ℝ) * (Fintype.card G : ℝ) := by
  classical
  have hApos : (0 : ℝ) < (A.card : ℝ) := cardA_posR259 hA
  have hPpos : (0 : ℝ) < (P.card : ℝ) := cardA_posR259 hP
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259 (G := G)
  set c : ℝ := (Fintype.card G : ℝ) / (P.card : ℝ) with hcdef
  set S : ℝ := ∑ b ∈ A, ((A ∩ P.image (fun p => p + b)).card : ℝ) with hSdef
  -- Expand the inner product by counting differences in `P`.
  have hS_eq : innerExp259 (densR259 P) (starDens259 A)
      = (c * S) / ((A.card : ℝ) ^ 2) := by
    rw [innerExp_comm262, innerExp_starDens259 hA]
    have hterm : ∀ a ∈ A, ∀ b ∈ A,
        densR259 P (a - b) = (if a - b ∈ P then c else 0) := by
      intro a _ b _
      by_cases h : a - b ∈ P <;> simp [densR259, h, hcdef]
    rw [Finset.sum_congr rfl (fun a ha =>
      Finset.sum_congr rfl (fun b hb => hterm a ha b hb)), Finset.sum_comm]
    have hinner_eq : (∑ b ∈ A, ∑ a ∈ A, (if a - b ∈ P then c else 0))
        = c * S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have hfactor : ∀ a ∈ A,
          (if a - b ∈ P then c else 0)
            = (if a - b ∈ P then (1 : ℝ) else 0) * c := by
        intro a _
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, Finset.sum_boole,
        card_filter_sub_mem_eq262 b]
      ring
    rw [hinner_eq]
  -- Averaging over `b ∈ A`: some translate has `≥ S/|A|` points.
  obtain ⟨b, hbA, hbge⟩ : ∃ b ∈ A,
      S ≤ (A.card : ℝ) * ((A ∩ P.image (fun p => p + b)).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hlt := Finset.sum_lt_sum_of_nonempty hA (fun b' hb' => hcon b' hb')
    rw [← Finset.mul_sum, ← hSdef, Finset.sum_const, nsmul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  -- Algebra: `(1+η) ≤ (|G|/|P|·S)/|A|²` and `S ≤ |A|·|A∩(P+b)|`.
  rw [hS_eq] at h
  have hX1 : (1 + η) * (A.card : ℝ) ^ 2 ≤ c * S :=
    (le_div_iff₀ (show (0 : ℝ) < (A.card : ℝ) ^ 2 by positivity)).mp h
  have hX2 : (1 + η) * (A.card : ℝ) ^ 2 * (P.card : ℝ)
      ≤ (Fintype.card G : ℝ) * S := by
    have hmul := mul_le_mul_of_nonneg_right hX1 hPpos.le
    have heq : c * S * (P.card : ℝ) = (Fintype.card G : ℝ) * S := by
      rw [hcdef]
      field_simp
    rwa [heq] at hmul
  have hX3 : (1 + η) * (A.card : ℝ) ^ 2 * (P.card : ℝ)
      ≤ (Fintype.card G : ℝ)
        * ((A.card : ℝ) * ((A ∩ P.image (fun p => p + b)).card : ℝ)) :=
    le_trans hX2 (mul_le_mul_of_nonneg_left hbge hGpos.le)
  refine ⟨b, hbA, ?_⟩
  have hgoal_mul : ((1 + η) * (A.card : ℝ) * (P.card : ℝ)) * (A.card : ℝ)
      ≤ (((A ∩ P.image (fun p => p + b)).card : ℝ)
        * (Fintype.card G : ℝ)) * (A.card : ℝ) := by
    have e1 : ((1 + η) * (A.card : ℝ) * (P.card : ℝ)) * (A.card : ℝ)
        = (1 + η) * (A.card : ℝ) ^ 2 * (P.card : ℝ) := by ring
    have e2 : (((A ∩ P.image (fun p => p + b)).card : ℝ)
          * (Fintype.card G : ℝ)) * (A.card : ℝ)
        = (Fintype.card G : ℝ)
          * ((A.card : ℝ) * ((A ∩ P.image (fun p => p + b)).card : ℝ)) := by ring
    rw [e1, e2]
    exact hX3
  exact le_of_mul_le_mul_right hgoal_mul hApos

/-! ## §4. Freiman 2-homomorphisms over general groups, safety, counts

Sub281's `Freiman2Hom261` is for `ℤ^r → ℤ^{r'}`; Prop 8.9 needs maps
into a general finite abelian group `G = ∏ ℤ_{N_i}`. We repeat the
notion over general `H, K`, plus the paper's notion of a `t`-safe set
(Def 7.16 at `t = 2`): `B` is safe for `φ : A → G` if on every
translate `B+θ` the restriction is a Freiman 2-homomorphism. -/

variable {H K : Type*} [AddCommGroup H] [AddCommGroup K]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

/-- Freiman 2-homomorphism over general abelian groups (KM Def 7.11
at `t = 2`; Sub281's `Freiman2Hom261` is the `ℤ^r → ℤ^{r'}` case). -/
def Freiman2HomG262 (A : Finset H) (φ : H → K) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
    φ x + φ y = φ u + φ v → x + y = u + v

theorem Freiman2HomG262.restrict262 {A A' : Finset H} {φ : H → K}
    (hφ : Freiman2HomG262 A φ) (hA' : A' ⊆ A) : Freiman2HomG262 A' φ :=
  fun x hx y hy u hu v hv h =>
    hφ x (hA' hx) y (hA' hy) u (hA' hu) v (hA' hv) h

/-- **Safe set** (KM Def 7.16 at `t = 2`): `B ⊆ K` is 2-safe for
`φ : A → K` if `φ` is a Freiman 2-homomorphism on
`A ∩ φ⁻¹(B+θ)` for every translate `θ`. -/
def IsSafe262 (A : Finset H) (φ : H → K) (B : Finset K) : Prop :=
  ∀ θ : K, Freiman2HomG262 (A.filter (fun x => φ x ∈ B.image (fun b => b + θ))) φ

/-- A Freiman 2-homomorphism is injective on the set (translation
trick: `φx = φy` gives `φx+φx = φy+φx`, hence `x+x = y+x`). -/
theorem freiman2_injOn262 {A : Finset H} {φ : H → K}
    (hφ : Freiman2HomG262 A φ) :
    ∀ x ∈ A, ∀ y ∈ A, φ x = φ y → x = y := by
  intro x hx y hy hxy
  have h : x + x = y + x := hφ x hx x hx y hy x hx (by rw [hxy])
  exact add_left_cancel (by rwa [add_comm x x, add_comm y x] at h)

/-- Sub281's Freiman 2-homomorphisms are Freiman2HomG262. -/
theorem freiman2HomG_of_261262 {r r' : ℕ} {A : Finset (Fin r → ℤ)}
    {φ : (Fin r → ℤ) → (Fin r' → ℤ)} (hφ : Freiman2Hom261 A φ) :
    Freiman2HomG262 A φ := hφ

/-- Pullback along a safe set: if `P ⊆ B+θ` and `B` is 2-safe for
`φ`, then `φ` is a Freiman 2-homomorphism on `A ∩ φ⁻¹(P)`
(paper §8.1, end of Lemma 6.6 proof). -/
theorem freiman2_pullback262 {A : Finset H} {φ : H → K} {B P : Finset K}
    (hsafe : IsSafe262 A φ B) {θ : K} (hP : P ⊆ B.image (fun b => b + θ)) :
    Freiman2HomG262 (A.filter (fun x => φ x ∈ P)) φ := by
  apply Freiman2HomG262.restrict262 (hsafe θ)
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hP hx.2⟩

/-- **Sum-representation count** `R_A^+(x) = #{(a,b) ∈ A² : a+b = x}`. -/
def rPlus262 {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (A : Finset ι) (x : ι) : ℕ :=
  ((A ×ˢ A).filter (fun p : ι × ι => p.1 + p.2 = x)).card

/-- **Representation preservation** (paper Prop 8.9 proof, eq.
`R_{φ(A)}(2φz) = R_A(2z)`): for an additive `φ` that is a Freiman
2-homomorphism on `A`, sum-representations of `2z` are preserved
by `φ`. (Additivity is what the natural embedding
`x ↦ x mod (N₁,…,N_r)` has; the Freiman property gives the
converse inclusion.) -/
theorem rPlus_image_eq_of_freiman2_add262 {A : Finset H} {φ : H → K}
    (hφadd : ∀ a b, φ (a + b) = φ a + φ b) (hφ : Freiman2HomG262 A φ)
    {z : H} (hz : z ∈ A) :
    rPlus262 (A.image φ) (φ z + φ z) = rPlus262 A (z + z) := by
  classical
  unfold rPlus262
  have hbij : ((A ×ˢ A).filter (fun p => p.1 + p.2 = z + z)).card
      = (((A.image φ) ×ˢ (A.image φ)).filter
          (fun p => p.1 + p.2 = φ z + φ z)).card := by
    apply Finset.card_bij (fun p _ => (φ p.1, φ p.2))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨Finset.mem_image.mpr ⟨p.1, hp.1.1, rfl⟩,
        Finset.mem_image.mpr ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
      rw [← hφadd, hp.2, hφadd]
    · intro p hp q hq hpq
      rw [Finset.mem_filter, Finset.mem_product] at hp hq
      have h1 : φ p.1 = φ q.1 := congrArg Prod.fst hpq
      have h2 : φ p.2 = φ q.2 := congrArg Prod.snd hpq
      exact Prod.ext (freiman2_injOn262 hφ p.1 hp.1.1 q.1 hq.1.1 h1)
        (freiman2_injOn262 hφ p.2 hp.1.2 q.2 hq.1.2 h2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hp.1.1
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hp.1.2
      have hsum : φ a + φ b = φ z + φ z := by
        have h := hp.2
        rw [← haeq, ← hbeq] at h
        exact h
      refine ⟨(a, b), ?_, Prod.ext haeq hbeq⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb⟩, hφ a ha b hb z hz z hz hsum⟩
  exact hbij.symm

/-! ## §5. Middle-slice arithmetic (KM Def 8.6)

If `x, y` are in the upper portion `[2δN, N]` and `z` in the middle
slice `(N/2, N/2+δN]`, then `x+y ≡ 2z (mod N)` forces `x+y = 2z` in
`ℤ`: the difference lies in `(-N, N)`. This is the arithmetic heart
of Prop 7.17's safety statement used in Prop 8.9. -/

theorem modEq_add_eq_of_mid262 {N : ℤ} {δ : ℝ} (hN : 0 < N) (hδ0 : 0 < δ)
    {x y z : ℤ}
    (hx1 : 2 * δ * (N : ℝ) ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ (N : ℝ))
    (hy1 : 2 * δ * (N : ℝ) ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ (N : ℝ))
    (hz1 : (N : ℝ) / 2 < (z : ℝ)) (hz2 : (z : ℝ) ≤ (N : ℝ) / 2 + δ * (N : ℝ))
    (hmod : x + y ≡ 2 * z [ZMOD N]) : x + y = 2 * z := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd).mp hmod
  -- `hc : 2*z - (x+y) = N * c`; bound it in `(-N, N)`.
  have hup : ((2 * z - (x + y) : ℤ) : ℝ) < (N : ℝ) := by
    push_cast
    nlinarith [hz2, hx1, hy1, mul_pos hδ0 hNposR]
  have hlo : (-(N : ℝ)) < ((2 * z - (x + y) : ℤ) : ℝ) := by
    push_cast
    nlinarith [hz1, hx2, hy2]
  have hc1 : (c : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    have hmul : (N : ℝ) * 1 ≤ (N : ℝ) * (c : ℝ) :=
      mul_le_mul_of_nonneg_left hcon hNposR.le
    have hcast : ((N * c : ℤ) : ℝ) = (N : ℝ) * (c : ℝ) := by push_cast; ring
    rw [hc] at hup
    rw [hcast] at hup
    linarith
  have hc2 : (-1 : ℝ) < (c : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hmul : (N : ℝ) * (c : ℝ) ≤ (N : ℝ) * (-1) :=
      mul_le_mul_of_nonneg_left hcon hNposR.le
    have hcast : ((N * c : ℤ) : ℝ) = (N : ℝ) * (c : ℝ) := by push_cast; ring
    rw [hc] at hlo
    rw [hcast] at hlo
    linarith
  have hc0 : c = 0 := by
    have h1 : c < 1 := by exact_mod_cast hc1
    have h2 : -1 < c := by exact_mod_cast hc2
    omega
  rw [hc0, mul_zero] at hc
  omega

/-! ## §6. Convolution counting and the `≤ 1/4` pointwise bound

Paper Prop 8.9 proof: for `z ∈ A ∩ M`, niceness criterion (4)
`max_z R_A(2z) ≤ (μ/4)|A|` plus `R_{φ(A)}(2φz) = R_A(2z)` gives
`(φ(A)*φ(A))(2φz) = |G|·R_{φ(A)}(2φz)/|A|² ≤ 1/4`. -/

theorem sum_indicator_rPlus262 {A : Finset G} (x : G) :
    (∑ y : G, (if y ∈ A ∧ x - y ∈ A then (1 : ℝ) else 0))
      = (rPlus262 A x : ℝ) := by
  classical
  rw [Finset.sum_boole]
  unfold rPlus262
  congr 1
  apply Finset.card_bij (fun y _ => (y, x - y))
  · intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hy.2.1, hy.2.2⟩, by rw [add_comm y (x - y), sub_add_cancel]⟩
  · intro y1 _ y2 _ h
    exact congrArg Prod.fst h
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have h2 : x - p.1 = p.2 := by
      rw [← hp.2]
      abel
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hp.1.1, by rw [h2]; exact hp.1.2⟩⟩, Prod.ext rfl h2⟩

/-- **Convolution in counting terms**:
`(A*A)(x) = (|G|/|A|²)·R_A^+(x)` (companion of Sub270's
`starDens_eq259` for `*`). -/
theorem convR_dens_eq262 {A : Finset G} (hA : A.Nonempty) (x : G) :
    convR260 (densR259 A) (densR259 A) x
      = ((Fintype.card G : ℝ) / (A.card : ℝ) ^ 2) * (rPlus262 A x : ℝ) := by
  classical
  have hterm : ∀ y : G, densR259 A y * densR259 A (x - y)
      = (if y ∈ A ∧ x - y ∈ A then (1 : ℝ) else 0)
        * (((Fintype.card G : ℝ) / (A.card : ℝ)) ^ 2) := by
    intro y
    by_cases h1 : y ∈ A <;> by_cases h2 : x - y ∈ A
    · rw [if_pos ⟨h1, h2⟩, pow_two]
      simp [densR259, h1, h2]
    · rw [if_neg (fun h => h2 h.2)]
      simp [densR259, h1, h2]
    · rw [if_neg (fun h => h1 h.1)]
      simp [densR259, h1, h2]
    · rw [if_neg (fun h => h1 h.1)]
      simp [densR259, h1, h2]
  unfold convR260 expectReal259
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.sum_mul,
    sum_indicator_rPlus262]
  have hAne : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
  have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
  field_simp

/-- The pointwise bound `(A*A)(x) ≤ 1/4` from
`R_A^+(x) ≤ |A|²/(4|G|)` (niceness criterion (4) in density form:
`R_A(2z) ≤ μ|A|/4` with `μ = |A|/|G|`). -/
theorem conv_le_quarter_of_rPlus_le262 {A : Finset G} (hA : A.Nonempty)
    {x : G}
    (h : (rPlus262 A x : ℝ) ≤ (A.card : ℝ) ^ 2 / (4 * (Fintype.card G : ℝ))) :
    convR260 (densR259 A) (densR259 A) x ≤ 1 / 4 := by
  rw [convR_dens_eq262 hA]
  have hAne : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
  have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
  have hnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 := by positivity
  calc ((Fintype.card G : ℝ) / (A.card : ℝ) ^ 2) * (rPlus262 A x : ℝ)
      ≤ ((Fintype.card G : ℝ) / (A.card : ℝ) ^ 2)
        * ((A.card : ℝ) ^ 2 / (4 * (Fintype.card G : ℝ))) :=
        mul_le_mul_of_nonneg_left h hnn
    _ = 1 / 4 := by field_simp

/-- **Prop 8.9 pointwise core**: under additivity + Freiman 2 on
`A`, the embedded convolution at `2φz` is `≤ 1/4` assuming the
niceness bound on `R_A(2z)`. -/
theorem conv_image_le_quarter262 {A : Finset H} {φ : H → K}
    (hφadd : ∀ a b, φ (a + b) = φ a + φ b) (hφ : Freiman2HomG262 A φ)
    {z : H} (hz : z ∈ A) (hA : A.Nonempty)
    (hbound : (rPlus262 A (z + z) : ℝ)
      ≤ (A.card : ℝ) ^ 2 / (4 * (Fintype.card K : ℝ))) :
    convR260 (densR259 (A.image φ)) (densR259 (A.image φ)) (φ z + φ z)
      ≤ 1 / 4 := by
  classical
  have himage_ne : (A.image φ).Nonempty := hA.image φ
  have hinj : Set.InjOn φ (A : Set H) := by
    intro x hx y hy hxy
    exact freiman2_injOn262 hφ x hx y hy hxy
  have hcard : (A.image φ).card = A.card := Finset.card_image_of_injOn hinj
  have hrw := rPlus_image_eq_of_freiman2_add262 hφadd hφ hz
  apply conv_le_quarter_of_rPlus_le262 himage_ne
  rw [hrw, hcard]
  exact hbound

/-! ## §7. Prop 8.9 local-norm transport (Sub282 Lem 5.8 + Lem 5.9)

Paper: "it suffices to establish … `‖φ(A)*φ(A)-1‖_{k,D} ≥ 1/2`
for some translate `D = T_θ(B⋆B)`" — then Lem 5.8 gives
`‖φ(A)⋆φ(A)-1‖_{k,B⋆B} ≥ 1/2` and Lem 5.9 gives
`‖φ(A)⋆φ(A)‖_{k',B⋆B} ≥ 1 + 1/4` with `k' ≤ O(k)`. Here the
constants are explicit from Sub282's `lemma59_local_lower261`
(`k' ≤ 11k/ε` at `ε = 1/2`, i.e. `k' ≤ 22k`). -/

theorem deviation_of_locExpect_ge262 {D f : G → ℝ} {d k : ℕ} (hk : k ≠ 0)
    (hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ k)
    (h : ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k ≤ knormPowLoc261 D f k) :
    (1 : ℝ) / 2 ≤ knormLoc261 D f k := by
  have hpow : (1 / 2 : ℝ) ^ k ≤ knormPowLoc261 D f k := by
    have hstep1 : ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
        = (3 / 4) ^ k / (2 : ℝ) ^ (d + 1) := by ring
    have hstep2 : (1 / 2 : ℝ) ^ k = (3 / 4) ^ k / (3 / 2) ^ k := by
      rw [← div_pow]
      congr 1
      norm_num
    have hge : (1 / 2 : ℝ) ^ k ≤ ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k := by
      rw [hstep1, hstep2]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hchoice
    exact le_trans hge h
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hstep : ((1 / 2 : ℝ) ^ k) ^ ((k : ℝ)⁻¹)
      ≤ (knormPowLoc261 D f k) ^ ((k : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hpow (inv_nonneg.mpr hkposR.le)
  have heq2 : ((1 / 2 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = 1 / 2 := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_inv_cancel₀ (ne_of_gt hkposR), Real.rpow_one]
  have hknorm : knormLoc261 D f k = (knormPowLoc261 D f k) ^ ((k : ℝ)⁻¹) := rfl
  rw [hknorm, ← heq2]
  exact hstep

/-- **Prop 8.9 transport**: a deviation of `φ(A)*φ(A)-1` of size
`≥ 1/2` under a translate of `B⋆B` yields
`‖φ(A)⋆φ(A)‖_{k',B⋆B} ≥ 1+1/4` for some `k' ≤ 22k`. -/
theorem prop89_transport262 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) {k : ℕ} (hkE : Even k) (hk2 : 2 ≤ k) (θ : G)
    (hdev : (1 : ℝ) / 2 ≤ knormLoc261 (translate261 (starDens259 B) θ)
      (fun x => convR260 (densR259 A) (densR259 A) x - 1) k) :
    ∃ k' : ℕ, 0 < k' ∧ (k' : ℝ) ≤ 22 * (k : ℝ)
      ∧ 1 + 1 / 4 ≤ knormLoc261 (starDens259 B) (starDens259 A) k' := by
  have hDdens := isDensity_starDens262 hB
  have hDspec := specPos_starDens262 B
  have hAdens := isDensity_densR262 hA
  have h58 := lemma58_local_decoupling_density261 hDdens hDspec hAdens θ
    hkE (by omega)
  have hle : (1 : ℝ) / 2 ≤ knormLoc261 (starDens259 B)
      (fun x => crossCorrR259 (densR259 A) (densR259 A) x - 1) k :=
    le_trans hdev h58
  obtain ⟨k', hk'pos, hk'bound, hnorm⟩ :=
    lemma59_local_lower261 hDdens hDspec hAdens hkE hk2
      (by norm_num) (by norm_num) hle
  refine ⟨k', hk'pos, ?_, ?_⟩
  · have hb := hk'bound (by norm_num)
    have heq : (11 : ℝ) * (k : ℝ) / (1 / 2) = 22 * (k : ℝ) := by ring
    rwa [heq] at hb
  · have heq : (1 : ℝ) + 1 / 4 = 1 + (1 / 2) / 2 := by norm_num
    rw [heq]
    exact hnorm

/-- **Prop 8.9 transport from the averaging bound**: if
`⟨T_θ(B⋆B), |φ(A)*φ(A)-1|^k⟩ ≥ 2^{-(d+1)}(3/4)^k` (paper, from
niceness (3)+(4)) and `2^{d+1} ≤ (3/2)^k` (paper's choice
`2^{(d+1)/k} ≤ 3/2`), then `‖φ(A)⋆φ(A)‖_{k',B⋆B} ≥ 1+1/4`. -/
theorem prop89_of_avg262 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) {d k : ℕ} (hkE : Even k) (hk2 : 2 ≤ k) (θ : G)
    (hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ k)
    (havg : ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261 (translate261 (starDens259 B) θ)
        (fun x => convR260 (densR259 A) (densR259 A) x - 1) k) :
    ∃ k' : ℕ, 0 < k' ∧ (k' : ℝ) ≤ 22 * (k : ℝ)
      ∧ 1 + 1 / 4 ≤ knormLoc261 (starDens259 B) (starDens259 A) k' :=
  prop89_transport262 hA hB hkE hk2 θ
    (deviation_of_locExpect_ge262 (by omega) hchoice havg)

/-! ## §8. Proper generalized progressions and the Lem 8.4 assembly

A (proper) generalized progression in `G` (KM §7.1): the image of a
box `∏[N_i] ⊆ ℤ^{r'}` under `x ↦ a + ∑ x_i c_i`, injective on the
box. Lem 8.4's conclusion provides such a `P ⊆ B+θ` with rank/size
bounds and a density increment. The assembly below proves Lem 8.4
modulo three stage inputs packaging, in order, Cor 7.10 (smoothing
a regular Bohr set, incl. the identity
`⟨B⋆B,g⟩ = ⟨B,B*g⟩`, the `θ`-averaging and the root loss
`(1+ε₀) ↦ (1+ε₀/2)`), Cor 4.13 (sifting a local robust witness;
not in tree -- Sub280 explicitly leaves Cor 4.13 open), and
Lem 8.5 (Schoen--Sisask invariance) + Prop 7.7 (large progression
in a Bohr set) + translate averaging over `P`. The final two steps
(sublevel extraction §2, translate extraction §3) are proved
unconditionally above. Rank/size bounds `rbound`/`sbound` are those
supplied by the third stage (paper: `r' ≤ r+O(k⁴d⁴)`,
`|P| ≥ ρ^{r'}r^{-O(r)}2^{-O(dkr)}2^{-O(d⁵k⁵)}N`). -/

/-- **Proper generalized progression** in `G` of rank `r'`:
`P = {a + ∑ i, x_i • c_i : x ∈ ∏[N_i]}`, with the labelling map
injective on the box (properness, cf. KM Example 7.12). -/
def IsProperProg262 (P : Finset G) (r' : ℕ) : Prop :=
  ∃ (a : G) (c : Fin r' → G) (N : Fin r' → ℕ), (∀ i, 0 < N i)
    ∧ P = (box261 N).image (fun x => a + ∑ i, (x i) • c i)
    ∧ Set.InjOn (fun x : Fin r' → ℤ => a + ∑ i, (x i) • c i) ↑(box261 N)

/-- Translating a proper progression gives a proper progression
of the same rank. -/
theorem IsProperProg262.translate262 {P : Finset G} {r' : ℕ}
    (hP : IsProperProg262 P r') (u : G) :
    IsProperProg262 (P.image (fun p => p + u)) r' := by
  obtain ⟨a, c, N, hN, rfl, hinj⟩ := hP
  refine ⟨a + u, c, N, hN, ?_, ?_⟩
  · rw [Finset.image_image]
    congr 1
    funext x
    simp only [Function.comp_apply]
    abel
  · intro x hx y hy hxy
    apply hinj hx hy
    have hxy' : (a + u) + (∑ i, (x i) • c i) = (a + u) + (∑ i, (y i) • c i) := hxy
    show a + (∑ i, (x i) • c i) = a + (∑ i, (y i) • c i)
    rw [add_left_cancel hxy']

theorem card_image_add262 (P : Finset G) (u : G) :
    (P.image (fun p => p + u)).card = P.card :=
  Finset.card_image_of_injective P (by
    intro a b hab
    have h := congrArg (fun x : G => x - u) hab
    simpa using h)

theorem prog_subset_translate262 {B P : Finset G} {θ t b : G}
    (h : P ⊆ B.image (fun β => β + θ)) :
    (P.image (fun p => p + t)).image (fun p => p + b)
      ⊆ B.image (fun β => β + (θ + (t + b))) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (h hp)
  exact Finset.mem_image.mpr ⟨β, hβ, by abel⟩

/-- **KM Lemma 8.4 (`svr-local`), assembly form**: from
`‖A⋆A‖_{k,B⋆B} ≥ 1+ε₀` (used inside stage 1, Cor 7.10 smoothing)
one obtains a proper progression `P ⊆ B+θ` with rank/size bounds
(from stage 3) and density increment
`|A∩P|/|P| ≥ (1+ε₀/8)·|A|/|G|`. The last step is unconditional
(§§2--3); stages 1--3 are the named inputs listed in the report. -/
theorem lemma84_of_inputs262 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) {k : ℕ} {ε0 : ℝ} (hε00 : 0 ≤ ε0) (hε01 : ε0 ≤ 1)
    {rbound sbound : ℝ}
    (hstage1 : ∃ Bδ C : Finset G, Bδ.Nonempty ∧ C.Nonempty
      ∧ 1 + ε0 / 2 ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C))
          (starDens259 A) k)
    (hstage2 : ∀ {Bδ C : Finset G}, Bδ.Nonempty → C.Nonempty
      → 1 + 2 * (ε0 / 4) ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C))
          (starDens259 A) k
      → ∃ X Y : Finset G, X ⊆ C ∧ Y ⊆ Bδ ∧ X.Nonempty ∧ Y.Nonempty
          ∧ innerExp259 (convR260 (densR259 X) (densR259 Y))
              (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8)
    (hstage3 : ∀ {X Y : Finset G}, X.Nonempty → Y.Nonempty
      → innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8
      → ∃ P : Finset G, ∃ r' : ℕ, ∃ θ' : G, IsProperProg262 P r'
          ∧ P ⊆ B.image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
          ∧ sbound ≤ (P.card : ℝ)
          ∧ ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t)
              ∧ P'.Nonempty
              ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4))
                  ≤ (ε0 / 4) / 4) :
    ∃ P : Finset G, ∃ r' : ℕ, ∃ θ : G, IsProperProg262 P r'
      ∧ P ⊆ B.image (fun β => β + θ) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + ε0 / 8) * ((A.card : ℝ) / (Fintype.card G : ℝ))
          ≤ ((A ∩ P).card : ℝ) / (P.card : ℝ) := by
  classical
  obtain ⟨Bδ, C, hBδ, hC, hCnorm⟩ := hstage1
  have h2ε : (1 : ℝ) + 2 * (ε0 / 4) = 1 + ε0 / 2 := by ring
  obtain ⟨X, Y, _hXC, _hYBδ, hX, hY, hXY⟩ :=
    hstage2 hBδ hC (by rw [h2ε]; exact hCnorm)
  obtain ⟨P, r', θ', hprog, hPsub, hrank, hsize, P', t, hP'eq, hP'ne,
    hP'inner⟩ := hstage3 hX hY hXY
  have hε0' : (0 : ℝ) ≤ ε0 / 4 := by linarith
  have hε1' : ε0 / 4 ≤ 1 := by linarith
  have hstar := inner_star_ge_of_inner_ind_le262 hA hP'ne hε0' hε1' hP'inner
  have heq8 : (ε0 / 4) / 2 = ε0 / 8 := by ring
  obtain ⟨b, _hbA, hb⟩ := exists_translate_density_ge262 hA hP'ne
    (η := ε0 / 8) (by rw [← heq8]; exact hstar)
  have hprog' : IsProperProg262 P' r' := by
    rw [hP'eq]
    exact hprog.translate262 t
  have hcP' : (P'.card : ℝ) = (P.card : ℝ) := by
    rw [hP'eq]
    exact_mod_cast card_image_add262 P t
  have hcP'' : ((P'.image (fun p => p + b)).card : ℝ) = (P'.card : ℝ) := by
    exact_mod_cast card_image_add262 P' b
  have hP''ne : (P'.image (fun p => p + b)).Nonempty := hP'ne.image _
  have hP''pos : (0 : ℝ) < ((P'.image (fun p => p + b)).card : ℝ) :=
    cardA_posR259 hP''ne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259 (G := G)
  refine ⟨P'.image (fun p => p + b), r', θ' + (t + b),
    hprog'.translate262 b, ?_, hrank, ?_, ?_⟩
  · rw [hP'eq]
    exact prog_subset_translate262 hPsub
  · rw [hcP'', hcP']
    exact hsize
  · rw [← mul_div_assoc, div_le_div_iff₀ hGpos hP''pos, hcP'']
    exact hb

/-! ## §9. Chain: Prop 8.9 output through Lem 8.4 to a pullback

With `ε₀ = 1/4` (Prop 8.9's conclusion `‖φ(A)⋆φ(A)‖ ≥ 1+1/4`),
Lem 8.4 gives a density increment by `(1+1/32)`; since
`P ⊆ B+θ` and `B` is 2-safe for `φ`, the pullback
`A ∩ φ⁻¹(P) ⊆ ℤ^r` still carries the Freiman 2-homomorphism `φ`,
with sum-representation counts preserved (§4). This is the
`A₃, ϕ₃∘ϕ₂∘ϕ₁` endgame of the paper's Lemma 6.6 proof, at the
level of the abstracted stages. -/

theorem prop89_then_lemma84_pullback262 {A0 : Finset H} {φ : H → K}
    {B A2 : Finset K} (hA2 : A2.Nonempty) (hB : B.Nonempty)
    (hsafe : IsSafe262 A0 φ B) (hφadd : ∀ a b, φ (a + b) = φ a + φ b)
    {k : ℕ} {rbound sbound : ℝ}
    (hstage1 : ∃ Bδ C : Finset K, Bδ.Nonempty ∧ C.Nonempty
      ∧ 1 + (1 / 4 : ℝ) / 2 ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C))
          (starDens259 A2) k)
    (hstage2 : ∀ {Bδ C : Finset K}, Bδ.Nonempty → C.Nonempty
      → 1 + 2 * ((1 / 4 : ℝ) / 4) ≤ knormLoc261
          (convR260 (densR259 Bδ) (densR259 C)) (starDens259 A2) k
      → ∃ X Y : Finset K, X ⊆ C ∧ Y ⊆ Bδ ∧ X.Nonempty ∧ Y.Nonempty
          ∧ innerExp259 (convR260 (densR259 X) (densR259 Y))
              (subInd262 A2 ((1 / 4 : ℝ) / 4)) ≤ ((1 / 4 : ℝ) / 4) / 8)
    (hstage3 : ∀ {X Y : Finset K}, X.Nonempty → Y.Nonempty
      → innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 ((1 / 4 : ℝ) / 4)) ≤ ((1 / 4 : ℝ) / 4) / 8
      → ∃ P : Finset K, ∃ r' : ℕ, ∃ θ' : K, IsProperProg262 P r'
          ∧ P ⊆ B.image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
          ∧ sbound ≤ (P.card : ℝ)
          ∧ ∃ P' : Finset K, ∃ t : K, P' = P.image (fun p => p + t)
              ∧ P'.Nonempty
              ∧ innerExp259 (densR259 P') (subInd262 A2 ((1 / 4 : ℝ) / 4))
                  ≤ ((1 / 4 : ℝ) / 4) / 4) :
    ∃ P : Finset K, ∃ r' : ℕ, ∃ θ : K, IsProperProg262 P r'
      ∧ P ⊆ B.image (fun β => β + θ) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + 1 / 32) * ((A2.card : ℝ) / (Fintype.card K : ℝ))
          ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ)
      ∧ Freiman2HomG262 (A0.filter (fun x => φ x ∈ P)) φ
      ∧ ∀ z ∈ A0.filter (fun x => φ x ∈ P),
          rPlus262 ((A0.filter (fun x => φ x ∈ P)).image φ) (φ z + φ z)
            = rPlus262 (A0.filter (fun x => φ x ∈ P)) (z + z) := by
  classical
  obtain ⟨P, r', θ, hprog, hsub, hrank, hsize, hdens⟩ :=
    lemma84_of_inputs262 (G := K) hA2 hB (by norm_num) (by norm_num)
      hstage1 hstage2 hstage3
  have hfree : Freiman2HomG262 (A0.filter (fun x => φ x ∈ P)) φ :=
    freiman2_pullback262 hsafe hsub
  refine ⟨P, r', θ, hprog, hsub, hrank, hsize, ?_, hfree,
    fun z hz => rPlus_image_eq_of_freiman2_add262 hφadd hfree hz⟩
  have heq : (1 : ℝ) + 1 / 32 = 1 + (1 / 4) / 8 := by norm_num
  rw [heq]
  exact hdens

end Erdos787Analytic.Sub288Km8

#print axioms Erdos787Analytic.Sub288Km8.inner_star_ge_of_inner_ind_le262
#print axioms Erdos787Analytic.Sub288Km8.exists_translate_density_ge262
#print axioms Erdos787Analytic.Sub288Km8.rPlus_image_eq_of_freiman2_add262
#print axioms Erdos787Analytic.Sub288Km8.modEq_add_eq_of_mid262
#print axioms Erdos787Analytic.Sub288Km8.convR_dens_eq262
#print axioms Erdos787Analytic.Sub288Km8.conv_image_le_quarter262
#print axioms Erdos787Analytic.Sub288Km8.deviation_of_locExpect_ge262
#print axioms Erdos787Analytic.Sub288Km8.prop89_transport262
#print axioms Erdos787Analytic.Sub288Km8.prop89_of_avg262
#print axioms Erdos787Analytic.Sub288Km8.IsProperProg262.translate262
#print axioms Erdos787Analytic.Sub288Km8.lemma84_of_inputs262
#print axioms Erdos787Analytic.Sub288Km8.prop89_then_lemma84_pullback262
