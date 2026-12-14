import Erdos787Analytic.SamplerAssembly

/- Complement-only relative sampler. Local scratch, independent of the KM endpoint.
   U is the OUTER sifted set, D is minus the INNER sifted set. -/
namespace RootRelative569
open Erdos787Analytic Finset
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def logCost (a b ε : ℝ) (r : ℕ) :=
  (24000000 * (⌈Real.log (2 / a)⌉₊ : ℝ) * (r:ℝ)^2 / ε + 2) *
    Real.log (4 / b) + Real.log 4

theorem relative_sample {D S B₀ B₁ B₂ B₃ U : Finset G} {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : 1 ≤ r)
    (h₀ : (0:G) ∈ B₀) (h₃ : B₃.Nonempty)
    (hU : U.Nonempty) (hU₁ : U ⊆ B₁) (hD : D.Nonempty) (hD₂ : D ⊆ B₂)
    (hbig : (B₃.card:ℝ) ≤ 2 * B₁.card)
    (hsmall : ((D + B₀).card:ℝ) ≤ 2 * B₂.card)
    (hpartial : ∀ tt : Fin r → G, (∀ j, tt j ∈ B₀-B₀) →
      ∀ j ≤ r, U.image
        (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i,h⟩ else 0)) ⊆ B₃)
    (hfail : (U.card:ℝ)⁻¹ * ∑ x ∈ U, samplerF D (univ \ S) x ≤ ε / 16) :
    ∃ T ⊆ B₀, ∃ z ∈ T,
      Real.log (2 * (B₀.card:ℝ) / T.card) ≤
        logCost ((U.card:ℝ)/B₁.card) ((D.card:ℝ)/B₂.card) ε r ∧
      ∀ tt : Fin r → G, (∀ j, tt j ∈ T.image (· - z)) →
        (U.card:ℝ)⁻¹ * ∑ x ∈ U, samplerF D (univ \ S) (x + ∑ j, tt j) ≤ ε / 8 := by
  have h0 : B₀.Nonempty := ⟨0,h₀⟩
  have h1 := hU.mono hU₁
  have h2 := hD.mono hD₂
  have hu : 0 < (U.card:ℝ) := by exact_mod_cast hU.card_pos
  have hd : 0 < (D.card:ℝ) := by exact_mod_cast hD.card_pos
  have hb0 : 0 < (B₀.card:ℝ) := by exact_mod_cast h0.card_pos
  have hb1 : 0 < (B₁.card:ℝ) := by exact_mod_cast h1.card_pos
  have hb2 : 0 < (B₂.card:ℝ) := by exact_mod_cast h2.card_pos
  have hrr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ha1 : (U.card:ℝ)/B₁.card ≤ 1 :=
    (div_le_one hb1).mpr (by exact_mod_cast card_le_card hU₁)
  have ha2 : (D.card:ℝ)/B₂.card ≤ 1 :=
    (div_le_one hb2).mpr (by exact_mod_cast card_le_card hD₂)
  have hp : 1 ≤ ⌈Real.log (2 / ((U.card:ℝ)/B₁.card))⌉₊ :=
    Nat.ceil_pos.mpr (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith)))
  obtain ⟨m,hm,hup,hbudget⟩ := exists_moment_param_a5_bounded_simplified
    (r:=r) hp hε (by linarith)
  obtain ⟨b,T,hT,hratio,hgood⟩ := exists_good_shift_set
    (Q:=univ \ S) (u:=1/(100*(r:ℝ))) (ζ:=ε/(1000*(r:ℝ)))
    hD h0 h₃ hm (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hp
    (by positivity) hbudget
  have heq : (D ×ˢ B₀).image (fun p => p.1 + p.2) = D + B₀ := by
    ext z
    simp [Finset.mem_add]
    grind
  have hadd : 0 < (((D ×ˢ B₀).image (fun p => p.1+p.2)).card:ℝ) := by
    rw [heq]
    exact_mod_cast (hD.add h0).card_pos
  have ht : 0 < (T.card:ℝ) := by
    have hq := (le_div_iff₀ hb0).mp hratio
    exact lt_of_lt_of_le (by positivity) hq
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ht)
  obtain ⟨_,hl,_,hl'⟩ := explicit_budget_bound_audit11 (s0:=z)
    (m:=m) (B2:=B₂) (α1:=(U.card:ℝ)/B₁.card) (α2:=(D.card:ℝ)/B₂.card) (ε:=ε) (r:=r)
    hD h0 h₀ ht hb0 hratio (by rw [heq]; exact hsmall) (by positivity) ha2
    (by rw [div_mul_cancel₀ _ hb2.ne']) (by positivity) ha1 hup
  refine ⟨T,hT,z,hz,hl.trans hl',?_⟩
  intro tt htt
  refine avg_samplerF_sum_le_of_a5 (b:=b) (D:=D) (Q:=univ \ S) h1 hU₁ hbig hε.le hr hz hU h₃
    (fun s hs => (hgood s hs).1) ?_ hfail htt
  intro v hv
  apply hpartial
  intro j
  obtain ⟨t,ht',ht''⟩ := Finset.mem_image.mp (hv j)
  exact Finset.mem_sub.mpr ⟨t,hT ht',z,hT hz,ht''⟩

#print axioms relative_sample
end
end RootRelative569
