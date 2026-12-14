import Erdos787Analytic.RelativeCloseness
import Erdos787Analytic.BernsteinChang

/-!
# Sub486 — dissociated basis of the large spectrum at `η = 1/2`

Scratch only: `C:\Temp\opencode\sub486_basis.lean`.  No edits under
`proofs/`.  Verify with `lake env lean C:\Temp\opencode\sub486_basis.lean`
from `proofs\analytic`.

## In-tree inventory (quoted; see companion `.md` for full report)

* `DissociatedSet D := ∀ S ∈ D.powerset, ∀ T ∈ D.powerset,
  (∑ a ∈ S, a) = (∑ a ∈ T, a) → S = T`
  (`ChangDissociated.lean:20-22`): subset sums distinct.
* Greedy maximality is already in tree:
  `exists_maximal_dissociated_span (Spec : Finset A) : ∃ D ⊆ Spec,
  DissociatedSet D ∧ (∀ D' ⊆ Spec, DissociatedSet D' → D ⊆ D' → D' = D) ∧
  (∀ χ ∈ Spec, χ ∈ AddSubgroup.closure ↑D)` (`ChangDissociated.lean:121-154`),
  via `dissociatedSet_insert_of_not_mem_span` (`:36`, different sufficient
  hypothesis form: `χ ∉ closure D`).
* `SignedSum σ ξ := ∃ P ⊆ σ, ∃ N ⊆ σ, Disjoint P N ∧
  ξ = (∑ γ ∈ P, γ) - (∑ γ ∈ N, γ)` (`BernsteinChang.lean:38-39`):
  coefficients in `{-1, 0, 1}`, disjointly.  `signedSpan108`
  (`MidpointCount.lean:2414`) is this filter, prime case only.
* Chang bound: `card_mul_sq_le_two_mul_log_of_dissociated`
  (`BernsteinChang.lean:528-537`): `(σ.card : ℝ) * η ^ 2 ≤
  2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ))`, and spanning form
  `exists_dissociated_span_largeSpectrum_card_le` (`:542-557`).
  Trimmed aliases: `chang438` (`Sub438Trim.lean:464-469`),
  `relativeChang438` (`:474-482`, the `|Γ| log (10/ρ)` error form of
  `RelativeChang.card_mul_sq_le_relative`, `RelativeChang.lean:28-35`).
* Representation/closeness: `exists_subset_add_eq_sum_of_maximal_dissociated`
  (`RelativeCloseness.lean:51-56`: `∃ S ⊆ σ, ∃ T ⊆ σ, χ + ∑ S = ∑ T`,
  possibly overlapping `S, T`), `norm_sub_one_le_of_rep` (`:116-120`:
  `‖χ t - 1‖ ≤ ((S.card + T.card : ℕ) : ℝ) * ρ'` on `Bohr(Γ ∪ σ, ρ')`),
  clean form `exists_dissociated_bohr_closeness_clean`
  (`SandersAssembly.lean:277-296`).
* Relative coefficient: `relCoeff264 X ψ := fourierCoeff (densityOfSubset X) ψ`
  (`Sub296SandersRel.lean:83-84`).  `spec486` below is *definitionally* the
  `1/2`-large spectrum for `relCoeff264`; we spell it with `fourierCoeff`
  to keep this scratch file's import closure light (the heavy
  `Sub296/MidpointCount/TuranConflict` oleans are not loaded).
* `spanChars268 γ := univ.filter (fun ψ => ∀ y ∈ coordKer γ, ψ y = 1)`
  (`Sub314Iiiv.lean:65-67`, family form `γ : Fin k → AddChar G ℂ`).
  `spanChars486` below is the same annihilator predicate at finset level.
* Prime-case maximal signed covering already exists:
  `exists_maximal_dissociated_spec_span154` (`Sub154FreshGamma.lean:487-525`,
  `ZMod p` prime, strict `> 1/2`, covering in `signedSpan108 Γ`), from
  `dissociated_insert_of_notMem_signedSpan143` (`MidpointCount.lean:16743-16830`,
  prime only).  What is *not* named in tree is the same statement for a
  general finite abelian group — in particular `ZMod N` with `N` odd
  composite, the produced case — with the disjoint `±1` form.  That is
  `dissociated_insert_of_not_signedSum486` + `exists_basis486` here.
* Produced density: `density_of_produced215` (`Sub215FourierPair.lean:987-991`):
  `(1 / (17 * (Dd kf)^4)) * (N : ℝ) ≤ ((X''.image f).card : ℝ)` for
  `S = X''.image f ⊆ ZMod N`; `Dd k = 2^30 * (C2 k)^6 * (3k/2)^13`
  (`TuranConflict.lean:19657`, namespace `Sub69MdblBound`), `Mdbl = 2 * Dd`.
  Exported log bound `log_Mdbl_le_sharp` (`TuranConflict.lean:33051-33052`):
  `log (Mdbl k) ≤ 250 * log k + 700` for `2 ≤ k` (restated
  `Sub166AssemblyScale.log_Mdbl_le_166`, `:115-117`).  Its proof's internal
  line (`TuranConflict.lean:33048-33049`) computes the stronger
  `710 + 181 * log k` before weakening to `250 * log k + 700`; that
  intermediate bound is not exported as a lemma, hence the conditional
  `724` variant below takes it as a hypothesis.

## What is proved here

`exists_basis486`: for `S ⊆ G` nonempty (`G` finite abelian; application
`G = ZMod N`), there is `Γ ⊆ Spec_{1/2}(S)`, dissociated, maximal by
inclusion in the spectrum, with

* every `χ ∈ Spec_{1/2}(S)` a disjoint `±1` signed sum of `Γ`
  (`SignedSum Γ χ`, coefficients in `{-1,0,1}` — stronger than the usual
  `{-2,...,2}` Sanders form, because maximality is at the same threshold
  `1/2`), equivalently a disjoint representation `χ + ∑_{N} = ∑_{P}`;
* `χ ∈ AddSubgroup.closure ↑Γ` and `χ ∈ spanChars486 Γ` (annihilator form);
* Bohr closeness `‖χ t - 1‖ ≤ |Γ| * ρ'` for `t ∈ Bohr(Γ, ρ')`
  (sharp disjoint count `P.card + N.card ≤ Γ.card`; the overlapping
  in-tree form gives `(2|Γ| + 2) * ρ'`);
* `(Γ.card : ℝ) ≤ 8 * log (|G| / |S|) = 8 * log (1/α) ≤ 8 * log (2/α)`
  at `η = 1/2` from `|Γ| * (1/2)^2 ≤ 2 log (|G|/|S|)` (so in particular
  `≤ 16 * log (1/α)`).

`exists_basis486_zmod` transports this to `ZMod N` (`N` odd retained from
the produced package; oddness is not needed for the basis statement).
`exists_basis486_produced_scale486` / `..._724_486` give the explicit
produced-scale card bounds `≤ 8000 * log kf + 24000` (exported `250` log
bound) resp. `≤ 5792 * log kf + 24000` (conditional on the unexported
`181` intermediate), from `α ≥ 1 / (17 * Ddval^4)`.
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub505Basis

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The `1/2`-large spectrum of `S`, with the relative coefficient spelled
as `fourierCoeff (densityOfSubset S)` (definitionally `relCoeff264 S`,
`Sub296SandersRel.lean:83-84`). -/
noncomputable def spec486 (S : Finset G) : Finset (AddChar G ℂ) :=
  Finset.univ.filter
    (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖)

theorem mem_spec486 {S : Finset G} {ψ : AddChar G ℂ} :
    ψ ∈ spec486 S ↔
      (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ := by
  simp [spec486]

/-- Finset-level annihilator form of `spanChars268`: characters trivial on
`{t | ∀ γ ∈ Γ, γ t = 1}` (the kernel of the coordinate map of `Γ`). -/
noncomputable def spanChars486 (Γ : Finset (AddChar G ℂ)) :
    Finset (AddChar G ℂ) :=
  Finset.univ.filter
    (fun ψ : AddChar G ℂ => ∀ t : G, (∀ γ ∈ Γ, γ t = 1) → ψ t = 1)

theorem mem_spanChars486 {Γ : Finset (AddChar G ℂ)} {ψ : AddChar G ℂ} :
    ψ ∈ spanChars486 Γ ↔ ∀ t : G, (∀ γ ∈ Γ, γ t = 1) → ψ t = 1 := by
  simp [spanChars486]

/-- Disjointification of subset-sum differences (general form of in-tree
`sum_sdiff_sub143`, `MidpointCount.lean:16712-16730`). -/
theorem sum_sdiff_sub486 {α : Type*} [AddCommGroup α] [DecidableEq α]
    (X Y : Finset α) :
    (∑ x ∈ X \ Y, x) - (∑ x ∈ Y \ X, x) = (∑ x ∈ X, x) - (∑ x ∈ Y, x) := by
  have hdisj1 : Disjoint (X \ Y) (X ∩ Y) := by
    rw [Finset.disjoint_left]
    intro a ha ha2
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp ha2).2
  have hdisj2 : Disjoint (Y \ X) (X ∩ Y) := by
    rw [Finset.disjoint_left]
    intro a ha ha2
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp ha2).1
  have e1 : (∑ x ∈ X \ Y, x) + (∑ x ∈ X ∩ Y, x) = ∑ x ∈ X, x := by
    rw [← Finset.sum_union hdisj1, Finset.sdiff_union_inter]
  have e2 : (∑ x ∈ Y \ X, x) + (∑ x ∈ X ∩ Y, x) = ∑ x ∈ Y, x := by
    rw [← Finset.sum_union hdisj2, Finset.inter_comm X Y, Finset.sdiff_union_inter]
  calc (∑ x ∈ X \ Y, x) - (∑ x ∈ Y \ X, x)
      = ((∑ x ∈ X \ Y, x) + (∑ x ∈ X ∩ Y, x)) -
          ((∑ x ∈ Y \ X, x) + (∑ x ∈ X ∩ Y, x)) := by abel
    _ = (∑ x ∈ X, x) - (∑ x ∈ Y, x) := by rw [e1, e2]

/-- A difference of two subset sums of `Γ` is a (disjoint) signed sum. -/
theorem signedSum_of_eq_sub486 {Γ : Finset (AddChar G ℂ)}
    {A B : Finset (AddChar G ℂ)} (hA : A ⊆ Γ) (hB : B ⊆ Γ)
    {χ : AddChar G ℂ} (h : χ = (∑ γ ∈ A, γ) - (∑ γ ∈ B, γ)) :
    SignedSum Γ χ := by
  refine ⟨A \ B, Finset.sdiff_subset.trans hA, B \ A,
    Finset.sdiff_subset.trans hB, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
  · rw [h]
    exact (sum_sdiff_sub486 A B).symm

theorem signedSum_of_mem486 {Γ : Finset (AddChar G ℂ)} {χ : AddChar G ℂ}
    (hχ : χ ∈ Γ) : SignedSum Γ χ :=
  ⟨{χ}, Finset.singleton_subset_iff.mpr hχ, ∅, Finset.empty_subset _,
    by simp, by simp⟩

/-- **Dissociated insert from `χ ∉ SignedSum Γ`** (general finite abelian
group; generalises the prime-only `dissociated_insert_of_notMem_signedSpan143`,
`MidpointCount.lean:16743`, from `signedSpan108` to BernsteinChang's
`SignedSum`).  Note `χ ∉ closure Γ` would be the wrong hypothesis form:
e.g. `Γ = {γ}`, `2γ` of order `4` lies in the closure but not in the
signed span, and inserting it preserves dissociativity
(`MidpointCount.lean:16739-16742`). -/
theorem dissociated_insert_of_not_signedSum486
    {Γ : Finset (AddChar G ℂ)} (hdis : DissociatedSet Γ)
    {χ : AddChar G ℂ} (hχ : ¬ SignedSum Γ χ) :
    DissociatedSet (insert χ Γ) := by
  classical
  intro S hS T hT hsum
  have hSsub : S ⊆ insert χ Γ := Finset.mem_powerset.mp hS
  have hTsub : T ⊆ insert χ Γ := Finset.mem_powerset.mp hT
  have hsub_of_not_mem : ∀ U : Finset (AddChar G ℂ),
      U ⊆ insert χ Γ → χ ∉ U → U ⊆ Γ := by
    intro U hU hχU x hx
    rcases Finset.mem_insert.mp (hU hx) with rfl | hxΓ
    · exact absurd hx hχU
    · exact hxΓ
  have hiff : ∀ A B : Finset (AddChar G ℂ), A ⊆ Γ → B ⊆ Γ →
      χ = (∑ γ ∈ A, γ) - (∑ γ ∈ B, γ) → SignedSum Γ χ :=
    fun A B hA hB heq => signedSum_of_eq_sub486 hA hB heq
  by_cases hSχ : χ ∈ S <;> by_cases hTχ : χ ∈ T
  · -- both contain `χ`: cancel and use dissociativity of `Γ`
    have hS' : S.erase χ ⊆ Γ := by
      intro x hx
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxa : x ≠ χ := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hSsub hxS) with h | h
      · exact absurd h hxa
      · exact h
    have hT' : T.erase χ ⊆ Γ := by
      intro x hx
      have hxT : x ∈ T := Finset.mem_of_mem_erase hx
      have hxa : x ≠ χ := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hTsub hxT) with h | h
      · exact absurd h hxa
      · exact h
    have heq : (∑ x ∈ S.erase χ, x) = (∑ x ∈ T.erase χ, x) := by
      have e1 := Finset.add_sum_erase S (fun x : AddChar G ℂ => x) hSχ
      have e2 := Finset.add_sum_erase T (fun x : AddChar G ℂ => x) hTχ
      have hcancel : χ + (∑ x ∈ S.erase χ, x) = χ + (∑ x ∈ T.erase χ, x) := by
        rw [e1, e2]; exact hsum
      exact add_left_cancel hcancel
    have hST : S.erase χ = T.erase χ :=
      hdis (S.erase χ) (Finset.mem_powerset.mpr hS')
        (T.erase χ) (Finset.mem_powerset.mpr hT') heq
    calc S = insert χ (S.erase χ) := (Finset.insert_erase hSχ).symm
      _ = insert χ (T.erase χ) := by rw [hST]
      _ = T := Finset.insert_erase hTχ
  · -- `χ ∈ S`, `χ ∉ T`: `χ = ∑_T − ∑_{S∖χ}` is a signed sum of `Γ`
    exfalso
    have hTΓ : T ⊆ Γ := hsub_of_not_mem T hTsub hTχ
    have hS' : S.erase χ ⊆ Γ := by
      intro x hx
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxa : x ≠ χ := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hSsub hxS) with h | h
      · exact absurd h hxa
      · exact h
    have hχeq : χ = (∑ γ ∈ T, γ) - (∑ γ ∈ S.erase χ, γ) := by
      rw [eq_sub_iff_add_eq]
      calc χ + (∑ γ ∈ S.erase χ, γ) = ∑ γ ∈ S, γ :=
            Finset.add_sum_erase S (fun x : AddChar G ℂ => x) hSχ
        _ = ∑ γ ∈ T, γ := hsum
    exact hχ (hiff T (S.erase χ) hTΓ hS' hχeq)
  · -- `χ ∈ T`, `χ ∉ S`: symmetric
    exfalso
    have hSΓ : S ⊆ Γ := hsub_of_not_mem S hSsub hSχ
    have hT' : T.erase χ ⊆ Γ := by
      intro x hx
      have hxT : x ∈ T := Finset.mem_of_mem_erase hx
      have hxa : x ≠ χ := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hTsub hxT) with h | h
      · exact absurd h hxa
      · exact h
    have hχeq : χ = (∑ γ ∈ S, γ) - (∑ γ ∈ T.erase χ, γ) := by
      rw [eq_sub_iff_add_eq]
      calc χ + (∑ γ ∈ T.erase χ, γ) = ∑ γ ∈ T, γ :=
            Finset.add_sum_erase T (fun x : AddChar G ℂ => x) hTχ
        _ = ∑ γ ∈ S, γ := hsum.symm
    exact hχ (hiff S (T.erase χ) hSΓ hT' hχeq)
  · -- neither contains `χ`
    exact hdis S (Finset.mem_powerset.mpr (hsub_of_not_mem S hSsub hSχ))
      T (Finset.mem_powerset.mpr (hsub_of_not_mem T hTsub hTχ)) hsum

/-- A maximal dissociated subset of a finset `Spec` signed-spans `Spec`. -/
theorem signedSum_of_mem_of_maximal486 {Γ Spec : Finset (AddChar G ℂ)}
    (hdis : DissociatedSet Γ)
    (hmax : ∀ D' : Finset (AddChar G ℂ), D' ⊆ Spec → DissociatedSet D' →
      Γ ⊆ D' → D' = Γ)
    (hsub : Γ ⊆ Spec) {χ : AddChar G ℂ} (hχ : χ ∈ Spec) :
    SignedSum Γ χ := by
  by_contra hnot
  have hdisins : DissociatedSet (insert χ Γ) :=
    dissociated_insert_of_not_signedSum486 hdis hnot
  have heq := hmax (insert χ Γ) (Finset.insert_subset hχ hsub) hdisins
    (Finset.subset_insert χ Γ)
  have hχΓ : χ ∈ Γ := by
    rw [← heq]
    exact Finset.mem_insert_self χ Γ
  exact hnot (signedSum_of_mem486 hχΓ)

/-- Disjoint representation form of a signed sum: `χ + ∑_N = ∑_P` with
`P, N ⊆ Γ` disjoint (coefficients in `{-1, 0, 1}`). -/
theorem rep_disjoint_of_signedSum486 {Γ : Finset (AddChar G ℂ)}
    {χ : AddChar G ℂ} (h : SignedSum Γ χ) :
    ∃ P ⊆ Γ, ∃ N ⊆ Γ, Disjoint P N ∧
      χ + (∑ γ ∈ N, γ) = (∑ γ ∈ P, γ) := by
  obtain ⟨P, hP, N, hN, hdisj, hχeq⟩ := h
  refine ⟨P, hP, N, hN, hdisj, ?_⟩
  rw [hχeq]
  exact sub_add_cancel _ _

/-- Signed sums lie in the subgroup closure. -/
theorem mem_closure_of_signedSum486 {Γ : Finset (AddChar G ℂ)}
    {χ : AddChar G ℂ} (hχ : SignedSum Γ χ) :
    χ ∈ AddSubgroup.closure (↑Γ : Set (AddChar G ℂ)) := by
  obtain ⟨P, hP, N, hN, -, hχeq⟩ := hχ
  rw [hχeq]
  exact AddSubgroup.sub_mem _
    (sum_mem_span_of_subset hP) (sum_mem_span_of_subset hN)

/-- Signed sums lie in the finset annihilator `spanChars486 Γ`. -/
theorem mem_spanChars486_of_signedSum486 {Γ : Finset (AddChar G ℂ)}
    {χ : AddChar G ℂ} (hχ : SignedSum Γ χ) :
    χ ∈ spanChars486 Γ := by
  obtain ⟨P, hP, N, hN, -, hrep⟩ := rep_disjoint_of_signedSum486 hχ
  rw [mem_spanChars486]
  intro t ht
  have heval := congrArg (fun ψ : AddChar G ℂ => ψ t) hrep
  simp only [AddChar.add_apply, AddChar.sum_apply] at heval
  have hP1 : ∏ γ ∈ P, γ t = 1 :=
    Finset.prod_eq_one fun γ hγ => ht γ (hP hγ)
  have hN1 : ∏ γ ∈ N, γ t = 1 :=
    Finset.prod_eq_one fun γ hγ => ht γ (hN hγ)
  rw [hP1, hN1] at heval
  simpa using heval

/-- A dissociated set never contains `0` (subset sums `∅` and `{0}` clash). -/
theorem zero_not_mem_of_dissociated486 {Γ : Finset (AddChar G ℂ)}
    (hdis : DissociatedSet Γ) : (0 : AddChar G ℂ) ∉ Γ := by
  intro h0
  have h := hdis {0}
    (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h0))
    ∅ (by simp) (by simp)
  simp at h

/-- Sharp Bohr closeness for signed sums: disjointness gives
`P.card + N.card ≤ Γ.card`, hence `‖χ t - 1‖ ≤ |Γ| * ρ'` on `Bohr(Γ, ρ')`
(in-tree overlapping form: `(2|Γ| + 2) * ρ'`, `RelativeCloseness.lean:169-222`). -/
theorem norm_sub_one_le_card_mul_of_signedSum486
    {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ} (hρ' : 0 ≤ ρ') {t : G}
    (ht : t ∈ bohrSet Γ ρ') {χ : AddChar G ℂ} (hχ : SignedSum Γ χ) :
    ‖χ t - 1‖ ≤ (Γ.card : ℝ) * ρ' := by
  obtain ⟨P, hP, N, hN, hdisj, hrep⟩ := rep_disjoint_of_signedSum486 hχ
  have ht' : t ∈ bohrSet (∅ ∪ Γ) ρ' := by simpa using ht
  have hclose := norm_sub_one_le_of_rep
    (Γ := (∅ : Finset (AddChar G ℂ))) (σ := Γ) ht' hN hP hrep
  have hcard : N.card + P.card ≤ Γ.card := by
    have hunion : (N ∪ P).card = N.card + P.card :=
      Finset.card_union_of_disjoint hdisj.symm
    have hsubunion : N ∪ P ⊆ Γ := Finset.union_subset hN hP
    have hle := Finset.card_le_card hsubunion
    rw [hunion] at hle
    exact hle
  have hle : ((N.card + P.card : ℕ) : ℝ) * ρ' ≤ (Γ.card : ℝ) * ρ' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hρ'
  exact le_trans hclose hle

/-- Chang card bound at `η = 1/2`: `|Γ| ≤ 8 log (|G| / |S|)`. -/
theorem card_le_eight_log_ratio486 {S : Finset G} (hSne : S.Nonempty)
    {Γ : Finset (AddChar G ℂ)} (hdis : DissociatedSet Γ)
    (hsub : Γ ⊆ spec486 S) :
    (Γ.card : ℝ) ≤ 8 * Real.log ((Fintype.card G : ℝ) / (S.card : ℝ)) := by
  have h := card_mul_sq_le_two_mul_log_of_dissociated hSne hdis
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (fun γ hγ => mem_spec486.mp (hsub hγ))
  have heq : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
  rw [heq] at h
  linarith

/-- Same bound in `α = |S| / |G|` form: `|Γ| ≤ 8 log (2 / α)`. -/
theorem card_le_eight_log_two_div_alpha486 {S : Finset G} (hSne : S.Nonempty)
    {Γ : Finset (AddChar G ℂ)} (hdis : DissociatedSet Γ)
    (hsub : Γ ⊆ spec486 S) :
    (Γ.card : ℝ) ≤
      8 * Real.log (2 / ((S.card : ℝ) / (Fintype.card G : ℝ))) := by
  have hcard := card_le_eight_log_ratio486 hSne hdis hsub
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hαpos : (0 : ℝ) < (S.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos hSpos hGpos
  have h1α : (1 : ℝ) / ((S.card : ℝ) / (Fintype.card G : ℝ))
      = (Fintype.card G : ℝ) / (S.card : ℝ) := one_div_div _ _
  have hle : (1 : ℝ) / ((S.card : ℝ) / (Fintype.card G : ℝ))
      ≤ 2 / ((S.card : ℝ) / (Fintype.card G : ℝ)) :=
    (div_le_div_iff_of_pos_right hαpos).mpr (by norm_num)
  have hlogle : Real.log (1 / ((S.card : ℝ) / (Fintype.card G : ℝ)))
      ≤ Real.log (2 / ((S.card : ℝ) / (Fintype.card G : ℝ))) :=
    Real.log_le_log (div_pos one_pos hαpos) hle
  rw [h1α] at hlogle
  have h8 := mul_le_mul_of_nonneg_left hlogle (show (0 : ℝ) ≤ 8 by norm_num)
  linarith [hcard, h8]

/-- **Main basis theorem (general finite abelian `G`).**  There is a
maximal-by-inclusion dissociated `Γ ⊆ Spec_{1/2}(S)` (`η = 1/2`, relative
coefficient `relCoeff264 S` definitionally) with `|Γ| ≤ 8 log (2/α)`,
`α = |S| / |G|`, signed-spanning `Spec_{1/2}(S)`, and sharp Bohr closeness
`‖χ t - 1‖ ≤ |Γ| * ρ'` on `Bohr(Γ, ρ')` for every `χ ∈ Spec_{1/2}(S)`. -/
theorem exists_basis486 {S : Finset G} (hSne : S.Nonempty) :
    ∃ Γ : Finset (AddChar G ℂ),
      DissociatedSet Γ ∧
      Γ ⊆ spec486 S ∧
      (∀ γ ∈ Γ, (1 / 2 : ℝ) ≤
        ‖fourierCoeff (densityOfSubset S) γ‖) ∧
      (0 : AddChar G ℂ) ∉ Γ ∧
      (∀ D' : Finset (AddChar G ℂ), D' ⊆ spec486 S → DissociatedSet D' →
        Γ ⊆ D' → D' = Γ) ∧
      (∀ χ ∈ spec486 S, SignedSum Γ χ) ∧
      (∀ χ ∈ spec486 S, ∃ P ⊆ Γ, ∃ N ⊆ Γ, Disjoint P N ∧
        χ + (∑ γ ∈ N, γ) = (∑ γ ∈ P, γ)) ∧
      (∀ χ ∈ spec486 S,
        χ ∈ AddSubgroup.closure (↑Γ : Set (AddChar G ℂ))) ∧
      (∀ χ ∈ spec486 S, χ ∈ spanChars486 Γ) ∧
      (∀ χ ∈ spec486 S, ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ t : G,
        t ∈ bohrSet Γ ρ' → ‖χ t - 1‖ ≤ (Γ.card : ℝ) * ρ') ∧
      (Γ.card : ℝ) ≤
        8 * Real.log ((Fintype.card G : ℝ) / (S.card : ℝ)) ∧
      (Γ.card : ℝ) ≤
        8 * Real.log (2 / ((S.card : ℝ) / (Fintype.card G : ℝ))) := by
  obtain ⟨Γ, hΓsub, hΓdis, hΓmax, hΓspan⟩ :=
    exists_maximal_dissociated_span (spec486 S)
  have hsigned : ∀ χ ∈ spec486 S, SignedSum Γ χ :=
    fun χ hχ => signedSum_of_mem_of_maximal486 hΓdis hΓmax hΓsub hχ
  refine ⟨Γ, hΓdis, hΓsub,
    fun γ hγ => mem_spec486.mp (hΓsub hγ),
    zero_not_mem_of_dissociated486 hΓdis,
    hΓmax,
    hsigned,
    fun χ hχ => rep_disjoint_of_signedSum486 (hsigned χ hχ),
    hΓspan,
    fun χ hχ => mem_spanChars486_of_signedSum486 (hsigned χ hχ),
    fun χ hχ ρ' hρ' t ht =>
      norm_sub_one_le_card_mul_of_signedSum486 hρ' ht (hsigned χ hχ),
    card_le_eight_log_ratio486 hSne hΓdis hΓsub,
    card_le_eight_log_two_div_alpha486 hSne hΓdis hΓsub⟩

/-- **ZMod `N` form** (produced case: `S = X''.image f ⊆ ZMod N`, `N` odd).
Oddness is retained from the produced package; the basis statement needs
only finite abelian `G`.  Card bounds: `|Γ| ≤ 8 log (N / |S|)
= 8 log (1/α) ≤ 8 log (2/α)`, in particular `|Γ| ≤ 16 log (1/α)`. -/
theorem exists_basis486_zmod {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty) :
    ∃ Γ : Finset (AddChar (ZMod N) ℂ),
      DissociatedSet Γ ∧
      Γ ⊆ spec486 S ∧
      (∀ χ ∈ spec486 S, SignedSum Γ χ) ∧
      (∀ χ ∈ spec486 S,
        χ ∈ AddSubgroup.closure (↑Γ : Set (AddChar (ZMod N) ℂ))) ∧
      (∀ χ ∈ spec486 S, ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ t : ZMod N,
        t ∈ bohrSet Γ ρ' → ‖χ t - 1‖ ≤ (Γ.card : ℝ) * ρ') ∧
      (Γ.card : ℝ) ≤ 8 * Real.log ((N : ℝ) / (S.card : ℝ)) ∧
      (Γ.card : ℝ) ≤
        8 * Real.log (2 / ((S.card : ℝ) / (N : ℝ))) ∧
      (Γ.card : ℝ) ≤
        16 * Real.log (1 / ((S.card : ℝ) / (N : ℝ))) := by
  obtain ⟨Γ, hΓdis, hΓsub, -, -, -, hsigned, -, hΓspan, -, hclose,
    hcardratio, hcard2α⟩ := exists_basis486 hSne
  rw [ZMod.card N] at hcardratio hcard2α
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hScard_le : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hlognn : (0 : ℝ) ≤ Real.log (1 / ((S.card : ℝ) / (N : ℝ))) := by
    apply Real.log_nonneg
    rw [one_div_div]
    exact (one_le_div hSpos).mpr hScard_le
  have hlogeq : Real.log (1 / ((S.card : ℝ) / (N : ℝ)))
      = Real.log ((N : ℝ) / (S.card : ℝ)) := by
    rw [one_div_div]
  refine ⟨Γ, hΓdis, hΓsub, hsigned, hΓspan, hclose, hcardratio, hcard2α, ?_⟩
  rw [hlogeq]
  linarith [hcardratio, hlognn, hlogeq.le]

/-- Generic produced-scale log estimate: from `α ≥ 1 / (17 * Ddval^4)` and
`log Ddval ≤ a * L + b`, get `log (2 / α) ≤ 4 * (a * L + b) + 33`
(`log 34 ≤ 33` by `log x ≤ x - 1`).  Instantiate `(a, b) = (250, 700)`
(exported `log_Mdbl_le_sharp`) or `(a, b) = (181, 710)` (its internal
unexported intermediate). -/
theorem log_two_div_le_of_density486 {α Ddval a b L : ℝ}
    (hαpos : 0 < α) (hDdpos : 0 < Ddval)
    (hdens : 1 / (17 * Ddval ^ 4) ≤ α)
    (hlogDd : Real.log Ddval ≤ a * L + b) :
    Real.log (2 / α) ≤ 4 * (a * L + b) + 33 := by
  have h2le : (2 : ℝ) / α ≤ 34 * Ddval ^ 4 := by
    rw [div_le_iff₀ hαpos]
    have hmul := mul_le_mul_of_nonneg_left hdens
      (show (0 : ℝ) ≤ 34 * Ddval ^ 4 by positivity)
    have heq : (34 * Ddval ^ 4) * (1 / (17 * Ddval ^ 4)) = 2 := by
      field_simp [hDdpos.ne']
      ring
    linarith [hmul, heq.le]
  have hlog34 : Real.log 34 ≤ 33 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 34 by norm_num)
    linarith
  have hstep1 := Real.log_le_log (div_pos (by norm_num) hαpos) h2le
  have hstep2 : Real.log (34 * Ddval ^ 4)
      = Real.log 34 + 4 * Real.log Ddval := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'), Real.log_pow]
    push_cast
    ring
  rw [hstep2] at hstep1
  linarith [hstep1, hlog34, hlogDd]

/-- **Produced scale, exported-constant form.**  With `α = |S| / N`
(`S ⊆ ZMod N`, `N` odd), `α ≥ 1 / (17 * Ddval^4)` (shape of
`density_of_produced215`, `Sub215FourierPair.lean:987-991`, with
`Ddval := Sub69MdblBound.Dd kf`), and the exported log bound
`log Ddval ≤ 250 * log kf + 700` (`Ddval ≤ Mdbl kf` +
`log_Mdbl_le_sharp`, `TuranConflict.lean:33051`), the basis above has
`|Γ| ≤ 8000 * log kf + 24000` (sharper arithmetic: `+22664`). -/
theorem exists_basis486_produced_scale486 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    {Ddval kf : ℝ} (hkfpos : 0 < kf) (hDdpos : 0 < Ddval)
    (hdensα : 1 / (17 * Ddval ^ 4) ≤ (S.card : ℝ) / (N : ℝ))
    (hlogDd : Real.log Ddval ≤ 250 * Real.log kf + 700) :
    ∃ Γ : Finset (AddChar (ZMod N) ℂ),
      DissociatedSet Γ ∧
      Γ ⊆ spec486 S ∧
      (∀ χ ∈ spec486 S, SignedSum Γ χ) ∧
      (∀ χ ∈ spec486 S,
        χ ∈ AddSubgroup.closure (↑Γ : Set (AddChar (ZMod N) ℂ))) ∧
      (∀ χ ∈ spec486 S, ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ t : ZMod N,
        t ∈ bohrSet Γ ρ' → ‖χ t - 1‖ ≤ (Γ.card : ℝ) * ρ') ∧
      (Γ.card : ℝ) ≤ 8000 * Real.log kf + 24000 := by
  obtain ⟨Γ, hΓdis, hΓsub, hsigned, hΓspan, hclose, -, hcard2α, -⟩ :=
    exists_basis486_zmod hNodd hSne
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : (0 : ℝ) < (S.card : ℝ) / (N : ℝ) := div_pos hSpos hNpos
  have hlogbound := log_two_div_le_of_density486 hαpos hDdpos hdensα hlogDd
  have h8 := mul_le_mul_of_nonneg_left hlogbound
    (show (0 : ℝ) ≤ 8 by norm_num)
  refine ⟨Γ, hΓdis, hΓsub, hsigned, hΓspan, hclose, ?_⟩
  linarith [hcard2α, h8]

/-- **Produced scale, `724` form (conditional).**  Same conclusion with
`|Γ| ≤ 5792 * log kf + 24000` under the sharper hypothesis
`log Ddval ≤ 181 * log kf + 710`.  This is exactly the intermediate bound
computed inside the proof of `log_Mdbl_le_sharp`
(`TuranConflict.lean:33048-33049`: `31 + 6 * (111 + 28 * log k)
+ 13 * (1 + log k) = 710 + 181 * log k`) before it is weakened to the
exported `250 * log k + 700`; no in-tree lemma with the `181`
coefficient was found, so it is taken as a hypothesis here.  Note
`log (1 / α) ≤ log (17 * Ddval^4) ≤ 724 * log kf + 2873` under it. -/
theorem exists_basis486_produced_scale724_486 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    {Ddval kf : ℝ} (hkfpos : 0 < kf) (hDdpos : 0 < Ddval)
    (hdensα : 1 / (17 * Ddval ^ 4) ≤ (S.card : ℝ) / (N : ℝ))
    (hlogDd : Real.log Ddval ≤ 181 * Real.log kf + 710) :
    ∃ Γ : Finset (AddChar (ZMod N) ℂ),
      DissociatedSet Γ ∧
      Γ ⊆ spec486 S ∧
      (∀ χ ∈ spec486 S, SignedSum Γ χ) ∧
      (∀ χ ∈ spec486 S,
        χ ∈ AddSubgroup.closure (↑Γ : Set (AddChar (ZMod N) ℂ))) ∧
      (∀ χ ∈ spec486 S, ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ t : ZMod N,
        t ∈ bohrSet Γ ρ' → ‖χ t - 1‖ ≤ (Γ.card : ℝ) * ρ') ∧
      (Γ.card : ℝ) ≤ 5792 * Real.log kf + 24000 := by
  obtain ⟨Γ, hΓdis, hΓsub, hsigned, hΓspan, hclose, -, hcard2α, -⟩ :=
    exists_basis486_zmod hNodd hSne
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : (0 : ℝ) < (S.card : ℝ) / (N : ℝ) := div_pos hSpos hNpos
  have hlogbound := log_two_div_le_of_density486 hαpos hDdpos hdensα hlogDd
  have h8 := mul_le_mul_of_nonneg_left hlogbound
    (show (0 : ℝ) ≤ 8 by norm_num)
  refine ⟨Γ, hΓdis, hΓsub, hsigned, hΓspan, hclose, ?_⟩
  linarith [hcard2α, h8]

end Erdos787Analytic.Sub505Basis
