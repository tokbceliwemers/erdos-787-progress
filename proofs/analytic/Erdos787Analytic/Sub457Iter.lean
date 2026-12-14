import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub436Prefix435
import Erdos787Analytic.Sub445G2k
import Erdos787Analytic.Sub441GraphInd
import Erdos787Analytic.Sub438Trim

/-!
# Sub455 — Iter452 construction (dependent choice) + volume-deficit ledger

Scratch only: `C:\Temp\opencode\sub455_iter.lean`.
Namespace `Erdos787Analytic.Sub457Iter`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub455_iter.lean`. No `lake build`.

## What is proved here

1. **Dependent-choice iteration machine** (`exists_seq_of_step455`,
   `exists_terminal_seq455`): from a step-existence spec
   (`∀ s, Inv s → ∃ t, Step s t ∧ Inv t ∧ (terminal stutter) ∧
   (nonterminal ⇒ potential gain `(1+δ)`)`) one gets a sequence
   `seq : ℕ → State` by `Classical.choice` recursion
   (`choose` on the subtype `{s // Inv s}`, then `Function.iterate`),
   reaching a terminal state within `(2/δ)·log Φ₀⁻¹` steps
   (the ledger bound, via `Sub440Config.log_one_add_ge_half438`).
   This is the exact shape of the missing `Iter452` construction in
   Sub454Final §11: the *geometric* step spec (one step of the real
   density iteration, with all coherence/monotonicity data) is the
   remaining hypothesis; the recursion/termination is discharged here.

2. **Step successors from the in-tree gains.**
   * Row: `row_trim455` = Sub444 `trim_dichotomy442` (Sub438Trim
     `trim438_spec438`): either Row holds on the kept parts with mass
     `≥ (1-1/(10000d))|X_i|`, or a bad carrier with double average
     `≤ 1-1/d` exists.  `row_successor455` = Sub454 `row_gain452`
     verbatim (modulo P-A `OutSpanDev452`, which supplies the
     deviation `hDev` — the trim output alone does **not** give
     `hDev`, Sub449 flag; the corrected gain factor is
     `1 + min((ε/2)²αδB,1/16)/2` at a floor265 radius, rank `+1`).
   * C2: `c2_grid_gain455`: grid failure
     `uniformGridRawMoment 2 (d(p+1)) F > 2^(p+1)` ⇒
     `Sub436Prefix435.grid_to_set` at `R=2`, `L=2^(p/2)-1`
     (threshold `(1+L)²=2^p≤2^(p+1)`) ⇒ thin endpoint
     `T ⊆ X'_j`, `γ^(r+1) ≤ |T|/|X'_j|`, `avg438` moment via
     Sub445 `rowOn_subtype442`/`uniformExpect_subtype442` ⇒
     Sub454 `c2_gain452` (modulo P-C `SamplerTransfer452`).
   * G2k: `g2k_grid_successor455` = Sub454 `g2k_gain442_452`
     (Sub445 grid form, modulo P-C).

3. **Terminal Z datum** (`Z438_eq_Zval455`, `terminal_Z455`):
   the `Zval438`/`Z438` identification flagged in Sub454 is proved:
   for `Fij = kernel455` on the subtype parts `↥(X' i)`,
   `Z438 X' W γ = Zval438 Fij univ` (product over `CollisionPair`
   = double product over `i<j`, `prod_collision455`; expectation
   transport along `∀ i, ↥(X' i) ≃ Ω438 X'`).  Hence Sub441
   `two_sided438` tests (Row/C2/G2k for `kernel455`) give
   `1/2^k ≤ Z438 X' W γ`.

4. **Iter452 extraction** (`iter452_construction455`): given the
   terminal package `Terminal455` (terminal parts `X' ⊆ S`,
   `W` doubled from `S`, `γ_j ≥ exp(-C442g·H)`, `m ≤ |X' i|`,
   `Z438 ≥ 2^{-k}`, and the volume floor
   `Nα·exp(-Cinit452·H²) ≤ m`), the explicit sequences
   (`αseq ≡ exp(-4000H)`, `Vseq s = (1/10)^s`, `γC=γG≡exp(-5000H)`,
   `msize ≡ m`, `cost=Δrank≡0`, `nR=nC=nG=n0=0`) satisfy every
   field of Sub454 `Iter452`.  Honest reading: the numeric fields
   of `Iter452` are vacuous at a terminal initial state; the real
   content is producing `Terminal455`, i.e. running the machine
   of (1)–(3) to a passing state whose parts still satisfy the
   volume floor.  That volume floor is exactly what §5 shows the
   literal floor265 recursion cannot deliver at ledger scale.

5. **Volume-deficit theorem** (`volume_deficit455`) and
   **conditional compressed volume** (`vol455_of_compression_bound`,
   `vol455`):
   * Literal floor265 (Sub300): at a Row step
     `ρ' ≤ 2·floor265 ≤ ρ/(16·10⁶·|Γ|²)` (`floor265_le455`;
     note this is *not* `VolStep452`'s `ρ' ≥ 1/(10|Γ'|)` — that
     invariant does not follow from `floor265`), hence
     `log ρ'⁻¹ ≥ log ρ⁻¹ + 2 + 2 log|Γ|` (`log_inv_floor_step455`),
     `log ρ_n⁻¹ ≥ log ρ_0⁻¹ + 2n` cumulatively.
   * With rank growth `|Γ_{s+1}| ≥ |Γ_s| + 1` (insert of an active
     character), the naive full-rank Bohr bound
     `|B| ≥ N(ρ/10)^{|Γ|}` (`pow_card_mul_le_card_bohrSet`) has
     log-exponent `|Γ_n|·log(1/ρ_n) ≥ n²`.  At Row-ledger saturation
     `nR ≥ A·k⁷·H` with `A² > 4194304·C` this exceeds
     `C·k¹³·H⁹` (`volume_deficit455`, using `H⁷ ≤ 4194304·k`,
     `H442_pow7_le455`): ratio `≈ (A²/C)·(k/H⁷)`.  So the
     `k¹³H⁹` threshold is **not** reached by the literal nested
     floor265 + full-rank volume bound; the deficit is precisely
     the factor `k/H⁷` (times `(A²/C)`), and closing it needs the
     paper's width `W = O(k³H²)` budget (luna_1_13 §§5–6), whose
     per-step input in Lean form is a *gain* `≫ k⁻²`, whereas the
     corrected Lean Row gain is `ε²δc·Π ~ k⁻⁷` (phase 2) — hence
     `k⁷H` Row steps rather than the paper's `O(k²H)`.
   * The correct conditional compressed bound is
     `vol455_of_compression_bound`: **if** `B(D,ρ') ⊆ B(Γ,ρ)` with
     `(D.card)·log(10/ρ') ≤ U·W'`, then
     `|B(Γ,ρ)| ≥ N·exp(-U·W')`, and `min|X'_i| ≥ α·N·exp(-U·W')`
     at density `α` (`vol455`).  Taking `D ⊆ Γ` gives **no**
     compression (`B(Γ,ρ) ⊆ B(D,ρ)`, wrong direction — the
     `(ρ/10)^{|D|}` bound is for `B(D,ρ)`, not `B(Γ,ρ)`).
     Paper orbit compression (luna §5: frequencies are source
     characters composed with `ψ^{±1}`, `ψ(x)=2x`, exponents in
     `[-t,t]`) would supply such a `D`, but there is **no**
     in-tree lemma producing it for the accumulated `Γ_s`:
     `SamplerAssembly.orbit_compression_budget` is a smoothing
     density-ratio budget, a different statement;
     `exists_maximal_dissociated_span` (`exists_dissociated_span455`)
     gives a dissociated generating `D ⊆ Γ` with no size or width
     gain, and Chang's bound (`chang455`, Sub446) bounds
     dissociated subsets of an `η`-large spectrum by
     `2log(1/α)/η²` — at the gain characters' `η² ~ ε²αδB ~ k⁻⁷`
     this is `k⁷`-scale, not `O(H)` compression.
   * `Sub346Width.Width270` is a **different notion** (slice-width
     ratio for doubled cubes over distinct primes, Sub346Width §1
     shows the field is false as stated); it is not the Bohr width
     `W = log(2/ρ)` of luna §§5–6, and neither notion is imported
     above.  `Swarm14RankWidth` proves the rank×width arithmetic
     *given* the width budget `W ≤ cW·k³h²` as a hypothesis.

## Remaining gaps (flagged, not hidden)

* The geometric StepSpec for (1) at a concrete density-iteration
  state (common nested `Γv, ρv`, frozen trim targets, monotonicity
  of the non-gaining coordinate under `B_j ↦ B'_j`, `hDev` from the
  trim carrier modulo P-A): packaged as hypotheses in
  `row_successor455`/`c2_grid_gain455`/`g2k_grid_successor455`.
* `Terminal455` at the end of a genuine run, in particular its
  volume floor `Nα·exp(-Cinit452·H²) ≤ m`: by `volume_deficit455`
  this cannot be obtained from literal floor265 + full-rank volume
  at ledger saturation; it needs `vol455`'s compression datum
  `(D, ρ')` with `|D|·log(10/ρ') = O(k¹²H⁵)`-scale (cf. Sub447
  `vol442`/Sub450 `vol448` cost models, which *assume* such
  per-step log-radius bounds).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub441GraphInd
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv

namespace Erdos787Analytic.Sub457Iter

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Dependent-choice iteration machine -/

/-- **Dependent choice (choice-function form).**  From a step spec
`∀ s, Inv s → ∃ t, Step s t ∧ Inv t`, get an infinite sequence by
`Classical.choice` on the subtype `{s // Inv s}` and
`Function.iterate`.  This is the recursion engine for `Iter452`:
the Row/C2/G2k successors of §3 and the terminal stutter feed
`Step`/`Inv`. -/
theorem exists_seq_of_step455 {State : Type*} {Inv : State → Prop}
    {Step : State → State → Prop} {init : State} (hinit : Inv init)
    (hstep : ∀ s, Inv s → ∃ t, Step s t ∧ Inv t) :
    ∃ seq : ℕ → State, seq 0 = init ∧ (∀ s, Inv (seq s)) ∧
      ∀ s, Step (seq s) (seq (s + 1)) := by
  classical
  have choiceStep : ∀ s : {s // Inv s}, ∃ t : {s // Inv s}, Step s.1 t.1 := by
    intro s
    obtain ⟨t, ht1, ht2⟩ := hstep s.1 s.2
    exact ⟨⟨t, ht2⟩, ht1⟩
  choose nxt hnxt using choiceStep
  refine ⟨fun n => ((nxt^[n]) ⟨init, hinit⟩).1, ?_, ?_, ?_⟩
  · simp
  · intro n
    exact ((nxt^[n]) ⟨init, hinit⟩).2
  · intro n
    have hsucc : (nxt^[n + 1]) ⟨init, hinit⟩ =
        nxt ((nxt^[n]) ⟨init, hinit⟩) :=
      Function.iterate_succ_apply' nxt n ⟨init, hinit⟩
    show Step ((nxt^[n] ⟨init, hinit⟩).1) ((nxt^[n + 1] ⟨init, hinit⟩).1)
    rw [hsucc]
    exact hnxt ((nxt^[n]) ⟨init, hinit⟩)

/-- **Terminal iteration with ledger bound.**  Under the step spec
with terminal stutter (`Term s → t = s`) and potential gain
`Φ t ≥ (1+δ)·Φ s` at nonterminal steps (`0 < δ ≤ 1`, `0 < Φ ≤ 1`
on `Inv`), the dependent-choice sequence reaches a terminal state
at some `n0 ≤ (2/δ)·log Φ₀⁻¹`, with gains at every earlier step.
This is the abstract form of `ledger452`'s step counts: applied
with `Φ` = the relevant density potential, it produces the
`nR/nC/nG` bounds; the per-mode gain factors themselves are
`row_gain452`/`c2_gain452`/`g2k_gain452` (§3). -/
theorem exists_terminal_seq455 {State : Type*} {Inv : State → Prop}
    {Step : State → State → Prop} {Term : State → Prop} {Φ : State → ℝ}
    {δ : ℝ} {init : State} (hinit : Inv init)
    (hstep : ∀ s, Inv s → ∃ t, Step s t ∧ Inv t ∧ (Term s → t = s) ∧
      (¬ Term s → Φ s * (1 + δ) ≤ Φ t))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hΦpos : ∀ s, Inv s → 0 < Φ s) (hΦ1 : ∀ s, Inv s → Φ s ≤ 1) :
    ∃ (seq : ℕ → State) (n0 : ℕ), seq 0 = init ∧ (∀ s, Inv (seq s)) ∧
      (∀ s, Step (seq s) (seq (s + 1))) ∧ Term (seq n0) ∧
      (∀ s, s < n0 → ¬ Term (seq s)) ∧
      (n0 : ℝ) ≤ (2 / δ) * Real.log (Φ init)⁻¹ := by
  classical
  have hstep' : ∀ s, Inv s → ∃ t,
      (Step s t ∧ (Term s → t = s) ∧ (¬ Term s → Φ s * (1 + δ) ≤ Φ t)) ∧
        Inv t := by
    intro s hs
    obtain ⟨t, h1, h2, h3, h4⟩ := hstep s hs
    exact ⟨t, ⟨h1, h3, h4⟩, h2⟩
  obtain ⟨seq, hseq0, hInv, hStepFull⟩ :=
    exists_seq_of_step455 hinit hstep'
  have hStep : ∀ s, Step (seq s) (seq (s + 1)) :=
    fun s => (hStepFull s).1
  have hstut : ∀ s, Term (seq s) → seq (s + 1) = seq s :=
    fun s hs => (hStepFull s).2.1 hs
  have hgain : ∀ s, ¬ Term (seq s) →
      Φ (seq s) * (1 + δ) ≤ Φ (seq (s + 1)) :=
    fun s hs => (hStepFull s).2.2 hs
  have hgrow : ∀ s, (∀ i, i < s → ¬ Term (seq i)) →
      (1 + δ) ^ s * Φ init ≤ Φ (seq s) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp [hseq0]
    | succ s ih =>
      intro hbefore
      have hbefore' : ∀ i, i < s → ¬ Term (seq i) :=
        fun i hi => hbefore i (Nat.lt_succ_of_lt hi)
      have hnot : ¬ Term (seq s) := hbefore s (Nat.lt_succ_self s)
      calc (1 + δ) ^ (s + 1) * Φ init
          = ((1 + δ) ^ s * Φ init) * (1 + δ) := by
            rw [pow_succ]; ring
        _ ≤ Φ (seq s) * (1 + δ) :=
            mul_le_mul_of_nonneg_right (ih hbefore') (by linarith)
        _ ≤ Φ (seq (s + 1)) := hgain s hnot
  have hex : ∃ s, Term (seq s) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (Φ init)⁻¹
      (show (1 : ℝ) < 1 + δ by linarith)
    have hΦ0 : 0 < Φ init := hΦpos init hinit
    have hgt : (1 : ℝ) < (1 + δ) ^ s * Φ init := by
      calc (1 : ℝ) = (Φ init)⁻¹ * Φ init :=
            (inv_mul_cancel₀ hΦ0.ne').symm
        _ < (1 + δ) ^ s * Φ init := mul_lt_mul_of_pos_right hs hΦ0
    have hle := hgrow s (fun i _ => hcon i)
    have hle1 := hΦ1 (seq s) (hInv s)
    linarith
  set n0 := Nat.find hex with hn0def
  have hterm0 : Term (seq n0) := Nat.find_spec hex
  have hbefore : ∀ s, s < n0 → ¬ Term (seq s) :=
    fun s hs => Nat.find_min hex hs
  have hgrow0 : (1 + δ) ^ n0 * Φ init ≤ Φ (seq n0) :=
    hgrow n0 hbefore
  have hΦ0 : 0 < Φ init := hΦpos init hinit
  have hΦn0 : Φ (seq n0) ≤ 1 := hΦ1 (seq n0) (hInv n0)
  have hpowle : (1 + δ) ^ n0 ≤ (Φ init)⁻¹ := by
    have h1 : (1 + δ) ^ n0 * Φ init ≤ 1 := le_trans hgrow0 hΦn0
    have h2 : (1 + δ) ^ n0 ≤ 1 / Φ init := (le_div_iff₀ hΦ0).mpr h1
    rwa [one_div] at h2
  have hlogle : (n0 : ℝ) * Real.log (1 + δ) ≤ Real.log (Φ init)⁻¹ := by
    have h := Real.log_le_log (pow_pos (by linarith) n0) hpowle
    rwa [Real.log_pow] at h
  have hlogδ : δ / 2 ≤ Real.log (1 + δ) :=
    log_one_add_ge_half438 hδ0 hδ1
  have hn2 : (n0 : ℝ) * (δ / 2) ≤ Real.log (Φ init)⁻¹ :=
    le_trans (mul_le_mul_of_nonneg_left hlogδ (Nat.cast_nonneg n0)) hlogle
  have hnR : (n0 : ℝ) ≤ (2 / δ) * Real.log (Φ init)⁻¹ := by
    calc (n0 : ℝ) = ((n0 : ℝ) * (δ / 2)) * (2 / δ) := by
          field_simp
      _ ≤ Real.log (Φ init)⁻¹ * (2 / δ) :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = (2 / δ) * Real.log (Φ init)⁻¹ := by ring
  exact ⟨seq, n0, hseq0, hInv, hStep, hterm0, hbefore, hnR⟩

/-! ## §2. Terminal Z datum: `Z438 = Zval438` bridge + `two_sided438` -/

/-- The kernel `Fij` for the terminal datum, on subtype parts:
`Fij i j x y = 1_{W_j}(x+y)/γ_j`. -/
noncomputable def kernel455 {k N : ℕ} (X' : Fin k → Finset (ZMod N))
    (W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) :
    ∀ i j, ↥(X' i) → ↥(X' j) → ℝ :=
  fun _i j x y => if (x : ZMod N) + (y : ZMod N) ∈ W j then (γ j)⁻¹ else 0

/-- Product over `CollisionPair k` = double product over `i < j`. -/
theorem prod_collision455 {k : ℕ} (g : Fin k → Fin k → ℝ) :
    (∏ p : CollisionPair k, g p.i p.j) =
      ∏ i, ∏ j, if i < j then g i j else 1 := by
  classical
  have hbij : (∏ p : CollisionPair k, g p.i p.j) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin k × Fin k => q.1 < q.2),
        g q.1 q.2 := by
    apply Finset.prod_bij (fun p _ => ((p.i, p.j) : Fin k × Fin k))
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.hij⟩
    · intro p₁ _ p₂ _ h
      have hi : p₁.i = p₂.i := congrArg Prod.fst h
      have hj : p₁.j = p₂.j := congrArg Prod.snd h
      cases p₁; cases p₂
      simp only [CollisionPair.mk.injEq] at hi hj ⊢
      exact ⟨hi, hj⟩
    · intro q hq
      obtain ⟨a, b⟩ := q
      have hab : a < b := (Finset.mem_filter.mp hq).2
      exact ⟨⟨a, b, hab⟩, Finset.mem_univ _, rfl⟩
    · intro p _
      rfl
  rw [hbij, Finset.prod_filter]
  have huniv : (Finset.univ : Finset (Fin k × Fin k)) =
      Finset.univ ×ˢ Finset.univ := Finset.univ_product_univ
  rw [huniv, Finset.prod_product]

/-- **Z bridge.**  `Z438 X' W γ = Zval438 (kernel455 X' W γ) univ`:
the identification flagged as unproved in Sub454Final. -/
theorem Z438_eq_Zval455 {k N : ℕ} (X' : Fin k → Finset (ZMod N))
    (W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) :
    Z438 X' W γ = Zval438 (kernel455 X' W γ) Finset.univ := by
  classical
  set e : (∀ i, ↥(X' i)) ≃ Ω438 X' :=
    ⟨fun w => ⟨fun i => (w i : ZMod N),
        Fintype.mem_piFinset.mpr (fun i => (w i).2)⟩,
     fun x i => ⟨x.1 i, Fintype.mem_piFinset.mp x.2 i⟩,
     fun w => funext (fun i => Subtype.ext rfl),
     fun x => Subtype.ext rfl⟩ with hedef
  have hprod : ∀ w : ∀ i, ↥(X' i),
      pairProd438 (kernel455 X' W γ) Finset.univ w =
        ∏ p : CollisionPair k,
          kernel438 W γ (fun i => (w i : ZMod N)) p := by
    intro w
    unfold pairProd438
    rw [← prod_collision455
      (g := fun i j => kernel455 X' W γ i j (w i) (w j))]
    apply Finset.prod_congr rfl
    intro p _
    rfl
  calc Z438 X' W γ
      = weightedExpect uniformWeight
          (fun x : Ω438 X' => ∏ p : CollisionPair k,
            kernel438 W γ x.1 p) := rfl
    _ = weightedExpect uniformWeight
          (fun w : ∀ i, ↥(X' i) => ∏ p : CollisionPair k,
            kernel438 W γ (fun i => (w i : ZMod N)) p) :=
        (uniformExpect_comp_equiv e
          (fun x : Ω438 X' => ∏ p : CollisionPair k,
            kernel438 W γ x.1 p)).symm
    _ = weightedExpect uniformWeight
          (fun w : ∀ i, ↥(X' i) =>
            pairProd438 (kernel455 X' W γ) Finset.univ w) :=
        uniformExpect_congr (fun w => (hprod w).symm)
    _ = Zval438 (kernel455 X' W γ) Finset.univ := rfl

/-- Kernel bound: `kernel455` takes values in `[0, max γ⁻¹]`. -/
theorem kernel455_bounds455 {k N : ℕ} {X' : Fin k → Finset (ZMod N)}
    {W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {B : ℝ} (hB1 : 1 ≤ B)
    (hγB : ∀ j, (γ j)⁻¹ ≤ B) (hγpos : ∀ j, 0 < γ j) :
    ∀ i j, i < j → ∀ (x : ↥(X' i)) (y : ↥(X' j)),
      0 ≤ kernel455 X' W γ i j x y ∧ kernel455 X' W γ i j x y ≤ B := by
  intro i j _ x y
  unfold kernel455
  split_ifs with h
  · exact ⟨inv_nonneg.mpr (hγpos j).le, hγB j⟩
  · exact ⟨le_rfl, by linarith⟩

/-- A uniform bound `B` for the kernel values exists
(`B = 1 + ∑ γ_j⁻¹`). -/
theorem exists_kernel_bound455 {k : ℕ} {γ : Fin k → ℝ}
    (hγpos : ∀ j, 0 < γ j) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j, (γ j)⁻¹ ≤ B := by
  refine ⟨1 + ∑ j, (γ j)⁻¹, ?_, fun j => ?_⟩
  · have hnn : 0 ≤ ∑ j, (γ j)⁻¹ :=
      Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (hγpos j).le)
    linarith
  have hle : (γ j)⁻¹ ≤ ∑ i, (γ i)⁻¹ :=
    Finset.single_le_sum (fun i _ => inv_nonneg.mpr (hγpos i).le)
      (Finset.mem_univ j)
  linarith

/-- **Terminal Z datum from Sub441 `two_sided438`.**  If Row/C2/G2k
tests pass for `kernel455` on the parts `X'`, then
`1/2^k ≤ Z438 X' W γ` (the `Z438 ≥ 2^{-k}` field of `Iter452`). -/
theorem terminal_Z455 {k N : ℕ} {X' : Fin k → Finset (ZMod N)}
    {W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {B : ℝ} {p : ℕ}
    (hX'ne : ∀ i, (X' i).Nonempty)
    (hB : 1 ≤ B) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ (x : ↥(X' i)) (y : ↥(X' j)),
      0 ≤ kernel455 X' W γ i j x y ∧ kernel455 X' W γ i j x y ≤ B)
    (hrow : ∀ i j, i < j → ∀ x : ↥(X' i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (kernel455 X' W γ i j x))
    (hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (p + 1))
    (hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (k * p)) :
    1 / (2 : ℝ) ^ k ≤ Z438 X' W γ := by
  classical
  haveI : ∀ i, Nonempty ↥(X' i) := by
    intro i
    obtain ⟨x, hx⟩ := hX'ne i
    exact ⟨⟨x, hx⟩⟩
  have h := (two_sided438 hB hp2 heven hpL hFB hrow hC2 hG2k
    Finset.univ).1
  rw [Z438_eq_Zval455]
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  rw [hcard] at h
  rwa [one_div] 

/-! ## §3. Step successors: Row (trim + gain), C2 (grid + sampler), G2k (grid + sampler) -/

/-- **Row dichotomy at a step** (Sub444 `trim_dichotomy442` =
Sub438Trim `trim438_spec438` at `d = 9216k²`): either the trimmed
parts `X''` satisfy (Row) pointwise with mass
`≥ (1-1/(10000d))|X_i|`, or there is a bad carrier `T i` against a
frozen target `Xp j` with double average `≤ 1-1/d`.  In the carrier
branch the deviation hypothesis `hDev` of `row_successor455`
(below) is the remaining input — it does not follow from the trim
double average alone (Sub449 flag); it is supplied modulo P-A
`OutSpanDev452` in Sub454 `row_gain452`. -/
theorem row_trim455 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (F : ∀ i j, X i → X j → ℝ)
    (Xp : ∀ j, Finset (X j)) (hXp : ∀ j, (Xp j).Nonempty)
    (hk : 0 < k) :
    (∃ X'' : ∀ i, Finset (X i), ∃ T : ∀ i, Finset (X i),
      (∀ i, X'' i ⊆ Finset.univ) ∧
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j →
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMean438 F Xp i j x) ∧
      ∀ i, (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) *
          ((Fintype.card (X i) : ℝ)) ≤ ((X'' i).card : ℝ)) ∨
    (∃ (X'' : ∀ i, Finset (X i)) (T : ∀ i, Finset (X i))
      (i j : Fin k), i < j ∧
      (1 / (10000 * (9216 * (k : ℝ) ^ 2) * (k : ℝ))) *
          ((Fintype.card (X i) : ℝ)) ≤ ((T i).card : ℝ) ∧
      (∑ x ∈ T i, ∑ y ∈ Xp j, F i j x y) /
          (((T i).card : ℝ) * ((Xp j).card : ℝ)) ≤
        1 - 1 / (9216 * (k : ℝ) ^ 2) ∧
      ∀ x ∈ T i, rowMean438 F Xp i j x < 1 - 1 / (9216 * (k : ℝ) ^ 2)) :=
  trim_dichotomy442 F Xp hXp hk

/-- **Row successor** (Sub454 `row_gain452` verbatim): from trim
carrier data + deviation (`hDev`, modulo P-A `OutSpanDev452`) +
Sub446 `cor442_proved`, the successor is a regular sub-Bohr
`Bohr(insert χ Γ, ρ')`, `ρ' ∈ [floor265, 2·floor265]`, rank `+1`,
with density gain `1 + min((εdev/2)²αδB,1/16)/2` on endpoint `W`. -/
theorem row_successor455 (hOutSpan : @OutSpanDev452 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εdev α δB : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' :=
  row_gain452 hOutSpan γ hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
    hα hε hδB hWdens hX'dens hδdens hsout hDev

/-- **C2 successor**: grid failure (`grid_to_set` at `R = 2`) then
SamplerTransfer (Sub454 `c2_gain452`).  The threshold is
`(1+L)² = 2^p ≤ 2^(p+1)` at `L = 2^(p/2)-1`; the moment conversion
is Sub445 `rowOn_subtype442` + `uniformExpect_subtype442`. -/
theorem c2_grid_gain455 (hSamp : @SamplerTransfer452 G _ _ _)
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ} {W Xi Xj : Finset G}
    {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (p + 1) <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * ((((9216 * k ^ 2) * (p + 1) : ℕ)) : ℝ))) :
    ∃ r < 2, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ 2 ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1))) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        γ * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
          dens127 W (bohrSet Γ' ρ') c := by
  classical
  have hXi0 := hXi
  have hXj0 := hXj
  obtain ⟨x0, hx0⟩ := hXi
  obtain ⟨y0, hy0⟩ := hXj
  haveI : Nonempty ↥Xi := ⟨⟨x0, hx0⟩⟩
  haveI : Nonempty ↥Xj := ⟨⟨y0, hy0⟩⟩
  have hB : (0 : ℝ) < γ⁻¹ := inv_pos.mpr hγpos
  have hthr : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ 2 = (2 : ℝ) ^ p := by
    have h1 : (1 : ℝ) + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1) =
        (2 : ℝ) ^ ((p : ℝ) / 2) := by ring
    rw [h1, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) p]
    congr 1
    push_cast
    ring
  have hgrid' : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ 2 <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹) := by
    rw [hthr]
    have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ p)
    exact lt_of_le_of_lt h2p hgrid
  obtain ⟨r, hr, xs, hcard, hmom⟩ :=
    Sub436Prefix435.grid_to_set (R := 2) (s := (9216 * k ^ 2) * (p + 1))
      (Sub445G2k.Edge442 W Xi Xj) hB Sub445G2k.lprefix_nonneg442 hgrid'
  set boxf := Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs with hboxdef
  have hboxpos : (0 : ℝ) < (boxf.card : ℝ) :=
    pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (Fintype.card ↥Xj : ℝ)) hcard)
      (pow_pos hB _).le
  have hboxne : boxf.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hboxpos)
  set T : Finset G := boxf.image Subtype.val with hTdef
  have hTsub : T ⊆ Xj := by
    intro y hy
    obtain ⟨⟨y, hyXj⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact hyXj
  have hTne : T.Nonempty := hboxne.image _
  have hTcard : ((T.card : ℝ)) = (boxf.card : ℝ) := by
    rw [hTdef, Finset.card_image_of_injective boxf Subtype.val_injective]
  have hXjpos : (0 : ℝ) < (Xj.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXj0
  have hcard' : (Xj.card : ℝ) ≤ (γ⁻¹) ^ (r + 1) * (T.card : ℝ) := by
    rw [Fintype.card_coe] at hcard
    rwa [hTcard]
  have hratio1 : γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) :=
    Sub439C2Audit.audit_grid_ratio438 hγpos hγ1 hXjpos
      (Nat.cast_nonneg _) hcard' le_rfl
  have hratio2 : γ ^ 2 ≤ (T.card : ℝ) / (Xj.card : ℝ) :=
    Sub439C2Audit.audit_grid_ratio438 hγpos hγ1 hXjpos
      (Nat.cast_nonneg _) hcard' (by omega)
  have hmomavg : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1))) := by
    have h := hmom
    simp_rw [Sub445G2k.rowOn_subtype442 hγpos hboxne] at h
    rwa [Sub445G2k.uniformExpect_subtype442
      (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1)))] at h
  obtain ⟨Γ', ρ', c, hΓsub, hρpos, hρle, hreg, hBsub, hrank, hdens⟩ :=
    c2_gain452 hSamp hk hXi0 hTne hγpos hγ1 hp16 hmomavg hδs
  refine ⟨r, hr, xs, T, Γ', ρ', c, rfl, hTsub, hTne, ?_, hratio1, hratio2,
    hmomavg, hΓsub, hρpos, hρle, hreg, hBsub, hrank, hdens⟩
  intro y hy i
  obtain ⟨y', hybox, rfl⟩ := Finset.mem_image.mp hy
  rw [hboxdef] at hybox
  simp only [Sub436Prefix435.box, Finset.mem_filter, Finset.mem_univ,
    true_and] at hybox
  exact hybox i

/-- **G2k successor** (Sub454 `g2k_gain442_452` verbatim, =
Sub445 `g2k_gain442` grid form modulo P-C): grid failure at
`(R,s) = (2k,kp)` gives thin endpoint `T`, moment, and a regular
sub-Bohr with density gain `1 + (log 2)/(32k)` on `W`. -/
theorem g2k_grid_successor455 (h : @SamplerTransfer452 G _ _ _)
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ} {W Xi Xj : Finset G}
    {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 1 ≤ k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (k * p) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (((k * p : ℕ) : ℝ)))) :
    ∃ r < 2 * k, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (2 * k) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ (k * p)) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 + Real.log 2 / (32 * (k : ℝ))) * γ ≤
          density438 W (bohrSet Γ' ρ') :=
  g2k_gain442_452 h hk hp16 hXi hXj hγpos hγ1 hgrid hδs

/-! ## §4. Iter452 extraction from a terminal package -/

/-- **Terminal package.**  Terminal parts with the volume floor:
`X' ⊆ S`, `W` doubled from `S`, `γ_j ≥ exp(-C442g·H)`,
`m ≤ |X' i|`, `Z438 ≥ 2^{-k}` (`terminal_Z455`), and
`Nα·exp(-Cinit452·H²) ≤ m` (the volume conclusion that
`vol452`/`vol455` must supply; see §5 deficit). -/
def Terminal455 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}, Odd N →
    1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
    (N : ℝ) * α ≤ (S.card : ℝ) →
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
      (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (m : ℝ)

/-- **Iter452 construction (terminal form).**  `Terminal455`
implies Sub454 `Iter452`, with explicit sequences
(`nR=nC=nG=n0=0`, gains vacuous, `Vseq` shrinking by `/10`,
`msize ≡ m`).  Combined with §1–§3 (dependent-choice iteration
to a passing state) this is the `Iter452` package of
`config452_final`: the remaining geometric content is exactly
`Terminal455` (in particular its volume floor). -/
theorem iter452_construction455 (hTerm : Terminal455) : Iter452 := by
  intro k N _ S α hNodd hαlow hα1 hαN
  obtain ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ, hmvol⟩ :=
    hTerm S hNodd hαlow hα1 hαN
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hexp4000le1 : Real.exp (-(4000 * H442 k)) ≤ 1 := by
    have hle : Real.exp (-(4000 * H442 k)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (neg_nonpos.mpr
        (mul_nonneg (by norm_num) hHnn))
    simpa using hle
  have hexp5000le1 : Real.exp (-(5000 * H442 k)) ≤ 1 := by
    have hle : Real.exp (-(5000 * H442 k)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (neg_nonpos.mpr
        (mul_nonneg (by norm_num) hHnn))
    simpa using hle
  refine ⟨fun _ => Real.exp (-(4000 * H442 k)), fun s => (1 / 10 : ℝ) ^ s,
    fun _ _ => Real.exp (-(5000 * H442 k)),
    fun _ _ => Real.exp (-(5000 * H442 k)),
    fun _ => (m : ℝ), fun _ => 0, fun _ => 0, 0, 0, 0, 0, X', W, γ, m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact Real.exp_pos _
  · intro s; exact hexp4000le1
  · intro s; positivity
  · intro s
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro s; exact le_rfl
  · intro s
    show (1 / 10 : ℝ) ^ (s + 1) ≤ (1 / 10 : ℝ) ^ s / 10
    rw [pow_succ]
    exact le_of_eq (by ring)
  · exact le_rfl
  · intro s hs; exact absurd hs (Nat.not_lt_zero s)
  · intro s hs; exact absurd hs (Nat.not_lt_zero s)
  · intro s j; exact Real.exp_pos _
  · intro s j; exact hexp5000le1
  · intro j; exact le_rfl
  · intro s hs; exact absurd hs (Nat.not_lt_zero s)
  · intro s j; exact Real.exp_pos _
  · intro s j; exact hexp5000le1
  · intro j; exact le_rfl
  · rfl
  · intro s; simp
  · intro s; exact le_rfl
  · intro s; exact le_rfl
  · intro s; simp
  · simp
  · exact hmvol
  · rfl
  · exact hmpos
  · exact hmcards
  · exact hγpos
  · exact hexpγ
  · exact hXS
  · exact hWS
  · exact hZ

/-! ## §5. Volume: literal floor265 recursion, deficit, compressed bound -/

/-- **Literal floor265 bound.**  For `X ⊆ Bohr(Γ,ρ)` nonempty,
`0 < τ ≤ 1/4`: `floor265 Γ ρ τ X ≤ ρ/(32·10⁶·|Γ|²)`.
(Compare Sub454 `VolStep452`, whose conjunct
`ρ' ≥ 1/(10|Γ'|)` does **not** follow from `floor265`.) -/
theorem floor265_le455 {Γ : Finset (AddChar G ℂ)} {ρ τ : ℝ}
    {X : Finset G} (hρ : 0 < ρ) (hdpos : 0 < (Γ.card : ℝ))
    (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet Γ ρ) :
    floor265 Γ ρ τ X ≤ ρ / (32000000 * (Γ.card : ℝ) ^ 2) := by
  classical
  set B := bohrSet Γ ρ with hBdef
  set Tt : ℝ := 2 * Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) +
    2 * Real.log 2 with hTdef
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hXleB : (X.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXB
  have hratio : (1 : ℝ) ≤ (2 * (B.card : ℝ)) / (X.card : ℝ) := by
    rw [one_le_div hXpos]
    linarith [hXleB]
  have hTnn : 0 ≤ Tt := by
    have h1 : 0 ≤ Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) :=
      Real.log_nonneg hratio
    have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    rw [hTdef]
    linarith
  have hΓnn : (0 : ℝ) ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
  have hdenpos : (0 : ℝ) < 1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt) := by
    have h1 : (0 : ℝ) < (Γ.card : ℝ) ^ 2 := pow_pos hdpos 2
    have h2 : (0 : ℝ) < 1 + Tt := by linarith [hTnn]
    positivity
  have hdenge : (1000000 : ℝ) * (Γ.card : ℝ) ^ 2 ≤
      1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt) := by
    have h : (1000000 : ℝ) * (Γ.card : ℝ) ^ 2 * 1 ≤
        1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt) :=
      mul_le_mul_of_nonneg_left (by linarith [hTnn])
        (mul_nonneg (by norm_num) (pow_nonneg hΓnn 2))
    simpa using h
  have hτsq : τ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hτ.le hτ4 2
  have hnumle : ρ * (1 / 2) * τ ^ 2 ≤ ρ / 32 := by
    have h1 : ρ * (1 / 2) * τ ^ 2 ≤ ρ * (1 / 2) * ((1 / 4 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hτsq
        (mul_nonneg hρ.le (by norm_num))
    refine le_trans h1 (le_of_eq ?_)
    ring
  have hinvle : (1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt))⁻¹ ≤
      (1000000 * (Γ.card : ℝ) ^ 2)⁻¹ :=
    inv_anti₀
      (mul_pos (by norm_num) (pow_pos hdpos 2)) hdenge
  have hfloor : floor265 Γ ρ τ X =
      (ρ * (1 / 2) * τ ^ 2) *
        (1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt))⁻¹ := by
    unfold floor265
    rw [hTdef, ← hBdef, div_eq_mul_inv]
  rw [hfloor]
  have hstep : (ρ * (1 / 2) * τ ^ 2) *
        (1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt))⁻¹ ≤
      (ρ / 32) * (1000000 * (Γ.card : ℝ) ^ 2)⁻¹ :=
    mul_le_mul hnumle hinvle (inv_nonneg.mpr hdenpos.le)
      (by positivity)
  refine le_trans hstep (le_of_eq ?_)
  field_simp [hdpos.ne']
  ring

/-- **One-step log-radius increment at a literal floor265 step:**
`log ρ⁻¹ + 2 + 2·log|Γ| ≤ log ρ'⁻¹` whenever
`ρ' ≤ 2·floor265 Γ ρ τ X`. -/
theorem log_inv_floor_step455 {Γ : Finset (AddChar G ℂ)} {ρ ρ' τ : ℝ}
    {X : Finset G} (hρ : 0 < ρ) (hρ'pos : 0 < ρ')
    (hdpos : 0 < (Γ.card : ℝ)) (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hX : X.Nonempty) (hXB : X ⊆ bohrSet Γ ρ)
    (hρ'le : ρ' ≤ 2 * floor265 Γ ρ τ X) :
    Real.log ρ⁻¹ + 2 + 2 * Real.log (Γ.card : ℝ) ≤ Real.log ρ'⁻¹ := by
  have hfloor := floor265_le455 hρ hdpos hτ hτ4 hX hXB
  have hρ'le2 : ρ' ≤ ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
    have h1 : 2 * floor265 Γ ρ τ X ≤ ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
      have h2 : 2 * (ρ / (32000000 * (Γ.card : ℝ) ^ 2)) =
          ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
        field_simp [hdpos.ne']
        ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left hfloor (by norm_num)
    exact le_trans hρ'le h1
  have hMpos : (0 : ℝ) < 16000000 * (Γ.card : ℝ) ^ 2 := by positivity
  have hMratio : 16000000 * (Γ.card : ℝ) ^ 2 ≤ ρ / ρ' := by
    rw [le_div_iff₀ hρ'pos]
    calc 16000000 * (Γ.card : ℝ) ^ 2 * ρ'
        ≤ 16000000 * (Γ.card : ℝ) ^ 2 *
            (ρ / (16000000 * (Γ.card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hρ'le2 hMpos.le
      _ = ρ := by
          field_simp [hMpos.ne']
  have hlog16 : (2 : ℝ) ≤ Real.log (16000000 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hexp1 : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    have hexp2 : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 :=
            mul_le_mul hexp1 hexp1 (Real.exp_pos 1).le (by norm_num)
        _ = (3 : ℝ) ^ 2 := by norm_num
    norm_num at hexp2 ⊢
    linarith [hexp2]
  have hlogMle : Real.log (16000000 * (Γ.card : ℝ) ^ 2) ≤
      Real.log (ρ / ρ') :=
    Real.log_le_log hMpos hMratio
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hdpos.ne'),
    Real.log_pow, Real.log_div hρ.ne' hρ'pos.ne'] at hlogMle
  push_cast at hlogMle
  have hlogρinv : Real.log ρ⁻¹ = -Real.log ρ := Real.log_inv ρ
  have hlogρ'inv : Real.log ρ'⁻¹ = -Real.log ρ' := Real.log_inv ρ'
  linarith [hlogMle, hlog16, hlogρinv, hlogρ'inv]

/-- Cumulative log-radius: `log ρ_0⁻¹ + 2s ≤ log ρ_s⁻¹` under the
one-step increment `+2`. -/
theorem cum_log_inv455 {ρseq : ℕ → ℝ}
    (hstep : ∀ s, Real.log (ρseq s)⁻¹ + 2 ≤ Real.log (ρseq (s + 1))⁻¹) :
    ∀ s : ℕ, Real.log (ρseq 0)⁻¹ + 2 * (s : ℝ) ≤ Real.log (ρseq s)⁻¹ := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [ih, hstep s]

/-- Rank growth: `|Γ_0| ≥ 1`, `|Γ_{s+1}| ≥ |Γ_s| + 1` (insert of an
active character) gives `|Γ_s| ≥ s + 1`. -/
theorem rank_card_ge455 {Γcard : ℕ → ℝ} (h0 : 1 ≤ Γcard 0)
    (hstep : ∀ s, Γcard s + 1 ≤ Γcard (s + 1)) :
    ∀ s : ℕ, (s : ℝ) + 1 ≤ Γcard s := by
  intro s
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [ih, hstep s]

/-- `H442 k ^7 ≤ 4194304·k` (`H = log(2k)+1`, via
`log(2k) = 7·log((2k)^{1/7}) ≤ 7·((2k)^{1/7}-1)`). -/
theorem H442_pow7_le455 {k : ℕ} (hk : 1 ≤ k) :
    (H442 k) ^ 7 ≤ 4194304 * (k : ℝ) := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith [hk1R]
  set x : ℝ := (2 * (k : ℝ)) ^ ((1 : ℝ) / 7) with hxdef
  have hxpos : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hx1 : (1 : ℝ) ≤ x :=
    Real.one_le_rpow h2k1 (by norm_num)
  have hlogx : Real.log (2 * (k : ℝ)) ≤ 7 * x - 7 := by
    have h1 : Real.log x ≤ x - 1 :=
      Real.log_le_sub_one_of_pos hxpos
    have h2 : Real.log x = Real.log (2 * (k : ℝ)) / 7 := by
      rw [hxdef, Real.log_rpow (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
      ring
    linarith [h1, h2.le]
  have hHle : H442 k ≤ 7 * x := by
    unfold H442
    linarith [hlogx]
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hpow7 : (H442 k) ^ 7 ≤ (7 * x) ^ 7 :=
    pow_le_pow_left₀ hHnn hHle 7
  have hx7 : x ^ 7 = 2 * (k : ℝ) := by
    rw [hxdef, ← Real.rpow_natCast ((2 * (k : ℝ)) ^ ((1 : ℝ) / 7)) 7,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
    norm_num
  calc (H442 k) ^ 7 ≤ (7 * x) ^ 7 := hpow7
    _ = 7 ^ 7 * x ^ 7 := by ring
    _ = 7 ^ 7 * (2 * (k : ℝ)) := by rw [hx7]
    _ ≤ 4194304 * (k : ℝ) := by nlinarith [hkposR]

/-- **Volume-deficit theorem.**  For scalar sequences satisfying
the literal one-step log-radius increment (`+2`, from
`log_inv_floor_step455`) and rank growth (`+1`/step, from inserts
of active characters), the naive full-rank log-volume exponent
`|Γ_{nR}|·log(1/ρ_{nR})` exceeds `C·k¹³·H⁹` as soon as the Row
phase runs to ledger saturation `nR ≥ A·k⁷·H` with
`A² > 4194304·C`.  Ratio to threshold: `≈ (A²/C)·(k/H⁷)`.
Hence `vol452`'s cost model (`cost_s ≤ Δrank_s·log(100·Γtot)`,
i.e. `log(1/ρ_s) = O(H)` uniformly) is **not** a consequence of
literal `floor265`; it is exactly the width-compression input
that `vol455_of_compression_bound` below isolates. -/
theorem volume_deficit455 {k : ℕ} (hk : 2 ≤ k) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hA2 : 4194304 * C < A ^ 2)
    {Γcard ρseq : ℕ → ℝ} {nR : ℕ}
    (hΓ0 : 1 ≤ Γcard 0) (hΓstep : ∀ s, Γcard s + 1 ≤ Γcard (s + 1))
    (hρpos : ∀ s, 0 < ρseq s) (hρ0 : ρseq 0 ≤ 2)
    (hlogstep : ∀ s, Real.log (ρseq s)⁻¹ + 2 ≤
      Real.log (ρseq (s + 1))⁻¹)
    (hnR : A * (k : ℝ) ^ 7 * H442 k ≤ (nR : ℝ)) :
    C * (k : ℝ) ^ 13 * (H442 k) ^ 9 <
      Γcard nR * Real.log (ρseq nR)⁻¹ := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hHpos : (0 : ℝ) < H442 k := H442_pos k
  have hApos : 0 < A := by
    by_contra hcon
    push_neg at hcon
    have hA0 : A = 0 := le_antisymm hcon hA
    rw [hA0] at hA2
    simp at hA2
    linarith [hC, hA2]
  have hnRposR : (0 : ℝ) < (nR : ℝ) :=
    lt_of_lt_of_le (by positivity) hnR
  have hnR1 : 1 ≤ nR := by
    have h : (0 : ℝ) < (nR : ℝ) := hnRposR
    exact_mod_cast Nat.cast_pos.mp h
  have hΓge : (nR : ℝ) ≤ Γcard nR := by
    have h := rank_card_ge455 hΓ0 hΓstep nR
    linarith [h]
  have hw0 : (-1 : ℝ) ≤ Real.log (ρseq 0)⁻¹ := by
    have h2inv : (2 : ℝ)⁻¹ ≤ (ρseq 0)⁻¹ :=
      inv_anti₀ (hρpos 0) hρ0
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) h2inv
    rw [Real.log_inv] at hlog
    have hlog2 := log_two_le_one442
    linarith [hlog, hlog2]
  have hwge : (nR : ℝ) ≤ Real.log (ρseq nR)⁻¹ := by
    have hcum := cum_log_inv455 hlogstep nR
    have hnR1R : (1 : ℝ) ≤ (nR : ℝ) := by exact_mod_cast hnR1
    linarith [hcum, hw0, hnR1R]
  have hprod : (nR : ℝ) * (nR : ℝ) ≤
      Γcard nR * Real.log (ρseq nR)⁻¹ :=
    mul_le_mul hΓge hwge (Nat.cast_nonneg nR) (by linarith [hΓge])
  have hnsq : (A * (k : ℝ) ^ 7 * H442 k) ^ 2 ≤ (nR : ℝ) * (nR : ℝ) := by
    have h1 : (A * (k : ℝ) ^ 7 * H442 k) ^ 2 ≤ ((nR : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnR 2
    rw [pow_two (A * (k : ℝ) ^ 7 * H442 k),
      pow_two ((nR : ℝ))] at h1
    rw [pow_two (A * (k : ℝ) ^ 7 * H442 k)]
    exact h1
  have hH7 : (H442 k) ^ 7 ≤ 4194304 * (k : ℝ) :=
    H442_pow7_le455 (by omega)
  have hkey : C * (H442 k) ^ 7 < A ^ 2 * (k : ℝ) := by
    calc C * (H442 k) ^ 7 ≤ C * (4194304 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hH7 hC
      _ = (4194304 * C) * (k : ℝ) := by ring
      _ < A ^ 2 * (k : ℝ) := mul_lt_mul_of_pos_right hA2 hkposR
  have hmul := mul_lt_mul_of_pos_right hkey
    (show (0 : ℝ) < (k : ℝ) ^ 13 * (H442 k) ^ 2 by positivity)
  have heqL : C * (k : ℝ) ^ 13 * (H442 k) ^ 9 =
      (C * (H442 k) ^ 7) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := by ring
  have heqR : (A * (k : ℝ) ^ 7 * H442 k) ^ 2 =
      (A ^ 2 * (k : ℝ)) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := by ring
  calc C * (k : ℝ) ^ 13 * (H442 k) ^ 9
      = (C * (H442 k) ^ 7) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := heqL
    _ < (A ^ 2 * (k : ℝ)) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := hmul
    _ = (A * (k : ℝ) ^ 7 * H442 k) ^ 2 := heqR.symm
    _ ≤ (nR : ℝ) * (nR : ℝ) := hnsq
    _ ≤ Γcard nR * Real.log (ρseq nR)⁻¹ := hprod

/-! ## §6. Width-compressed volume (conditional) + dissociated audit -/

/-- **Compressed Bohr volume (exact form).**  If
`B(D,ρ') ⊆ B(Γ,ρ)` then `|B(Γ,ρ)| ≥ N·exp(-|D|·log(10/ρ'))`
(`pow_card_mul_le_card_bohrSet` at `D`).  Note `D ⊆ Γ` alone
gives the *reverse* inclusion `B(Γ,ρ) ⊆ B(D,ρ)`, so no
compression follows from a generating subset by itself: the
datum `(D,ρ')` with `B(D,ρ') ⊆ B(Γ,ρ)` and small
`|D|·log(10/ρ')` is the orbit-compression input (absent in tree
for accumulated `Γ_s`). -/
theorem vol455_of_compression {Γ D : Finset (AddChar G ℂ)} {ρ ρ' : ℝ}
    (hρ'0 : 0 < ρ') (hρ'2 : ρ' ≤ 2)
    (hsub : bohrSet D ρ' ⊆ bohrSet Γ ρ) :
    (Fintype.card G : ℝ) *
        Real.exp (-((D.card : ℝ) * Real.log (10 / ρ'))) ≤
      ((bohrSet Γ ρ).card : ℝ) := by
  have hpow := pow_card_mul_le_card_bohrSet (Γ := D) (ρ := ρ') hρ'0.le hρ'2
  have hcardle : ((bohrSet D ρ').card : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hρ'div : ρ' / 10 = Real.exp (-Real.log (10 / ρ')) := by
    rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 10 / ρ'),
      inv_div]
  have hpoweq : (ρ' / 10) ^ D.card =
      Real.exp (-((D.card : ℝ) * Real.log (10 / ρ'))) := by
    rw [hρ'div, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc (Fintype.card G : ℝ) *
        Real.exp (-((D.card : ℝ) * Real.log (10 / ρ')))
      = (ρ' / 10) ^ D.card * (Fintype.card G : ℝ) := by
        rw [hpoweq]; ring
    _ ≤ ((bohrSet D ρ').card : ℝ) := hpow
    _ ≤ ((bohrSet Γ ρ).card : ℝ) := hcardle

/-- **`vol455` (compressed form).**  With compression datum
`(D,ρ')`, `(D.card) ≤ U`, `log(10/ρ') ≤ W'`:
`|B(Γ,ρ)| ≥ N·exp(-U·W')`.  At threshold scale
`U·W' = O(k¹²H⁵)` (Sub447 `Vol442`) resp. the paper's
`U·W = O(k¹³H⁹)` (luna (24′), `Swarm14RankWidth` given budgets),
this is the volume bound feeding `Terminal455`'s floor. -/
theorem vol455_of_compression_bound {Γ D : Finset (AddChar G ℂ)}
    {ρ ρ' U W' : ℝ} (hρ'0 : 0 < ρ') (hρ'2 : ρ' ≤ 2)
    (hsub : bohrSet D ρ' ⊆ bohrSet Γ ρ)
    (hDcard : (D.card : ℝ) ≤ U) (hlogρ : Real.log (10 / ρ') ≤ W')
    (hU : 0 ≤ U) :
    (Fintype.card G : ℝ) * Real.exp (-(U * W')) ≤
      ((bohrSet Γ ρ).card : ℝ) := by
  have h10ρ : (1 : ℝ) ≤ 10 / ρ' := by
    rw [one_le_div hρ'0]
    linarith [hρ'2]
  have hlognn : 0 ≤ Real.log (10 / ρ') := Real.log_nonneg h10ρ
  have hmul : (D.card : ℝ) * Real.log (10 / ρ') ≤ U * W' :=
    mul_le_mul hDcard hlogρ hlognn hU
  have hexp : Real.exp (-(U * W')) ≤
      Real.exp (-((D.card : ℝ) * Real.log (10 / ρ'))) :=
    Real.exp_le_exp.mpr (neg_le_neg hmul)
  refine le_trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
    (vol455_of_compression hρ'0 hρ'2 hsub)

/-- **Minimum part size at density `α`** (`vol455` conclusion form):
density `≥ α` in `B(Γ,ρ)` + compression datum ⇒
`|X'| ≥ α·N·exp(-U·W')`. -/
theorem vol455 {Γ D : Finset (AddChar G ℂ)} {ρ ρ' α U W' : ℝ}
    {X' : Finset G} (hρ'0 : 0 < ρ') (hρ'2 : ρ' ≤ 2)
    (hsub : bohrSet D ρ' ⊆ bohrSet Γ ρ)
    (hDcard : (D.card : ℝ) ≤ U) (hlogρ : Real.log (10 / ρ') ≤ W')
    (hU : 0 ≤ U) (hα : 0 ≤ α)
    (hX' : α * ((bohrSet Γ ρ).card : ℝ) ≤ (X'.card : ℝ)) :
    α * (Fintype.card G : ℝ) * Real.exp (-(U * W')) ≤ (X'.card : ℝ) := by
  calc α * (Fintype.card G : ℝ) * Real.exp (-(U * W'))
      = α * ((Fintype.card G : ℝ) * Real.exp (-(U * W'))) := by ring
    _ ≤ α * ((bohrSet Γ ρ).card : ℝ) :=
        mul_le_mul_of_nonneg_left
          (vol455_of_compression_bound hρ'0 hρ'2 hsub hDcard hlogρ hU) hα
    _ ≤ (X'.card : ℝ) := hX'

/-- A maximal dissociated subset of `Γ` spans `Γ` — but with **no**
size bound beyond `|D| ≤ |Γ|` and no width comparison
`B(D,ρ') ⊆ B(Γ,ρ)`: maximality alone is not compression. -/
theorem exists_dissociated_span455 (Γ : Finset (AddChar G ℂ)) :
    ∃ D : Finset (AddChar G ℂ), D ⊆ Γ ∧ DissociatedSet D ∧
      (∀ χ ∈ Γ, χ ∈ AddSubgroup.closure (↑D : Set (AddChar G ℂ))) ∧
      (D.card : ℝ) ≤ (Γ.card : ℝ) := by
  obtain ⟨D, h1, h2, _, h4⟩ := exists_maximal_dissociated_span Γ
  exact ⟨D, h1, h2, h4, by exact_mod_cast Finset.card_le_card h1⟩

/-- Chang bound at a large spectrum (Sub446 `chang_card_bound442`):
a dissociated `σ` inside the `η`-large spectrum of `A` has
`|σ|·η² ≤ 2·log(|G|/|A|)`.  At gain characters
`η² ≳ ε²αδB ~ k⁻⁷·α`, this permits `|σ|` at `k⁷`-scale —
it does not compress the accumulated `Γ_s` to `O(H)`. -/
theorem chang455 {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ)
    {η : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ γ ∈ σ, η ≤ ‖relCoeff264 A γ‖) :
    (σ.card : ℝ) * η ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) :=
  chang_card_bound442 hA hdis hη hspec

#print axioms exists_seq_of_step455
#print axioms exists_terminal_seq455
#print axioms Z438_eq_Zval455
#print axioms terminal_Z455
#print axioms row_successor455
#print axioms c2_grid_gain455
#print axioms g2k_grid_successor455
#print axioms iter452_construction455
#print axioms floor265_le455
#print axioms log_inv_floor_step455
#print axioms volume_deficit455
#print axioms vol455_of_compression_bound
#print axioms vol455

end

end Erdos787Analytic.Sub457Iter
