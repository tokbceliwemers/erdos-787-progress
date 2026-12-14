import Erdos787Analytic.Sub523Cover
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub253UniformHno
import Erdos787Analytic.Sub209Hp1Prod

/-!
# Sub491 scratch: `EquidZMod490` at produced tuples modulo `Janson491`

Scratch only: `C:\Temp\opencode\sub491_equid.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub491_equid.lean` (retry once). No `sorry`.
Namespace `Erdos787Analytic.Sub528Equid491`.

## What is proved

`EquidZMod490` (Sub523Cover, §0 below) at a produced tuple
(`ProducedTuple209`, `kf ≥ 10^12`) for the cover datum of
`CoverDatum490`, at **every** loss `R ≥ exp(10·kf)` — in particular at
`R = exp(363·kf)` (`equidZMod490_of_hno_janson491`) — **modulo the named
hypothesis `Janson491`** (§2). No agent-A file `sub491_janson.*` existed
in `C:\Temp\opencode` at the time of writing (checked: no `*491*` file),
so `Janson491` is stated here precisely as needed, in the form requested
in the task: for `Ã ⊆ ℤ`, `Y ⊆ ℤ`, `k ≥ 2`, `k ≤ |Ã|`,

  `μ491 Ã Y k + Δ491 Ã k / 2 + 1 ≤ k · log(|Ã|/k)
    ⟹ ∃ U ⊆ Ã, |U| = k, ∀ distinct a b ∈ U, a + b ∉ Y`,

where `μ491 Ã Y k = C(k,2)·yPair491 Ã Y / C(|Ã|,2)` is the expected
number of `Y`-pairs in a uniform random `k`-subset of `Ã`
(`yPair491` = number of unordered distinct pairs `{a,b} ⊆ Ã`, `a < b`,
with `a + b ∈ Y`), and `Δ491 Ã k = k⁴/|Ã|` is the dependency-bound
quantity in the form `Δ ≤ kf⁴/|Ã|` requested in the task (see the `.md`
for the Bonferroni/Janson sketch behind this shape, and for a flagged
discrepancy against the *standard* dependent-pair `Δ`, whose union-3
probability term gives the weaker bound `Δ ≲ k³`; agent A must confirm
or correct this convention — the conditional theorem below is modulo
exactly the stated `Janson491`).

## Proof outline (formalized in §3)

Fix `V ⊆ S = X''.image f`, `t ∈ T`, parity `p`, and put
`B = V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p)`.

* Box side: every pair of `B` has its midpoint in `t + (P − P)`
  (Sub523 `gap_midpoint_mem_translated_boxZ490`, same-parity GAP
  coordinates average inside the signed box), so the box pair count is
  exactly `|B|²` (`pairCountZ490_translateBox_eq_card_sq491`, §1; the
  `≥` half is Sub523 `card_sq_le_pairCount_translatedZ490`, the classic
  single-piece reduction of Sub521 `equidPiece488_iff489` transported
  to `ZMod N`).
* Diagonal side: `pairSet241c S B ≥ |B|` (Sub241c
  `card_le_pairSet241c`). Hence if `|B| ≤ R` then
  `|B|² ≤ R·|B| ≤ R·pairSet241c S B`: equidistribution holds.
  (Only the inequality `pairSet ≥ |B|` is needed; the prompt's
  "violator is midpoint-free, pair count `= |B|`" is stronger than
  necessary — a violator with some off-diagonal midpoint pairs still
  satisfies `|B|² > R·pairSet ≥ R·|B|`, hence `|B| > R`.)
* Large side: if `|B| > R ≥ exp(10·kf)`, pull `B` back to
  `B̃ = X''.filter (f · ∈ B) ⊆ X'' ⊆ Xp ⊆ X`. By Sub503
  (`pairSet_transfer_spec486`: `pairSet241c (X''.image f) B =
  intPairCount X'' B̃` and `|B̃| = |B|`; cf. Sub523
  `pair_and_card_transfer490_spec`), `log|B̃| > 10·kf`.
  Then `μ491 B̃ Y kf ≤ kf²` (trivial `yPair ≤ C(|B̃|,2)`) and
  `Δ491 B̃ kf = kf⁴/|B̃| ≤ 1` (from `kf⁴ ≤ exp(10·kf) < |B̃|`, via
  `log kf ≤ kf`), while `kf·log(|B̃|/kf) > 9·kf² ≥ μ + Δ/2 + 1`:
  the Janson numeric hypothesis holds elementarily (no near-ambient
  `|Y|` bound is needed, since `μ ≤ kf²` uses only `P ≤ 1`).
  `Janson491` gives `U ⊆ B̃ ⊆ X`, `|U| = kf`, with no distinct pair
  summing into `Y` — contradicting `hno` (field 6 of `ThresholdData`,
  inside `ProducedTuple209`), which asserts every `kf`-subset of `X`
  has a distinct pair with sum in `Y`. (The `yPair`-not-`intPair`
  disjointness, Sub253 `yPair_not_intPair253`, / Sub497 diag form is
  the same diagonal-avoidance fact (`∀ a ∈ Xp, a + a ∉ Y`); it is not
  needed for this contradiction, because `Janson491`'s conclusion is
  already about `Y`-sums, not midpoints.)

Budget note: `EquidZMod490` at `R = exp(363·kf)` is proved here as the
predicate itself. Fitting it into Sub523's `EquidZModAtProduced490`
(`∃ R ≤ exp ER` with `dim·log2 + ET490 + ER ≤ 363·kf + log 8`) needs
`ER` with `R ≤ exp ER`: with the generalized form, `R = exp(10·kf)`,
`ER = 10·kf` works **provided** `ET490 + dim·log2 ≤ 353·kf + log 8`.
Sub523's exported cover budget is only `≤ 363·kf`; its proof in fact
gives `≲ 5·kf` (each crude piece `≤ kf`), so this slack should be
recoverable by strengthening `cover_budget490` — flagged in the `.md`,
not formalized here.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub523Cover
open Erdos787Analytic.Sub241cPairstep
open scoped Pointwise

namespace Erdos787Analytic.Sub528Equid491

set_option maxRecDepth 10000

/-! ## §0. Exact statements quoted -/

/-- **`EquidZMod490` quoted** (`Sub523Cover.lean:486-493`), verbatim:
for every `V ⊆ S`, centre `t ∈ T` and parity vector `p`,
`pairCountZ490 (t + Q) V_{t,p} ≤ R · pairSet241c S V_{t,p}` where
`Q = gapBoxZ490 c L` is the signed GAP box (the `P − P` box of the
proper one-sided GAP `P = gapSet262 0 c L` of the cover datum) and
`V_{t,p} = V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p)`. -/
theorem equidZMod490_spec491 {N : ℕ} [NeZero N] {S T : Finset (ZMod N)} {d : ℕ}
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin d → ℤ} {R : ℝ} :
    EquidZMod490 (S := S) (T := T) (c := c) (L := L)
        (pieceOf := pieceOf) (coordOf := coordOf) (R := R) ↔
      ∀ (V : Finset (ZMod N)), V ⊆ S → ∀ t ∈ T, ∀ p : Fin d → ℤ,
        pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L))
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))
          ≤ R * pairSet241c S
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p)) :=
  Iff.rfl

/-- **Sub274 `hEquidPiece` quoted** (`Sub274BogolyubovGap.lean:301-305`,
the field of `GAPContain485`, `Sub498Fibreuni.lean:317-321`): the ℤ form
of which `EquidZMod490` above is the `f`-transport (Sub523 §0:
`pairCount259` ↦ `pairCountZ490`, `intPairCount X''` ↦ `pairSet241c S`,
agreeing on `S = X''.image f` by Sub503). -/
theorem hEquidPiece_spec491 {d : ℕ} {step lo hi : Fin d → ℤ}
    {T : Finset ℤ} {pieceOf : ℤ → ℤ} {coord : ℤ → Fin d → ℤ} {X'' : Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (hProper : Set.InjOn (Sub272SandersAudit.gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)))
    (hrep : ∀ a ∈ X'', pieceOf a ∈ T
      ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = pieceOf a + Sub272SandersAudit.gapEval259 step (coord a))
    (hEquidPiece : ∀ (A : Finset ℤ), A ⊆ X'' → ∀ t ∈ T, ∀ p : Fin d → ℤ,
      Sub272SandersAudit.pairCount259
          (Sub274BogolyubovGap.translateBox260 t
            (Sub272SandersAudit.gapBox259 step lo hi))
          (A.filter (fun a => pieceOf a = t
            ∧ Sub272SandersAudit.parityVec259 coord a = p))
        ≤ R * Sub272SandersAudit.pairCount259 X''
          (A.filter (fun a => pieceOf a = t
            ∧ Sub272SandersAudit.parityVec259 coord a = p))) :
    Sub252MainTerm.UniformInt252 X'' (((T.card : ℝ) * (2 ^ d : ℝ)) * R) :=
  Sub274BogolyubovGap.uniform_of_bohr_cover260 hR hProper hrep hEquidPiece

/-- **Sub503 transfer quoted** (`pairSet_transfer_spec486`,
`Sub503Transfer.lean:164-171`, itself Sub486Fibre/Sub252MainTerm): for
`V ⊆ S = X''.image f`, `pairSet241c S V = intPairCount X'' B̃` and
`|V| = |B̃|`, where `B̃ = X''.filter (f · ∈ V)`. This is the exact sense
in which the ZMod pair count at `B` equals the integer pair count at
the preimage `B̃` (order-2 Freiman iso `f`; cf. Sub503
`pair_and_card_transfer486` in the `A.image f` direction). -/
theorem pairSet_transfer_spec491 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {V : Finset (ZMod N)} (hVS : V ⊆ X''.image f) :
    pairSet241c (X''.image f) V
        = Sub252MainTerm.intPairCount X'' (X''.filter (fun a => f a ∈ V))
      ∧ (V.card : ℝ) = (((X''.filter (fun a => f a ∈ V)).card : ℝ)) :=
  Sub503Transfer.pairSet_transfer_spec486 hf hVS

/-- **Cover representation quoted from `CoverDatum490`**
(`Sub523Cover.lean:749-750`): every `a ∈ S` carries its piece centre and
signed-box coordinates. Used in §3 for the box pair count at a
`(t,p)`-class. -/
theorem coverDatum490_rep_spec491 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {T : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (hcover : CoverDatum490 (kf := kf) (S := S) Γ ρ P c L T pieceOf coordOf) :
    ∀ a ∈ S, pieceOf a ∈ T ∧ coordOf a ∈ signedBox490 L
      ∧ a = pieceOf a + gapEvalZ490 c (coordOf a) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrep, _, _, _⟩ := hcover
  exact hrep

/-! ## §1. Box pair count at a parity class, and the diagonal bound -/

/-- `pairCountZ490 W B ≤ |B|²` for every witness set `W` (the pair set
is a subset of `B ×ˢ B`; ZMod form of Sub521 `pairCount259_le_card_sq489`). -/
theorem pairCountZ490_le_card_sq491 {N : ℕ} [NeZero N]
    (W B : Finset (ZMod N)) :
    pairCountZ490 W B ≤ (B.card : ℝ) ^ 2 := by
  have hnat : (pairSetMidZ490 W B).card ≤ B.card ^ 2 := by
    unfold pairSetMidZ490
    calc ((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z))).card
        ≤ (B ×ˢ B).card := Finset.card_filter_le _ _
      _ = B.card ^ 2 := by rw [Finset.card_product, pow_two]
  unfold pairCountZ490
  exact_mod_cast hnat

/-- **Box pair count on a parity class is exactly `|B|²`** (ZMod form of
Sub521 `pairCount_box_eq_card_sq489`): same-parity pairs in one
translated signed GAP box have their midpoint in the box (Sub523
`gap_midpoint_mem_translated_boxZ490`: averaged coordinates stay in
`[-(Lᵢ-1), Lᵢ-1]` and are integral by parity), giving `≥ |B|²`, and
`≤ |B|²` is trivial. Hence for a `(t,p)`-class `B` inside one cover
piece, `EquidZMod490` at `B` is the single-piece ⟺ form
`|B|² ≤ R · pairSet241c S B` (Sub521 `equidPiece488_iff489`). -/
theorem pairCountZ490_translateBox_eq_card_sq491 {N d : ℕ} [NeZero N]
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {coord : ZMod N → Fin d → ℤ}
    {t : ZMod N} {B : Finset (ZMod N)}
    (hcoord : ∀ a ∈ B, coord a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coord a))
    (hpar : ∀ a ∈ B, ∀ b ∈ B, parityVecZ490 coord a = parityVecZ490 coord b) :
    pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L)) B = (B.card : ℝ) ^ 2 :=
  le_antisymm (pairCountZ490_le_card_sq491 _ _)
    (card_sq_le_pairCount_translatedZ490 hcoord hpar)

/-- **Diagonal bound at the ZMod level** is in-tree
(Sub241c `card_le_pairSet241c`): `|B| ≤ pairSet241c S B` for `B ⊆ S`
(pairs `(a,a)`, `a + a ∈ 2S`). Quoted for §3. -/
theorem card_le_pairSet241c_spec491 {N : ℕ} [NeZero N]
    {S V : Finset (ZMod N)} (hVS : V ⊆ S) :
    (V.card : ℝ) ≤ pairSet241c S V :=
  Sub241cPairstep.card_le_pairSet241c hVS

/-! ## §2. `Janson491`: statement, `μ` and `Δ` bounds, numerics -/

/-- Unordered distinct `Y`-edges of `Ã`: pairs `(a,b)`, `a < b`, `a + b ∈ Y`. -/
def yEdge491 (Ã Y : Finset ℤ) : Finset (ℤ × ℤ) :=
  (Ã ×ˢ Ã).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 ∈ Y)

/-- `yPair491 Ã Y` = number of unordered distinct `Y`-pairs in `Ã` (real cast).
(Ordered distinct count is `2·yPair491`; cf. Sub253 `yPairCount253`.) -/
noncomputable def yPair491 (Ã Y : Finset ℤ) : ℝ :=
  ((yEdge491 Ã Y).card : ℝ)

/-- **Expected number of `Y`-pairs in a random `k`-subset**:
`μ = C(k,2) · yPair(Ã,Y) / C(|Ã|,2)`. -/
noncomputable def mu491 (Ã Y : Finset ℤ) (k : ℕ) : ℝ :=
  (k.choose 2 : ℝ) * yPair491 Ã Y / (Ã.card.choose 2 : ℝ)

/-- **Dependency-bound quantity `Δ491 Ã k = k⁴/|Ã|`** in the form requested
in the task (`Δ ≤ kf⁴/|B̃|`). This is the `Δ` slot of the Janson
statement `Janson491` below; see the `.md` §3 for the standard
dependent-pair `Δ` (union of sharing edges has 3 vertices, probability
`C(k,3)/C(n,3)`, trivial bound `≲ k³`) and the flagged discrepancy that
agent A must resolve. -/
noncomputable def delta491 (Ã : Finset ℤ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 4 / (Ã.card : ℝ)

/-- **`Janson491`** (named hypothesis; agent A's statement to be matched —
no `sub491_janson.*` file existed at writing time, see `.md`): a uniform
random `k`-subset `U ⊆ Ã` has `P(no Y-pair) ≥ exp(−μ − Δ/2)` in the
Bonferroni/Janson form, and `|{k-subsets}| ≥ (|Ã|/k)^k`, so
`μ + Δ/2 + 1 ≤ k·log(|Ã|/k)` forces `#good ≥ exp(k·log(|Ã|/k) − μ − Δ/2) > 1`,
i.e. some `U` has no distinct pair with sum in `Y`. Stated as the
existential conclusion under exactly that numeric hypothesis. -/
def Janson491 : Prop :=
  ∀ (Ã Y : Finset ℤ) (k : ℕ), 2 ≤ k → k ≤ Ã.card →
    mu491 Ã Y k + delta491 Ã k / 2 + 1
      ≤ (k : ℝ) * Real.log ((Ã.card : ℝ) / (k : ℝ)) →
    ∃ U ⊆ Ã, U.card = k ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y

/-- `|yEdge491 Ã Y| ≤ C(|Ã|,2)`: inject `(a,b) ↦ {a,b}` into
`Ã.powersetCard 2` (ordered by `a < b`, hence injective). -/
theorem yEdge491_card_le491 (Ã Y : Finset ℤ) :
    (yEdge491 Ã Y).card ≤ Ã.card.choose 2 := by
  classical
  have hle : (yEdge491 Ã Y).card ≤ (Ã.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (f := fun p : ℤ × ℤ => ({p.1, p.2} : Finset ℤ))
    · intro p hp
      rw [Finset.mem_coe, yEdge491, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hlt, _hsum⟩ := hp
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp1
      · exact hp2
    · intro p hp q hq hpq
      rw [Finset.mem_coe, yEdge491, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨_hp1, _hp2⟩, hplt, _⟩ := hp
      obtain ⟨⟨_hq1, _hq2⟩, hqlt, _⟩ := hq
      have hpq' : ({p.1, p.2} : Finset ℤ) = ({q.1, q.2} : Finset ℤ) := hpq
      have hmem1 : p.1 ∈ ({q.1, q.2} : Finset ℤ) := by
        rw [← hpq']
        simp
      have hmem2 : p.2 ∈ ({q.1, q.2} : Finset ℤ) := by
        rw [← hpq']
        simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exfalso; omega
      · exact Prod.ext h1 h2
      · exfalso; omega
      · exfalso; omega
  rwa [Finset.card_powersetCard] at hle

/-- **`μ491 Ã Y k ≤ k²`** (trivial `P ≤ 1` bound: `yPair ≤ C(|Ã|,2)`, so
`μ ≤ C(k,2) ≤ k²`; sharper `C(k,2) ≤ k²/2` also holds and is not needed):
no near-ambient bound on `|Y|` is consumed. -/
theorem mu491_le491 {Ã Y : Finset ℤ} {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Ã.card) :
    mu491 Ã Y k ≤ (k : ℝ) ^ 2 := by
  have hCnpos : (0 : ℝ) < (Ã.card.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans hk2 hkn)
  have hy : yPair491 Ã Y ≤ (Ã.card.choose 2 : ℝ) := by
    unfold yPair491
    exact_mod_cast yEdge491_card_le491 Ã Y
  have hCk : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 2 k
    have hk2nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    norm_num at h ⊢
    linarith
  have hstep : (k.choose 2 : ℝ) * yPair491 Ã Y
      ≤ (k.choose 2 : ℝ) * (Ã.card.choose 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  unfold mu491
  rw [div_le_iff₀ hCnpos]
  calc (k.choose 2 : ℝ) * yPair491 Ã Y
      ≤ (k.choose 2 : ℝ) * (Ã.card.choose 2 : ℝ) := hstep
    _ ≤ (k : ℝ) ^ 2 * (Ã.card.choose 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hCk (Nat.cast_nonneg _)

/-- `log k ≤ k` for `k > 0` (`log k ≤ k − 1`). -/
theorem log_le_self491 {k : ℕ} (hk : 0 < k) : Real.log (k : ℝ) ≤ (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos hkpos
  linarith

/-- `k⁴ ≤ exp(10·k)` (from `log(k⁴) = 4·log k ≤ 4k ≤ 10k`). -/
theorem pow_four_le_exp491 {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 4 ≤ Real.exp (10 * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := log_le_self491 hk
  have hlog4 : Real.log ((k : ℝ) ^ 4) ≤ 10 * (k : ℝ) := by
    rw [Real.log_pow]
    push_cast
    linarith [hlogk, hkpos.le]
  calc (k : ℝ) ^ 4 = Real.exp (Real.log ((k : ℝ) ^ 4)) :=
        (Real.exp_log (pow_pos hkpos 4)).symm
    _ ≤ Real.exp (10 * (k : ℝ)) := Real.exp_le_exp.mpr hlog4

/-- **`Δ491 Ã k ≤ 1`** once `k⁴ ≤ |Ã|` (in §3 from `k⁴ ≤ exp(10k) < |Ã|`). -/
theorem delta491_le_one491 {Ã : Finset ℤ} {k : ℕ}
    (hA : 0 < Ã.card) (h : (k : ℝ) ^ 4 ≤ (Ã.card : ℝ)) :
    delta491 Ã k ≤ 1 := by
  unfold delta491
  rw [div_le_one (by exact_mod_cast hA : (0 : ℝ) < (Ã.card : ℝ))]
  exact h

/-! ## §3. Main theorem: `EquidZMod490` modulo `Janson491` + `hno` -/

/-- **`EquidZMod490` at a produced tuple, modulo `Janson491`, at every
loss `R ≥ exp(10·kf)`** (generalized form; the task's `R = exp(363·kf)`
is `equidZMod490_of_hno_janson491` below).

Proof: fix `V ⊆ S = X''.image f`, `t ∈ T`, `p`, and `B = V_{t,p}`.
Box side `= |B|²` (§1). If `|B| ≤ R`, the diagonal bound
`|B| ≤ pairSet241c S B` closes (`|B|² ≤ R·|B| ≤ R·pairSet`).
If `|B| > R ≥ exp(10·kf)`: pull back to `B̃ ⊆ X'' ⊆ Xp ⊆ X` with
`|B̃| = |B|` (Sub503 transfer, §0); then `log|B̃| > 10·kf`,
`μ491 B̃ Y kf ≤ kf²`, `Δ491 B̃ kf ≤ 1`, and
`kf·log(|B̃|/kf) > 9·kf² ≥ μ + Δ/2 + 1`, so `Janson491` yields
`U ⊆ B̃`, `|U| = kf`, no distinct pair summing into `Y` — contradicting
`hno` from `ThresholdData` (the `ProducedTuple209` field). ∎ -/
theorem equidZMod490_of_ge_exp10_491 (hJ : Janson491)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d0 : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d0 f)
    (hkf12 : 10 ^ 12 ≤ kf)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {T : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (hcover : CoverDatum490 (kf := kf) (S := Xpp.image f)
      Γ ρ P c L T pieceOf coordOf)
    {R : ℝ} (hRge : Real.exp (10 * (kf : ℝ)) ≤ R) :
    EquidZMod490 (S := Xpp.image f) (T := T) (c := c) (L := L)
      (pieceOf := pieceOf) (coordOf := coordOf) (R := R) := by
  classical
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, _hdouble, _hXpdiag,
    _hXpne, _hthrXp, hXppXp, _hhalf, hf, _hNgt, _hNle, _hNbound, _hNodd⟩ :=
    hprod
  obtain ⟨_hkpos, _hXY, _h0Y, _hV, _hYpos, hno, _hnear, _hdiff, _hdle,
    _hraw, _hkbig⟩ := hdata
  have hrepS := coverDatum490_rep_spec491 hcover
  have hXpX : Xp ⊆ X := fun a ha => (Finset.mem_inter.mp (hXpsub ha)).2
  have hkf2 : 2 ≤ kf := by omega
  have hkfpos : 0 < kf := by omega
  have hkR : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast hkfpos
  have hkR2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf2
  have hlogk : Real.log (kf : ℝ) ≤ (kf : ℝ) := log_le_self491 hkfpos
  have hRnn : (0 : ℝ) ≤ R :=
    le_trans (Real.exp_pos _).le hRge
  intro V hV t _ht p
  set B : Finset (ZMod N) :=
    V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p) with hBdef
  have hBS : B ⊆ Xpp.image f := (Finset.filter_subset _ _).trans hV
  have hcoordB : ∀ a ∈ B, coordOf a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coordOf a) := by
    intro a ha
    have haB := Finset.mem_filter.mp ha
    obtain ⟨_hpt, hcoordmem, haeq⟩ := hrepS a (hBS ha)
    have hpa : pieceOf a = t := haB.2.1
    rw [hpa] at haeq
    exact ⟨hcoordmem, haeq⟩
  have hparB : ∀ a ∈ B, ∀ b ∈ B,
      parityVecZ490 coordOf a = parityVecZ490 coordOf b := by
    intro a ha b hb
    exact (Finset.mem_filter.mp ha).2.2.trans (Finset.mem_filter.mp hb).2.2.symm
  have hboxeq : pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L)) B
      = (B.card : ℝ) ^ 2 :=
    pairCountZ490_translateBox_eq_card_sq491 hcoordB hparB
  have hdiagB : (B.card : ℝ) ≤ pairSet241c (Xpp.image f) B :=
    card_le_pairSet241c_spec491 hBS
  by_cases hBcard : (B.card : ℝ) ≤ R
  · -- Diagonal range: `|B|² ≤ R·|B| ≤ R·pairSet`.
    rw [hboxeq]
    calc (B.card : ℝ) ^ 2 = (B.card : ℝ) * (B.card : ℝ) := by ring
      _ ≤ R * (B.card : ℝ) :=
          mul_le_mul_of_nonneg_right hBcard (Nat.cast_nonneg _)
      _ ≤ R * pairSet241c (Xpp.image f) B :=
          mul_le_mul_of_nonneg_left hdiagB hRnn
  · -- Large range: Janson + hno contradiction.
    exfalso
    push Not at hBcard
    set Btil : Finset ℤ := Xpp.filter (fun a => f a ∈ B) with hBtildef
    have hBtilXpp : Btil ⊆ Xpp := Finset.filter_subset _ _
    obtain ⟨_hpairtr, hcardtr⟩ := pairSet_transfer_spec491 hf hBS
    -- `hcardtr : (B.card) = (Btil.card)` (Btil is definitionally the filter there)
    have hcardBtil : (B.card : ℝ) = (Btil.card : ℝ) := hcardtr
    have hBtil_gt : Real.exp (10 * (kf : ℝ)) < (Btil.card : ℝ) := by
      rw [← hcardBtil]
      exact lt_of_le_of_lt hRge hBcard
    have hBtilposR : (0 : ℝ) < (Btil.card : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) hBtil_gt.le
    have hlogBtil : 10 * (kf : ℝ) < Real.log (Btil.card : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hBtil_gt
      rwa [Real.log_exp] at h
    have hk_le_Btil : kf ≤ Btil.card := by
      have hleR : (kf : ℝ) ≤ (Btil.card : ℝ) := by
        calc (kf : ℝ) = Real.exp (Real.log (kf : ℝ)) := (Real.exp_log hkR).symm
          _ ≤ Real.exp (Real.log (Btil.card : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith [hlogk, hlogBtil, hkR.le])
          _ = (Btil.card : ℝ) := Real.exp_log hBtilposR
      exact_mod_cast hleR
    have hmu : mu491 Btil Y kf ≤ (kf : ℝ) ^ 2 := mu491_le491 hkf2 hk_le_Btil
    have hdelta : delta491 Btil kf ≤ 1 := by
      apply delta491_le_one491
      · exact_mod_cast (by omega : 0 < Btil.card)
      · exact le_trans (pow_four_le_exp491 hkfpos) hBtil_gt.le
    have hcond : mu491 Btil Y kf + delta491 Btil kf / 2 + 1
        ≤ (kf : ℝ) * Real.log ((Btil.card : ℝ) / (kf : ℝ)) := by
      have hlogdiv : Real.log ((Btil.card : ℝ) / (kf : ℝ))
          = Real.log (Btil.card : ℝ) - Real.log (kf : ℝ) :=
        Real.log_div hBtilposR.ne' hkR.ne'
      have hlogdiff : 9 * (kf : ℝ)
          < Real.log (Btil.card : ℝ) - Real.log (kf : ℝ) := by
        linarith [hlogBtil, hlogk]
      have h9 : (9 : ℝ) * (kf : ℝ) ^ 2
          < (kf : ℝ) * Real.log ((Btil.card : ℝ) / (kf : ℝ)) := by
        rw [hlogdiv]
        have h := mul_lt_mul_of_pos_left hlogdiff hkR
        have heq : (kf : ℝ) * (9 * (kf : ℝ)) = 9 * (kf : ℝ) ^ 2 := by ring
        rwa [heq] at h
      have hk2sq : (4 : ℝ) ≤ (kf : ℝ) ^ 2 := by
        nlinarith [hkR2]
      linarith [hmu, hdelta, h9, hk2sq]
    obtain ⟨U, hUBtil, hUcard, hUfree⟩ := hJ Btil Y kf hkf2 hk_le_Btil hcond
    have hUX : U ⊆ X := hUBtil.trans (hBtilXpp.trans (hXppXp.trans hXpX))
    obtain ⟨a, haU, b, hbU, hab, hsumY⟩ := hno U hUX hUcard
    exact hUfree a haU b hbU hab hsumY

/-- **`EquidZMod490` at produced tuples modulo `Janson491`, at the task's
loss `R = exp(363·kf)`** (corollary of the generalized form, since
`exp(10·kf) ≤ exp(363·kf)`). -/
theorem equidZMod490_of_hno_janson491 (hJ : Janson491)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d0 : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d0 f)
    (hkf12 : 10 ^ 12 ≤ kf)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {T : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (hcover : CoverDatum490 (kf := kf) (S := Xpp.image f)
      Γ ρ P c L T pieceOf coordOf) :
    EquidZMod490 (S := Xpp.image f) (T := T) (c := c) (L := L)
      (pieceOf := pieceOf) (coordOf := coordOf)
      (R := Real.exp (363 * (kf : ℝ))) :=
  equidZMod490_of_ge_exp10_491 hJ hprod hkf12 hcover
    (Real.exp_le_exp.mpr (by
      have hkRnn : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
      linarith))

end Erdos787Analytic.Sub528Equid491

#print axioms Erdos787Analytic.Sub528Equid491.equidZMod490_spec491
#print axioms Erdos787Analytic.Sub528Equid491.hEquidPiece_spec491
#print axioms Erdos787Analytic.Sub528Equid491.pairCountZ490_translateBox_eq_card_sq491
#print axioms Erdos787Analytic.Sub528Equid491.mu491_le491
#print axioms Erdos787Analytic.Sub528Equid491.equidZMod490_of_ge_exp10_491
#print axioms Erdos787Analytic.Sub528Equid491.equidZMod490_of_hno_janson491
