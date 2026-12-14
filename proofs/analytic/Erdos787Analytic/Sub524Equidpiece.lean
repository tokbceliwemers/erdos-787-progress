import Erdos787Analytic.Sub521Gapcon
import Erdos787Analytic.Sub517Stanley
import Erdos787Analytic.Sub253UniformHno

/-!
# Sub490 scratch: is the Stanley-holed `EquidPiece488` violator realizable
# at produced tuples?  Finite search + asymptotic dichotomy.

Scratch only: `C:\Temp\opencode\sub490_equidpiece.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub490_equidpiece.lean` (retry once).
Namespace `Erdos787Analytic.Sub524Equidpiece`. No `sorry`.

## Verdict in one paragraph

The proposed violator family — interval host `[0,3^m)`, `A` = Stanley\(_m\),
holes \(H_A\) = off-diagonal integer midpoints of \(A\),
\(X''=[0,3^m)\setminus H_A\) (= Sub517's `Xp488 m`), single box
`Box = [0,3^m)`, parity classes in the 1-dim GAP coordinate — **does**
violate the equidistribution inequality at the box-density loss
(finite instance §1: even Stanley class \(B=\{0,4,10,12\}\) at \(m=3\):
box pair count \(16\), \(X''\)-pair count \(4\), ratio \(4>27/21\)).
But it is **not produced-like at any scale**: for \(kf\le 2^{m-1}+1\)
the evens set of Sub517 is a \(kf\)-subset of the holed host all of
whose pair sums are doubles of host points, so diagonal avoidance
`∀a∈Xp, a+a∉Y` already contradicts `hno` for *every* \(Y\) — no
hitting extra set, of any size, can rescue it (§1 finite `decide`,
§2 general `no_produced_Xp488`).  In the complementary branch
\(kf>2^{m-1}+1\), Sub517's `stanley_card_le_dd198_488` gives
\(2^m\le(Dd\,kf)^{198}\), and §2 proves every \(B\subseteq\) Stanley
then satisfies
`pairCount259 Box B ≤ (Dd kf)^198 · pairCount259 X'' B`
for *any* box, by `pairCount ≤ |B|²` and the diagonal pairs.
Hence this violator family is dead at genuine scale in both branches.
§3 adds the threshold/density arithmetic for the distinct
"Stanley-only" (\(X''=A\), density \((2/3)^m\) in its interval) shape:
`exp(kf^13/1024) ≤ 2^m` forces \((2/3)^m < 1/(544(Dd\,kf)^4)\) already
for \(kf\ge20\) (much weaker than the genuine `hkbig` floor).

Scope, honestly: §§1–2 decide the *proposed Stanley-holed violator
family*.  They do not prove `EquidPiece488` for arbitrary subsets of
an arbitrary produced \(X''\) (that remains `EquidAtProduced489` of
Sub521); §2's last theorem is quantified over subsets of the Stanley
set only, which is exactly the proposed violator.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub272SandersAudit
open Erdos787Analytic.Sub274BogolyubovGap
open Erdos787Analytic.Sub521Gapcon
open scoped Pointwise

namespace Erdos787Analytic.Sub524Equidpiece

set_option maxRecDepth 10000

/-! ## §0. Definitions quoted exactly -/

/-- `pairSetMid259` quoted (`Sub272SandersAudit.lean:137-138`):
ordered pairs in \(B^2\) whose sum is a double of a point of \(W\). -/
theorem pairSetMid259_spec490 (W B : Finset ℤ) :
    pairSetMid259 W B
      = (B ×ˢ B).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z)) :=
  rfl

/-- `pairCount259` quoted (`Sub272SandersAudit.lean:142-143`). -/
theorem pairCount259_spec490 (W B : Finset ℤ) :
    pairCount259 W B = ((pairSetMid259 W B).card : ℝ) :=
  rfl

/-- `gapEval259` quoted (`Sub272SandersAudit.lean:255-256`). -/
theorem gapEval259_spec490 {d : ℕ} (step : Fin d → ℤ) (v : Fin d → ℤ) :
    gapEval259 step v = ∑ i, v i * step i :=
  rfl

/-- `gapBox259` quoted (`Sub272SandersAudit.lean:267-268`). -/
theorem gapBox259_spec490 {d : ℕ} (step lo hi : Fin d → ℤ) :
    gapBox259 step lo hi
      = (Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)).image
          (gapEval259 step) :=
  rfl

/-- `parityVec259` quoted (`Sub272SandersAudit.lean:285-286`):
the parity class of \(a\) is the vector `fun i => coord a i % 2`. -/
theorem parityVec259_spec490 {d : ℕ} (coord : ℤ → Fin d → ℤ) (a : ℤ) :
    parityVec259 coord a = fun i => coord a i % 2 :=
  rfl

/-- `translateBox260` quoted (`Sub274BogolyubovGap.lean:205-206`). -/
theorem translateBox260_spec490 (t : ℤ) (Box : Finset ℤ) :
    translateBox260 t Box = Box.image (fun z => t + z) :=
  rfl

/-- The `hEquidPiece` field of `GAPContain485` quoted (Sub521
`gapContain485_spec489`, itself `Iff.rfl` for
`Sub498Fibreuni.GAPContain485`, `Sub498Fibreuni.lean:305-323`):
for every \(A\subseteq X''\), every translate \(t\in T\) and every
parity vector \(p\),
`pairCount259 (t + Box) A_{t,p} ≤ R * pairCount259 X'' A_{t,p}` with
`A_{t,p} = A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p)`. -/
theorem gapContain485_spec490 {kf : ℕ} {Xp Xpp : Finset ℤ} :
    Sub498Fibreuni.GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp) ↔
      ∃ (d : ℕ) (T : Finset ℤ) (step lo hi : Fin d → ℤ) (pieceOf : ℤ → ℤ)
          (coord : ℤ → Fin d → ℤ) (R ET ER : ℝ),
        0 ≤ R ∧
        Set.InjOn (gapEval259 step)
          ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)) ∧
        (∀ a ∈ Xp, ∃ t ∈ T, ∃ v ∈ Fintype.piFinset
            (fun i => Finset.Icc (lo i) (hi i)),
          a = t + gapEval259 step v) ∧
        (∀ a ∈ Xpp, pieceOf a ∈ T
          ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
          ∧ a = pieceOf a + gapEval259 step (coord a)) ∧
        (Xp.card : ℝ) / 2 ≤ (Xpp.card : ℝ) ∧
        (∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ T, ∀ p : Fin d → ℤ,
          pairCount259 (translateBox260 t (gapBox259 step lo hi))
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
            ≤ R * pairCount259 Xpp
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) ∧
        (T.card : ℝ) ≤ Real.exp ET ∧ R ≤ Real.exp ER ∧
        (d : ℝ) * Real.log 2 + ET + ER ≤ 363 * (kf : ℝ) + Real.log 8 :=
  Sub521Gapcon.gapContain485_spec489

/-- Single-piece reading quoted (Sub521 `equidPiece488_iff489`):
for `T = {a₀}`, `pieceOf ≡ a₀`, `EquidPiece488` is equivalent to the
uniform-type bound `|B|² ≤ R · pairCount259 Xpp B` per parity class
`B = A.filter (parityVec259 coord · = p)`. -/
theorem equidPiece488_iff490 {Xpp : Finset ℤ} {a₀ : ℤ} {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ} {R : ℝ}
    (hrep : ∀ a ∈ Xpp, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = a₀ + gapEval259 step (coord a)) :
    Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step)
        (lo := lo) (hi := hi) (coord := coord) (R := R) ↔
      ∀ (A : Finset ℤ), A ⊆ Xpp → ∀ p : Fin d → ℤ,
        ((A.filter (fun a => parityVec259 coord a = p)).card : ℝ) ^ 2
          ≤ R * pairCount259 Xpp
              (A.filter (fun a => parityVec259 coord a = p)) :=
  Sub521Gapcon.equidPiece488_iff489 hrep

/-- `hno` field shape quoted (`ThresholdData`,
`TuranConflict.lean:11832-11833`; near field `:11834`):
every `kf`-subset of the stage set `X` has a distinct pair with sum in `Y`,
and `|Y| ≤ (1 + kf⁻²⁹)·|X|`.  The finite theorems below use only the
`hno` + diagonal-avoidance shapes, with no size constraint on `Y`. -/
theorem hno_shape490 {kf : ℕ} {X Y : Finset ℤ} :
    (∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
    (∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :=
  id

/-! ## §1. Decisive finite instance (\(m=3\), all by `decide` on explicit sets)

`Xpp490` is \([0,27)\setminus H\) for \(H=\{2,5,6,7,8,11\}\) the
off-diagonal integer midpoints of Stanley\(_3=\{0,1,3,4,9,10,12,13\}\)
(python computation in the `.md`; also `Xp488_three490 :
Sub517Stanley.Xp488 3 = Xpp490` below, by `decide`, identifying it with
Sub517's holed interval).
`B490` is the even parity class of Stanley\(_3\) in the 1-dim GAP
coordinate `coord489 = id`; `K490`/`K5_490` are evens triples/5-sets
with all pair midpoints in `Xpp490`. -/

def Xpp490 : Finset ℤ :=
  {0, 1, 3, 4, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26}

def B490 : Finset ℤ := {0, 4, 10, 12}

def K490 : Finset ℤ := {0, 18, 20}

def K5_490 : Finset ℤ := {0, 18, 20, 24, 26}

theorem Xpp490_card490 : Xpp490.card = 21 := by decide

theorem B490_card490 : B490.card = 4 := by decide

theorem B490_subset_Xpp490 : B490 ⊆ Xpp490 := by decide

theorem B490_subset_S489 : B490 ⊆ S489 := by decide

theorem S489_subset_Xpp490 : S489 ⊆ Xpp490 := by decide

/-- Identification with Sub517's holed interval at \(m=3\). -/
theorem Xp488_three490 : Sub517Stanley.Xp488 3 = Xpp490 := by decide

/-- \(B490\) is midpoint-free with respect to `Xpp490` (off-diagonal
pairs of \(B490\) have midpoints in \(H\), removed from the host):
only diagonal pairs contribute to `pairCount259 Xpp490 B490`. -/
theorem B490_apfree490 : ∀ a ∈ B490, ∀ b ∈ B490, ∀ z ∈ Xpp490,
    a + b = z + z → a = b := by decide

/-- `pairCount259 Xpp490 B490 = 4 = |B490|` (upper bound by the
diagonal inclusion, as in Sub521 `not_equid489`; lower bound by the
diagonal pairs, Sub253 `card_le_intPairCount253`). -/
theorem pairCount_Xpp_B490 : pairCount259 Xpp490 B490 = 4 := by
  have hsub : pairSetMid259 Xpp490 B490 ⊆ B490.image (fun a => (a, a)) := by
    intro q hq
    obtain ⟨x, y⟩ := q
    rw [pairSetMid259, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hxB, hyB⟩, hmem⟩ := hq
    obtain ⟨z, hzX, hz⟩ := Finset.mem_image.mp hmem
    have hxy : x = y := B490_apfree490 x hxB y hyB z hzX hz.symm
    exact Finset.mem_image.mpr ⟨x, hxB, by rw [hxy]⟩
  have hle : pairCount259 Xpp490 B490 ≤ 4 := by
    have hnat : (pairSetMid259 Xpp490 B490).card ≤ 4 := by
      calc (pairSetMid259 Xpp490 B490).card
          ≤ (B490.image (fun a => (a, a))).card := Finset.card_le_card hsub
        _ ≤ B490.card := Finset.card_image_le
        _ = 4 := B490_card490
    unfold pairCount259
    exact_mod_cast hnat
  have hge : (4 : ℝ) ≤ pairCount259 Xpp490 B490 := by
    have h := Sub253UniformHno.card_le_intPairCount253 B490_subset_Xpp490
    rw [Sub272SandersAudit.intPairCount_eq_pairCount259, B490_card490] at h
    exact_mod_cast h
  exact le_antisymm hle hge

theorem B490_hcoord490 : ∀ a ∈ B490,
    coord489 a ∈ Fintype.piFinset
        (fun i => Finset.Icc (lo489 i) (hi489 i))
      ∧ a = 0 + gapEval259 step489 (coord489 a) :=
  fun a ha => ⟨coord489_mem489 (B490_subset_S489 ha),
    by simp [gapEval489, coord489]⟩

theorem B490_parity490 : ∀ a ∈ B490, ∀ b ∈ B490,
    parityVec259 coord489 a = parityVec259 coord489 b := by decide

/-- Box pair count on the parity class is \(|B|^2=16\) (Sub521
`pairCount_box_eq_card_sq489`: same-parity midpoints lie in the box). -/
theorem pairCount_Box_B490 :
    pairCount259 (translateBox260 0 (gapBox259 step489 lo489 hi489)) B490
      = 16 := by
  rw [pairCount_box_eq_card_sq489 B490_hcoord490 B490_parity490, B490_card490]
  norm_num

/-- **Finite equidistribution violation at the box-density loss**:
ratio \(=16/4=4 > 27/21\) (box size \(|[0,26]|=27\), \(|Xpp490|=21\)). -/
theorem not_pairCount_le490 :
    ¬ pairCount259 (translateBox260 0 (gapBox259 step489 lo489 hi489)) B490
        ≤ (27 / 21 : ℝ) * pairCount259 Xpp490 B490 := by
  rw [pairCount_Box_B490, pairCount_Xpp_B490]
  norm_num

theorem Xpp490_bounds490 : ∀ a ∈ Xpp490, (0 : ℤ) ≤ a ∧ a ≤ 26 := by decide

theorem Xpp490_hrep490 : ∀ a ∈ Xpp490,
    coord489 a ∈ Fintype.piFinset (fun i => Finset.Icc (lo489 i) (hi489 i))
      ∧ a = 0 + gapEval259 step489 (coord489 a) := by
  intro a ha
  refine ⟨?_, by simp [gapEval489, coord489]⟩
  rw [Fintype.mem_piFinset]
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [Finset.mem_Icc]
  exact Xpp490_bounds490 a ha

/-- **Full finite instance**: `EquidPiece488` fails for the holed host
`Xpp490` at the box-density loss \(R=27/21\), witnessed by
\(A=\) Stanley\(_3\), \(p\equiv0\) (filter \(=B490\)).  So the
violator is genuine as a bare GAP datum — exactly as in Sub521 §3,
with the host now the holed interval rather than Stanley itself. -/
theorem not_equidPiece_Xpp490 :
    ¬ Sub514Freiman.EquidPiece488 (Xpp := Xpp490) (a₀ := 0)
      (step := step489) (lo := lo489) (hi := hi489) (coord := coord489)
      (R := 27 / 21) := by
  rw [equidPiece488_iff490 Xpp490_hrep490]
  intro h
  have hle := h S489 S489_subset_Xpp490 (fun _ => 0)
  have hfilter : S489.filter (fun a => parityVec259 coord489 a = fun _ => 0)
      = B490 := by decide
  rw [hfilter, B490_card490, pairCount_Xpp_B490] at hle
  norm_num at hle

theorem K490_subset490 : K490 ⊆ Xpp490 := by decide

theorem K490_card490 : K490.card = 3 := by decide

theorem K490_midpoints490 : ∀ a ∈ K490, ∀ b ∈ K490, a ≠ b →
    ∃ z ∈ Xpp490, a + b = z + z := by decide

theorem K5_subset490 : K5_490 ⊆ Xpp490 := by decide

theorem K5_card490 : K5_490.card = 5 := by decide

theorem K5_midpoints490 : ∀ a ∈ K5_490, ∀ b ∈ K5_490, a ≠ b →
    ∃ z ∈ Xpp490, a + b = z + z := by decide

/-- **Finite evens obstruction, \(kf=3\)**: there is *no* set \(Y\)
(no size constraint whatsoever) satisfying diagonal avoidance on
`Xpp490` and `hno` at \(kf=3\) for the stage set \(X=Xpp490\).
The triple \(K490\) has all pair sums in \(2\cdot Xpp490\), which
diagonal avoidance forbids \(Y\) to contain.  In hitting-set terms:
the minimum admissible extra set is **infeasible** (a \(kf\)-subset
whose pair sums are all unhittable exists), at every budget. -/
theorem no_Y_diag_hno3_490 : ¬ ∃ Y : Finset ℤ,
    (∀ a ∈ Xpp490, a + a ∉ Y) ∧
    (∀ K ⊆ Xpp490, K.card = 3 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) := by
  rintro ⟨Y, hdiag, hno⟩
  obtain ⟨a, haK, b, hbK, habne, habY⟩ :=
    hno K490 K490_subset490 K490_card490
  obtain ⟨z, hzX, hz⟩ := K490_midpoints490 a haK b hbK habne
  exact hdiag z hzX (hz ▸ habY)

/-- Finite evens obstruction, \(kf=5\) (the 5-set \(K5\_490\)). -/
theorem no_Y_diag_hno5_490 : ¬ ∃ Y : Finset ℤ,
    (∀ a ∈ Xpp490, a + a ∉ Y) ∧
    (∀ K ⊆ Xpp490, K.card = 5 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) := by
  rintro ⟨Y, hdiag, hno⟩
  obtain ⟨a, haK, b, hbK, habne, habY⟩ :=
    hno K5_490 K5_subset490 K5_card490
  obtain ⟨z, hzX, hz⟩ := K5_midpoints490 a haK b hbK habne
  exact hdiag z hzX (hz ▸ habY)

/-- Packaged finite verdict at \(m=3\): the datum violates
equidistribution at box-density loss, yet admits no
diagonal-avoiding `hno` set \(Y\) at \(kf=3\) or \(5\) — the two
halves of the dichotomy, on one explicit tuple. -/
theorem finite_verdict490 :
    (¬ Sub514Freiman.EquidPiece488 (Xpp := Xpp490) (a₀ := 0)
      (step := step489) (lo := lo489) (hi := hi489) (coord := coord489)
      (R := 27 / 21)) ∧
    (¬ ∃ Y : Finset ℤ,
      (∀ a ∈ Xpp490, a + a ∉ Y) ∧
      (∀ K ⊆ Xpp490, K.card = 3 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)) :=
  ⟨not_equidPiece_Xpp490, no_Y_diag_hno3_490⟩

/-! ## §2. Asymptotic dichotomy for the holed family (all \(m\))

`StanleyInt490 k` is Stanley\(_k\) cast to `ℤ`.  It lies in Sub517's
holed host `Xp488 k` (its elements are not off-diagonal midpoints:
that would be a 3-AP in Stanley).  At produced-like data over the
host `Xp488 (m+1)` (stage set `X ⊇ Xp488 (m+1)`, diagonal avoidance,
`hno` at `kf`), either the data do not exist (\(kf\le2^m+1\), evens)
or \(2^{m+1}\le(Dd\,kf)^{198}\) and every \(B\subseteq\) Stanley\(_{m+1}\)
satisfies the equidistribution inequality at loss \((Dd\,kf)^{198}\)
for every box.  The proposed violator \(B\) (an even/odd Stanley
parity class, \(|B|=2^m\)) therefore cannot violate at genuine scale. -/

def StanleyInt490 (k : ℕ) : Finset ℤ :=
  (Sub512Uniform2.stanley487 k).image (fun n : ℕ => (n : ℤ))

theorem StanleyInt490_card490 (k : ℕ) : (StanleyInt490 k).card = 2 ^ k := by
  unfold StanleyInt490
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro a b hab
    have hab' : (a : ℤ) = (b : ℤ) := hab
    exact_mod_cast hab'
  rw [Finset.card_image_of_injective _ hinj,
    Sub512Uniform2.stanley487_card]

theorem mem_StanleyInt490 {k : ℕ} {a : ℤ} :
    a ∈ StanleyInt490 k ↔ ∃ n ∈ Sub512Uniform2.stanley487 k, (n : ℤ) = a := by
  simp [StanleyInt490]

/-- Stanley\(_k\) (in `ℤ`) is contained in the holed host `Xp488 k`:
an element of Stanley is never an off-diagonal midpoint of two
Stanley elements (3-AP-freeness, `stanley487_ap_free`). -/
theorem StanleyInt490_subset_Xp488 (k : ℕ) :
    StanleyInt490 k ⊆ Sub517Stanley.Xp488 k := by
  intro a ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
  rw [Sub517Stanley.mem_Xp488_iff (Sub512Uniform2.stanley487_lt hn)]
  intro hmem
  unfold Sub517Stanley.mid488 at hmem
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨hp1, hp2⟩, hpne, hpeven⟩ := hp
  have hsum : p.1 + p.2 = 2 * n := by omega
  exact hpne (Sub512Uniform2.stanley487_ap_free hp1 hp2 hn hsum)

/-- **Branch 1 (evens)**: produced-like data over `Xp488 (m+1)` force
\(kf > 2^m+1\).  (Contrapositive of Sub517 `no_produced_Xp488`.) -/
theorem kf_gt_of_diag_hno490 {m kf : ℕ} {X Y : Finset ℤ}
    (hXpX : Sub517Stanley.Xp488 (m + 1) ⊆ X)
    (hdiag : ∀ a ∈ Sub517Stanley.Xp488 (m + 1), a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    2 ^ m + 1 < kf := by
  by_contra hcon
  push Not at hcon
  exact Sub517Stanley.no_produced_Xp488 hcon hXpX hdiag hno

/-- **Branch 2 (budget)**: in that case \(2^{m+1}\le(Dd\,kf)^{198}\)
(Sub517 `stanley_card_le_dd198_488`, via `Dd kf ≥ kf^13`). -/
theorem stanley_card_le_dd198_of_diag_hno490 {m kf : ℕ} {X Y : Finset ℤ}
    (hXpX : Sub517Stanley.Xp488 (m + 1) ⊆ X)
    (hdiag : ∀ a ∈ Sub517Stanley.Xp488 (m + 1), a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 :=
  Sub517Stanley.stanley_card_le_dd198_488
    (kf_gt_of_diag_hno490 hXpX hdiag hno)

/-- **Dichotomy conclusion for the proposed violator**: at
produced-like data over the holed host, every \(B\subseteq\)
Stanley\(_{m+1}\) (in particular each parity class, the would-be
witnesses \(A_{t,p}\)) satisfies
`pairCount259 Box B ≤ (Dd kf)^198 * pairCount259 (Xp488 (m+1)) B`
for *every* witness box `Box`.  Proof: `pairCount Box B ≤ |B|²`
(Sub521), \(|B|\le2^{m+1}\le(Dd\,kf)^{198}\) (branch 2), and
\(|B|\le\) `pairCount Xp B` by the diagonal pairs (Sub253), using
\(B\subseteq\) Stanley \(\subseteq Xp488\).  Together with branch 1
(`kf ≤ 2^m+1` is impossible), the Stanley-holed violator family is
excluded at genuine scale. -/
theorem pairCount_le_dd198_of_stanley_subset490 {m kf : ℕ}
    {X Y Box B : Finset ℤ}
    (hXpX : Sub517Stanley.Xp488 (m + 1) ⊆ X)
    (hdiag : ∀ a ∈ Sub517Stanley.Xp488 (m + 1), a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hB : B ⊆ StanleyInt490 (m + 1)) :
    pairCount259 Box B
      ≤ (Sub69MdblBound.Dd kf) ^ 198
        * pairCount259 (Sub517Stanley.Xp488 (m + 1)) B := by
  have hBW : B ⊆ Sub517Stanley.Xp488 (m + 1) :=
    hB.trans (StanleyInt490_subset_Xp488 (m + 1))
  have hcardB : (B.card : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hnat : B.card ≤ 2 ^ (m + 1) := by
      calc B.card ≤ (StanleyInt490 (m + 1)).card := Finset.card_le_card hB
        _ = 2 ^ (m + 1) := StanleyInt490_card490 (m + 1)
    exact_mod_cast hnat
  have hR : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 :=
    stanley_card_le_dd198_of_diag_hno490 hXpX hdiag hno
  have hBleR : (B.card : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 :=
    le_trans hcardB hR
  have hdiagpair : (B.card : ℝ)
      ≤ pairCount259 (Sub517Stanley.Xp488 (m + 1)) B := by
    have h := Sub253UniformHno.card_le_intPairCount253 hBW
    rwa [Sub272SandersAudit.intPairCount_eq_pairCount259] at h
  have hDdnn : 0 ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.Dd_nonneg kf
  calc pairCount259 Box B ≤ (B.card : ℝ) ^ 2 :=
        Sub521Gapcon.pairCount259_le_card_sq489 Box B
    _ = (B.card : ℝ) * (B.card : ℝ) := by ring
    _ ≤ (Sub69MdblBound.Dd kf) ^ 198 * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_right hBleR (Nat.cast_nonneg _)
    _ ≤ (Sub69MdblBound.Dd kf) ^ 198
          * pairCount259 (Sub517Stanley.Xp488 (m + 1)) B :=
        mul_le_mul_of_nonneg_left hdiagpair (pow_nonneg hDdnn 198)

/-! ## §3. Threshold vs Stanley-only density (conditional arithmetic)

For the *distinct* shape \(X''=\) Stanley\(_m\) alone (interval density
\((2/3)^m\), \(|X''|=2^m\)), the threshold field
`thr(kf) ≤ |X''|` is already incompatible with the density floor
`1/(544·(Dd kf)^4)` (Sub252 `alpha_ge252` form) as soon as \(kf\ge20\):
`thr(kf) ≥ exp(kf^13/1024)`, so `exp(kf^13/1024) ≤ 2^m` forces
\(m\log2\ge kf^{13}/1024\), while \(-m\log(3/2)\) is then below
\(-\log(544(Dd\,kf)^4)\) using `log Dd ≤ 250·log kf + 700`
(Sub252 `log_Dd_le252`).  The genuine `hkbig` floor
(\(kf\ge115200C_1^2\approx2^{104}\)) is far stronger than \(kf\ge20\).
Note: this is *interval* density of the Stanley-only set; the in-tree
`alpha250` is ZMod density \(|X''|/N\).  The holed host of §2 has
interval density \(\to1/2\) (python, `.md`), so §3 does not apply to
it — §2's evens dichotomy is the operative obstruction there. -/

theorem exp_kf13_le_thr490 {kf : ℕ} (hk1 : 1 ≤ kf) :
    Real.exp ((kf : ℝ) ^ 13 / 1024)
      ≤ oneThirteenthThreshold (1 / 1024) kf := by
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast hk1
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hlognn : 0 ≤ Real.log (2 * (kf : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hbase : (1 : ℝ) ≤ (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
    one_le_pow₀ (by linarith)
  unfold oneThirteenthThreshold
  apply Real.exp_le_exp.mpr
  have heq : (kf : ℝ) ^ 13 / 1024
      = (1 / 1024 : ℝ) * (kf : ℝ) ^ 13 * 1 := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hbase (by positivity)

theorem log_three_ge_one490 : (1 : ℝ) ≤ Real.log 3 :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr
    (le_trans Real.exp_one_lt_d9.le (by norm_num))

/-- **Stanley-only density vs threshold**: if \(kf\ge20\),
`exp(kf^13/1024) ≤ 2^m`, and `log (Dd kf) ≤ 250·log kf + 700`, then
\((2/3)^m < 1/(544·(Dd\,kf)^4)\). -/
theorem stanley_density_lt490 {m kf : ℕ} (hkf : 20 ≤ kf)
    (hthr : Real.exp ((kf : ℝ) ^ 13 / 1024) ≤ (2 : ℝ) ^ m)
    (hlogDd : Real.log (Sub69MdblBound.Dd kf)
      ≤ 250 * Real.log (kf : ℝ) + 700) :
    (2 / 3 : ℝ) ^ m < 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) := by
  have hk1 : 1 ≤ kf := by omega
  have hkR : (20 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hkpos : (0 : ℝ) < (kf : ℝ) := by linarith
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  have hlog32 : (0.3 : ℝ) ≤ Real.log (3 / 2) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h3 := log_three_ge_one490
    linarith [Real.log_two_lt_d9]
  -- `kf^13/1024 ≤ m·log 2`, hence `kf^13 ≤ 711·m`.
  have hm_lower : (kf : ℝ) ^ 13 / 1024 ≤ (m : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (Real.exp_pos _) hthr
    rw [Real.log_exp, Real.log_pow] at h
    exact h
  have hm711 : (kf : ℝ) ^ 13 ≤ 711 * (m : ℝ) := by
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have h1 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.694 :=
      mul_le_mul_of_nonneg_left hlog2lt.le hmnn
    nlinarith [hm_lower, h1, pow_nonneg hkpos.le 13]
  -- `m·log(3/2) ≥ kf^13·0.3/711 ≥ kf^13/2370`.
  have hmlog : (kf : ℝ) ^ 13 / 2370 ≤ (m : ℝ) * Real.log (3 / 2) := by
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have h2 : (m : ℝ) * (0.3 : ℝ) ≤ (m : ℝ) * Real.log (3 / 2) :=
      mul_le_mul_of_nonneg_left hlog32 hmnn
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2370)]
    nlinarith [hm711, h2, pow_nonneg hkpos.le 13]
  -- `log(544·Dd^4) ≤ 1000·kf + 3343 < kf^13/2370 ≤ m·log(3/2)`.
  have hlog544 : Real.log (544 : ℝ) ≤ 543 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlogkf : Real.log (kf : ℝ) ≤ (kf : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hkpos) (by linarith)
  have hdenom : Real.log (544 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ 1000 * (kf : ℝ) + 3343 := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'),
      Real.log_pow]
    push_cast
    nlinarith [hlog544, hlogDd, hlogkf]
  have hpow12 : (20 : ℝ) ^ 12 ≤ (kf : ℝ) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) hkR 12
  have hkey : 1000 * (kf : ℝ) + 3343 < (m : ℝ) * Real.log (3 / 2) := by
    have h13 : (kf : ℝ) ^ 13 = (kf : ℝ) * (kf : ℝ) ^ 12 := by ring
    have hmul : (kf : ℝ) * (20 : ℝ) ^ 12 ≤ (kf : ℝ) ^ 13 := by
      rw [h13]
      exact mul_le_mul_of_nonneg_left hpow12 hkpos.le
    have h2370 : (1000 * (kf : ℝ) + 3343) * 2370 < (kf : ℝ) ^ 13 := by
      nlinarith [hmul, hkR, hkpos]
    have hlt : 1000 * (kf : ℝ) + 3343 < (kf : ℝ) ^ 13 / 2370 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2370)]
      exact h2370
    linarith [hlt, hmlog]
  -- Take logs of both sides.
  have hdenspos : (0 : ℝ) < (2 / 3 : ℝ) ^ m := by positivity
  have hrhspos : (0 : ℝ) < 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) := by
    positivity
  have hlogdens : Real.log ((2 / 3 : ℝ) ^ m) = -((m : ℝ) * Real.log (3 / 2)) := by
    have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), h32]
    ring
  have hlogrhs : Real.log (1 / (544 * (Sub69MdblBound.Dd kf) ^ 4))
      = -Real.log (544 * (Sub69MdblBound.Dd kf) ^ 4) := by
    rw [one_div, Real.log_inv]
  have hltlog : Real.log ((2 / 3 : ℝ) ^ m)
      < Real.log (1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)) := by
    rw [hlogdens, hlogrhs]
    linarith [hkey, hdenom]
  exact (Real.log_lt_log_iff hdenspos hrhspos).mp hltlog

/-- Corollary at the genuine threshold: `thr(kf) ≤ 2^m` (as would be
forced by `thr ≤ |X''|` for a Stanley-only \(X''\) of size \(2^m\))
plus \(kf\ge20\) implies the density bound, with `log Dd` supplied by
Sub252 `log_Dd_le252` for \(kf\ge2\). -/
theorem stanley_density_lt_of_thr490 {m kf : ℕ} (hkf : 20 ≤ kf)
    (hthr : oneThirteenthThreshold (1 / 1024) kf ≤ (2 : ℝ) ^ m) :
    (2 / 3 : ℝ) ^ m < 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) :=
  stanley_density_lt490 hkf
    (le_trans (exp_kf13_le_thr490 (by omega)) hthr)
    (Sub252MainTerm.log_Dd_le252 (by omega))

end Erdos787Analytic.Sub524Equidpiece

#print axioms Erdos787Analytic.Sub524Equidpiece.pairCount_Xpp_B490
#print axioms Erdos787Analytic.Sub524Equidpiece.not_equidPiece_Xpp490
#print axioms Erdos787Analytic.Sub524Equidpiece.no_Y_diag_hno3_490
#print axioms Erdos787Analytic.Sub524Equidpiece.no_Y_diag_hno5_490
#print axioms Erdos787Analytic.Sub524Equidpiece.finite_verdict490
#print axioms Erdos787Analytic.Sub524Equidpiece.StanleyInt490_subset_Xp488
#print axioms Erdos787Analytic.Sub524Equidpiece.pairCount_le_dd198_of_stanley_subset490
#print axioms Erdos787Analytic.Sub524Equidpiece.stanley_density_lt_of_thr490
