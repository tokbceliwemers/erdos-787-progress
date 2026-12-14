import Erdos787Analytic.Sub253UniformHno

/-!
# Sub485 (scratch): sphere-avoidance half-density instance for `YTransfer253`

Exact definitions (read verbatim in-tree):

* `Sub253UniformHno.yPairCount253 A Y :=
  ((((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card : ℝ))`
  (`Sub253UniformHno.lean:101-102`);
* `Sub253UniformHno.YTransfer253 X'' Y L :=
  ∀ A ⊆ X'', yPairCount253 A Y ≤ L * intPairCount X'' A`
  (`Sub253UniformHno.lean:106-107`), i.e. `A` is quantified over **all**
  subsets of `X''` (not fibres, not only `A = X''`);
* `Sub252MainTerm.intPairCount X A :=
  ((((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ X.image (fun z => z + z))).card : ℝ))`
  (`Sub252MainTerm.lean:78-79`).

Finite instance (python exact enumeration, see `.md`): digit box
`Xp485 = {4,5,6,7}^3` embedded in `ℤ` by `(d₀,d₁,d₂) ↦ d₀ + 30·d₁ + 900·d₂`
(base `30` exceeds every digit sum `< 15` and digit difference, so integer
sums/midpoints are digitwise).  `A485` is the digit sphere
`Σⱼ (2dⱼ' − 3)² = 19` in relative digits `d' = d − 4` (24 points); `Xpp485`
is `A485` plus 8 filler points outside the midpoint set of `A485`
(32 points, exactly half of `|Xp485| = 64`); `Y485 = (Xp485 ∪ {a+b : a≠b∈A485})
∖ 2·Xp485`.

Proved below by `decide` on the explicit literals: `A485 ⊆ Xpp485 ⊆ Xp485`,
`|Xp485| = 64`, `|Xpp485| = 32`, `|A485| = 24`, doubling
`|Xp485 + Xp485| = 343`, `Xp485 ⊆ Y485`, diagonal avoidance
`∀a∈Xp485, a+a∉Y485`, `intPairCount Xpp485 A485 = 24` (diagonal only:
every off-diagonal midpoint of `A485` was excluded from `Xpp485`),
`yPairCount253 A485 Y485 = 504`, hence `¬YTransfer253 Xpp485 Y485 20`.

Scope (honest): this is a **toy-budget** counterexample at a
produced-*like* tuple (doubling, half-density, diagonal, `Xp⊆Y` hold).
It is **not** a counterexample at the produced budget `(Dd kf)^198`
(which is astronomically larger than `20` at every `kf`), and it does not
satisfy `ThresholdData.hno` already at `kf = 8` for `X = Xp485`: the
parity class `K485` below (8 points) is `Y485`-sum-free.  The `.md` gives
the scaling family (ratio `≈|A|`), the parity-class obstruction
(`α ≥ |Xp|/2^m` for every diagonal `Y`), and the near-ambient audit.
No `sorry`, no `native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub253UniformHno
open Erdos787Analytic.Sub252MainTerm
open scoped Pointwise

namespace Erdos787Analytic.Sub502Ysearch

set_option maxRecDepth 262144
set_option maxHeartbeats 3200000

/-- Digit box `{4,5,6,7}³` via `(d₀,d₁,d₂) ↦ d₀ + 30d₁ + 900d₂`. -/
def Xp485 : Finset ℤ :=
  {3724, 3725, 3726, 3727, 3754, 3755, 3756, 3757, 3784, 3785, 3786, 3787,
   3814, 3815, 3816, 3817, 4624, 4625, 4626, 4627, 4654, 4655, 4656, 4657,
   4684, 4685, 4686, 4687, 4714, 4715, 4716, 4717, 5524, 5525, 5526, 5527,
   5554, 5555, 5556, 5557, 5584, 5585, 5586, 5587, 5614, 5615, 5616, 5617,
   6424, 6425, 6426, 6427, 6454, 6455, 6456, 6457, 6484, 6485, 6486, 6487,
   6514, 6515, 6516, 6517}

/-- Digit sphere `Σ (2dⱼ'−3)² = 19` (relative digits), 24 points. -/
def A485 : Finset ℤ :=
  {3725, 3726, 3754, 3757, 3784, 3787, 3815, 3816, 4624, 4627, 4714, 4717,
   5524, 5527, 5614, 5617, 6425, 6426, 6454, 6457, 6484, 6487, 6515, 6516}

/-- Sphere plus 8 filler points outside its midpoint set; `|X''| = |Xp|/2`. -/
def Xpp485 : Finset ℤ :=
  {3724, 3725, 3726, 3754, 3757, 3784, 3787, 3814, 3815, 3816, 4624, 4627,
   4655, 4685, 4714, 4717, 5524, 5527, 5555, 5585, 5614, 5617, 6424, 6425,
   6426, 6454, 6457, 6484, 6487, 6514, 6515, 6516}

/-- `(Xp ∪ {distinct pair sums of A}) ∖ 2Xp` (233 points, python-generated). -/
def Y485 : Finset ℤ :=
  {3724, 3725, 3726, 3727, 3754, 3755, 3756, 3757, 3784, 3785, 3786, 3787,
   3814, 3815, 3816, 3817, 4624, 4625, 4626, 4627, 4654, 4655, 4656, 4657,
   4684, 4685, 4686, 4687, 4714, 4715, 4716, 4717, 5524, 5525, 5526, 5527,
   5554, 5555, 5556, 5557, 5584, 5585, 5586, 5587, 5614, 5615, 5616, 5617,
   6424, 6425, 6426, 6427, 6454, 6455, 6456, 6457, 6484, 6485, 6486, 6487,
   6514, 6515, 6516, 6517, 7451, 7479, 7480, 7482, 7483, 7509, 7511, 7513,
   7538, 7540, 7541, 7542, 7544, 7569, 7571, 7573, 7599, 7600, 7602, 7603,
   7631, 8349, 8350, 8352, 8353, 8378, 8381, 8384, 8408, 8411, 8414, 8439,
   8440, 8442, 8443, 8468, 8471, 8474, 8498, 8501, 8504, 8529, 8530, 8532,
   8533, 9249, 9251, 9253, 9278, 9281, 9284, 9311, 9338, 9339, 9340, 9341,
   9342, 9343, 9344, 9371, 9398, 9401, 9404, 9429, 9431, 9433, 10148, 10150,
   10151, 10152, 10154, 10179, 10180, 10182, 10183, 10208, 10209, 10210,
   10211, 10212, 10213, 10214, 10238, 10240, 10241, 10242, 10244, 10268,
   10269, 10270, 10271, 10272, 10273, 10274, 10299, 10300, 10302, 10303,
   10328, 10330, 10331, 10332, 10334, 11049, 11051, 11053, 11078, 11081,
   11084, 11111, 11138, 11139, 11140, 11141, 11142, 11143, 11144, 11171,
   11198, 11201, 11204, 11229, 11231, 11233, 11949, 11950, 11952, 11953,
   11978, 11981, 11984, 12008, 12011, 12014, 12039, 12040, 12042, 12043,
   12068, 12071, 12074, 12098, 12101, 12104, 12129, 12130, 12132, 12133,
   12851, 12879, 12880, 12882, 12883, 12909, 12911, 12913, 12938, 12940,
   12941, 12942, 12944, 12969, 12971, 12973, 12999, 13000, 13002, 13003,
   13031}

/-- One digit-parity class of `Xp485` (8 points): the `hno` obstruction. -/
def K485 : Finset ℤ := {3724, 3726, 3784, 3786, 5524, 5526, 5584, 5586}

theorem card_Xp485 : Xp485.card = 64 := by decide

theorem card_Xpp485 : Xpp485.card = 32 := by decide

theorem card_A485 : A485.card = 24 := by decide

theorem A485_subset_Xpp485 : A485 ⊆ Xpp485 := by decide

theorem Xpp485_subset_Xp485 : Xpp485 ⊆ Xp485 := by decide

/-- Doubling of the digit box: `|Xp+Xp| = 7³ = 343`, ratio `343/64 ≤ 8`. -/
theorem card_add_Xp485 : (Xp485 + Xp485).card = 343 := by decide

theorem doubling_Xp485 : ((Xp485 + Xp485).card : ℝ) ≤ 8 * (Xp485.card : ℝ) := by
  rw [card_add_Xp485, card_Xp485]
  norm_num

/-- Half-density: `|Xp|/2 ≤ |X''|` (equality here). -/
theorem half_Xpp485 : (Xp485.card : ℝ) / 2 ≤ (Xpp485.card : ℝ) := by
  rw [card_Xp485, card_Xpp485]
  norm_num

theorem Xp485_subset_Y485 : Xp485 ⊆ Y485 := by decide

/-- Diagonal avoidance at `Xp`: `∀a∈Xp, a+a∉Y`. -/
theorem diag_Xp485 : ∀ a ∈ Xp485, a + a ∉ Y485 := by decide

/-- `intPairCount X'' A = |A| = 24`: only diagonal pairs have midpoint in `X''`. -/
theorem intPair_A485 : intPairCount Xpp485 A485 = 24 := by
  unfold intPairCount
  have h : ((A485 ×ˢ A485).filter
      (fun p => p.1 + p.2 ∈ Xpp485.image (fun z => z + z))).card = 24 := by
    decide
  rw [h]
  norm_num

/-- `yPairCount A Y = 504` for the sphere `A` at `Y485`. -/
theorem yPair_A485 : yPairCount253 A485 Y485 = 504 := by
  unfold yPairCount253
  have h : ((A485 ×ˢ A485).filter
      (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y485)).card = 504 := by
    decide
  rw [h]
  norm_num

/-- **Toy-budget failure**: ratio `504/24 = 21 > 20`, so
`YTransfer253 Xpp485 Y485 20` fails at `A = A485`.  (Not the produced
budget `(Dd kf)^198 ≥ 20`; see header scope note.) -/
theorem not_yTransfer485 : ¬ YTransfer253 Xpp485 Y485 20 := by
  intro hT
  have h := hT A485 A485_subset_Xpp485
  rw [yPair_A485, intPair_A485] at h
  norm_num at h

/-- The parity class `K485 ⊆ Xp485`, `|K485| = 8`, is `Y485`-sum-free:
`hno` at `kf = 8` already fails for `X = Xp485` (pair sums of `K485`
are digitwise even, hence in `2·Xp485`, hence outside `Y485`). -/
theorem K485_sumFree : SumFreeY253 Y485 K485 := by
  unfold SumFreeY253
  decide

theorem K485_subset_Xp485 : K485 ⊆ Xp485 := by decide

theorem card_K485 : K485.card = 8 := by decide

/-- Package: the produced-like fields that **do** hold at this instance
(doubling `≤8`, half-density, `A⊆X''⊆Xp⊆Y`, diagonal avoidance), the
exact pair counts, and the failure of transfer at the toy loss `20`. -/
theorem package485 :
    ((Xp485 + Xp485).card : ℝ) ≤ 8 * (Xp485.card : ℝ) ∧
    (Xp485.card : ℝ) / 2 ≤ (Xpp485.card : ℝ) ∧
    A485 ⊆ Xpp485 ∧ Xpp485 ⊆ Xp485 ∧ Xp485 ⊆ Y485 ∧
    (∀ a ∈ Xp485, a + a ∉ Y485) ∧
    intPairCount Xpp485 A485 = 24 ∧ yPairCount253 A485 Y485 = 504 ∧
    ¬ YTransfer253 Xpp485 Y485 20 ∧
    K485 ⊆ Xp485 ∧ K485.card = 8 ∧ SumFreeY253 Y485 K485 :=
  ⟨doubling_Xp485, half_Xpp485, A485_subset_Xpp485, Xpp485_subset_Xp485,
   Xp485_subset_Y485, diag_Xp485, intPair_A485, yPair_A485, not_yTransfer485,
   K485_subset_Xp485, card_K485, K485_sumFree⟩

#print axioms package485

end Erdos787Analytic.Sub502Ysearch
