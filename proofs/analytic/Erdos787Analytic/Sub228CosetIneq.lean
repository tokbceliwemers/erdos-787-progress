import Mathlib

/-!
# Sub228: the pure coset inequality is FALSE

Scratch only: `C:\Temp\opencode\sub228_cosetineq.lean` (+ numerics
`C:\Temp\opencode\sub228_search.py`). No edits to `proofs/`,
`verify_all.py`, `README`. Verify with
`lake env lean C:\Temp\opencode\sub228_cosetineq.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`. No `sorry`, no
`native_decide`; the finite check below is plain kernel `decide`.

## The question

For a finite abelian group `Q` and `n : Q → ℝ`, `n ≥ 0`, put
`t_C = (n*n)_{2C} = Σ_E n_E n_{2C-E}` and
`F(n) = Σ_C n_C t_C` (this is Sub226's `Σ_C n_C·t_C` over the
`ann(M_D)`-cosets, with `Q` the quotient group, `|Q| = |M_D|`).
Task conjecture: `F(n) ≥ (Σn)^3 / (2|Q|)` for all `Q, n`, i.e.
`R(n) := F(n)·|Q|/(Σn)^3 ≥ 1/2`.

## Verdict: false, already for cyclic `Q = ZMod 27`

Take `n = 1_T`, `T = {0,1,3,4,9,10,12,13} ⊆ Z/27`
(the numbers `< 27` with base-3 digits `0/1`, i.e. subset sums of
`{1,3,9}`). Then `Σn = 8`, and `F(n) = 8`: indeed `t_m = 1` for
`m ∈ T` and the only triple `(d,e,m) ∈ T^3` with `d+e = 2m` is the
diagonal `d = e = m` (`diag27` below, by `decide`;
the digit reason: `d,e,m ≤ 13 < 27/2` forces `d+e = 2m` as integers,
whence digitwise `d_i+e_i = 2m_i` with digits in `{0,1}`, forcing
`d = e = m`). Hence
`R = 27·8/8^3 = 27/64 = 0.421875 < 1/2`,
and `|S|^3/(2|Q|) = 256/27 > 8 = F` (`pure_false228`).

More generally `T_k = {base-3 digits 0/1} ⊆ Z_{3^k}` has
`|T_k| = 2^k`, `F(1_{T_k}) = |T_k|` (same digit argument: elements
`≤ (3^k-1)/2` force integer equality `d+e = 2m`), so
`R = 3^k/4^k = (3/4)^k → 0`. So **no** constant `c > 0` works in
`F ≥ c(Σn)^3/|Q|` for all finite abelian (even cyclic) `Q`; the
trivial universal bound is only `F ≥ (Σn)^3/|Q|^2`
(`cube_divide_card_sq_le_triple228` here: `F ≥ Σn^3` since
`t_C ≥ n_C^2`, and `Σn^3 ≥ (Σn)^3/|Q|^2` by Cauchy–Schwarz twice).
The same cube `{0,1}^k ⊆ (Z/3)^k` gives the counterexample in
product groups (checked in `sub228_search.py`).

## Numerics (`sub228_search.py`, output in session)

Minimise `R = F·|Q|/(Σn)^3` over the simplex (random Dirichlet at
9 alphas ×300, structured families uniform/two-point/interval/
subgroup-coset/geometric, uniform-on-subset exhaustive for
`|Q| ≤ 12` + flip search, SLSQP with analytic gradient
`∂F/∂n_k = t_k + 2Σ_m n_m n_{2m-k}` (finite-diff checked) +
projected gradient). Results for the requested groups: all minima
`≥ 1/2`, worst cases `Z_9: 0.5625` (digit set, `T = {0,1,3,4}`),
`Z_16: ≈0.677`, `Z_8: ≈0.686`, `Z_12: ≈0.726`, `Z_6/Z_3: 0.75`,
`Z_4: ≈0.968`, `Z_2: 1`. But `Z_27: 0.421875` (digit set, local
optimisation does not improve it), `Z_32: 0.5` (AP-free 8-set),
`Z_48: ≈0.423`, `Z_64: ≈0.361`, `Z_81: 0.316406` (digit set).
The `Z_m ≤ 16` range is simply too small to see `s^2 > 2|Q|` with
`s = |supp n|` and a midpoint-free support.

## Why the standard routes fail (Fourier included)

Fourier on `Q` (with `ñ(χ) = Σ_d n_d χ(d)`) gives, by expansion,
`F = (1/|Q|) Σ_χ ñ(χ)^2 · conj(ñ(2χ))` up to the conj convention;
main term `χ = 0` is `(Σn)^3/|Q|`, and
`|error| ≤ max_{χ≠0}|ñ(2χ)| · (|Q|Σn^2 - (Σn)^2) ≤ (Σn)(|Q|Σn^2-(Σn)^2)`.
So the near-uniform case `Σn^2 ≤ (3/2)(Σn)^2/|Q|` does give
`F ≥ (Σn)^3/(2|Q|)`. The concentrated case cannot be closed by
`F ≥ Σn^3 ≥ (Σn^2)^{3/2}/|Q|^{1/2} > (3/2)^{3/2}(Σn)^3/|Q|^2`,
which loses a factor `|Q|` — and the digit example shows this loss
is real, not analytic slack: it is concentrated
(`|Q|Σn^2/(Σn)^2 = 27/8 > 3/2`), its support is midpoint-free off
the diagonal, so every cross term in `F = Σ_{d,e} n_d n_e n_{(d+e)/2}`
with `d ≠ e` vanishes. Lagrange/face analysis sees the same wall:
a face minimiser on support `T` has value `P_T·(Σn)/|T|` with
`P_T = Σ_{m∈T} t_m`, and `P_T ≥ (Σn)^2|T|/(2|Q|)` is exactly the
false claim for midpoint-free `T` (`P_T = |T|`).

## Translation back to `hCoset219` (Sub226/Sub227)

Sub226 (`tripleCount218_eq_sum_coset225`, read verbatim):
`tripleCount218 S S D = Σ_{C∈cosets} n_C t_C`, `n_C = |S∩C|`,
`t_C = Σ_E n_E n_{2C-E}` over `ann(M_D)`-cosets in `ZMod N`
(`N` odd), `|cosets| = |M_D|`, quotient `Q` cyclic of order `|M_D|`.
So `hCoset219` asserts `F(n) ≥ (Σn)^3/(2|Q|)` for the specific
coset-count vector `n`. The pure inequality being false means
`hCoset219` must use that `n` comes from an actual produced `S`.
Precisely which structures do / do not exclude the digit minimiser
`n = 1_T` on `ZMod 27` (or `n = h·1_T`, `S` = union of the
`T`-cosets in `ZMod (27h)`, `h` odd; same ratio `27/64`):

* Cyclicity of `Q`: does NOT exclude — `ZMod 27` is cyclic.
* Realisability as coset counts: does NOT exclude — `1_T` (one point
  per `T`-coset) and `h·1_T` (full cosets) both realise it; `F`
  is homogeneous of degree 3, `R` scale-invariant.
* Doubling of `S` in `ZMod N`: does NOT exclude (for `k = 3`).
  In coset form: occupied sum-cosets `supp(n*n)` contribute at
  least one point each to `S+S`, so `|S+S| ≥ |supp(n*n)|`; here
  `supp(n*n) = Q` (digit sums `0,1,2` give all residues), and for
  the periodic lift `|S+S|/|S| = 27/8 = (3/2)^3 ≤ 2·Dd kf`
  (`Dd` is enormous, `~kf^181`). (The often-used form
  `Σ_C (n*n)_C ≤ 2Dd|S|` is wrong: `Σ_C (n*n)_C = |S|^2` always.)
  The family ratio `(3/2)^k` is unbounded in `k`, but `h` free
  decouples `|S|` from `k`, so no fixed `k` is excluded this way.
* `D219` tail/maximality at the produced `η219`: does NOT exclude
  by itself. For the periodic lift, `μ̂_S(ψ) = ñ_T(a)/27` for
  `ψ ∈ M` (index `a`), `0` outside `M`. All `ñ_T(a) ≠ 0`
  (odd order: a factor `1+ζ^{a3^j}` is never `0`), and
  `min_{a≠0} |μ̂_S| = 0.04039/27 ≈ 1.496e-3` (python).
  But `η219^2 = min_r term219(r) ≤ term219(1)`
  `= τ_1^3·#good_1/(32 N^2|S|^2) ≤ τ_1^3/(32N^2|S|)` with
  `τ_1 = tau1Canon S = midRepSum/(2|S|) = h/2` for this `S`, giving
  `η219^2 ≤ 1/1492992 ≈ 6.7e-7 < (1.496e-3)^2 ≈ 2.24e-6`.
  Hence every `ψ ∈ M` is in the large spectrum, tail is `0 ≤ η`
  outside, maximality forces `closure(D219) = M`, `|M_D| = 27`,
  and the conclusion would be exactly the false pure inequality
  (`F = 8h^3 < 512h^3/54`). So even the produced `η219` link, as
  quantified in Sub219/Sub227, does not rescue `hCoset219` for an
  abstract periodic digit set.
* What MUST exclude it: the produced-tuple package
  `ProducedTuple209` (Sub209), in particular the Freiman embedding
  scale `4 * (2•Xp - 2•Xp).card < N` together with `X'' ⊆ Xp` and
  `IsAddFreimanIso 2` of `f` on `X''` onto `S`. Indeed these imply
  `|S - S|_{ZMod N} ≤ |X'' - X''|_ℤ ≤ |2•Xp - 2•Xp| < N/4`
  (differences of `S` are images of differences of `X''`;
  `X''-X'' ⊆ 2•Xp-2•Xp` up to the injective dilation by 2).
  The digit minimiser has `S - S = ZMod N` (full difference cover,
  since `T - T = ZMod 27`), so it violates `|S-S| < N/4` outright.
  The same applies to the `Z_48/Z_64` AP-free numerics minimisers
  (`|T-T| = 45/48`, `61/64`). Any proof of a `hCoset`-type bound at
  produced scale must therefore feed in this embedding-scale
  difference-set restriction (equivalently `|S-S| < N/4` in
  `ZMod N`, plus the ThresholdData/diag and `#good`/`τ`
  hypotheses), not merely doubling/density/tail. Whether these
  suffice is the remaining genuine input; the pure coset
  inequality route is dead.

## Contents

* `conv228`, `triple228`: abstract `F`.
* `sq_le_conv228`, `sum_cube_le_triple228`: diagonal bound.
* `cube_le_card_sq_mul_cube_sum228`: `(Σn)^3 ≤ |Q|^2 Σn^3` (Cauchy ×2).
* `cube_divide_card_sq_le_triple228`: universal `F ≥ (Σn)^3/|Q|^2`.
* `triple_ind_eq_card228`: for `n = 1_T`, `F` = #triples
  `(d,e,m) ∈ T^3` with `d+e = 2m`.
* `diag27`, `triple27_eq`, `pure_false228`: the `ZMod 27`
  counterexample; the conjectured `∀ Q, ∀ n` inequality is false.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Sub228CosetIneq

set_option maxRecDepth 8192

section Abstract

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

/-- Cyclic-style convolution on an abstract finite abelian group:
`(n*n)_k = Σ_d n_d n_{k-d}`. -/
noncomputable def conv228 (n : Q → ℝ) (k : Q) : ℝ :=
  ∑ d, n d * n (k - d)

/-- `F(n) = Σ_C n_C (n*n)_{2C}` (Sub226 coset form). -/
noncomputable def triple228 (n : Q → ℝ) : ℝ :=
  ∑ C, n C * conv228 n (C + C)

theorem conv228_nonneg {n : Q → ℝ} (hn : ∀ C, 0 ≤ n C) (k : Q) :
    0 ≤ conv228 n k :=
  Finset.sum_nonneg fun d _ => mul_nonneg (hn d) (hn _)

/-- Diagonal term: `n_C^2 ≤ t_C = (n*n)_{2C}`. -/
theorem sq_le_conv228 {n : Q → ℝ} (hn : ∀ C, 0 ≤ n C) (C : Q) :
    n C ^ 2 ≤ conv228 n (C + C) := by
  have hCC : C + C - C = C := by abel
  calc n C ^ 2 = n C * n (C + C - C) := by rw [hCC]; ring
    _ ≤ conv228 n (C + C) :=
        Finset.single_le_sum (fun d _ => mul_nonneg (hn d) (hn _))
          (Finset.mem_univ C)

/-- Diagonal bound `Σ_C n_C^3 ≤ F(n)`. -/
theorem sum_cube_le_triple228 {n : Q → ℝ} (hn : ∀ C, 0 ≤ n C) :
    (∑ C, n C ^ 3) ≤ triple228 n := by
  apply Finset.sum_le_sum
  intro C _
  calc n C ^ 3 = n C * n C ^ 2 := by ring
    _ ≤ n C * conv228 n (C + C) :=
        mul_le_mul_of_nonneg_left (sq_le_conv228 hn C) (hn C)

/-- `(Σn)^3 ≤ |Q|^2 · Σn^3` by Cauchy–Schwarz twice:
`(Σn)^2 ≤ |Q|Σn^2` and `(Σn^2)^2 ≤ (Σn)(Σn^3)`. -/
theorem cube_le_card_sq_mul_cube_sum228 {n : Q → ℝ} (hn : ∀ C, 0 ≤ n C) :
    (∑ C, n C) ^ 3 ≤ ((Fintype.card Q : ℝ)) ^ 2 * (∑ C, n C ^ 3) := by
  classical
  set A : ℝ := ∑ C, n C with hAdef
  set B : ℝ := ∑ C, n C ^ 2 with hBdef
  set C3 : ℝ := ∑ C, n C ^ 3 with hC3def
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun C _ => hn C
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun C _ => sq_nonneg _
  have hC3nn : 0 ≤ C3 :=
    Finset.sum_nonneg fun C _ => pow_nonneg (hn C) 3
  have hcardnn : (0 : ℝ) ≤ (Fintype.card Q : ℝ) := by positivity
  have hA2 : A ^ 2 ≤ (Fintype.card Q : ℝ) * B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
      (fun _ => (1 : ℝ)) n
    simp only [one_mul, one_pow] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h
  have hB2 : B ^ 2 ≤ A * C3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
      (fun C => Real.sqrt (n C)) (fun C => n C * Real.sqrt (n C))
    have e1 : (∑ C, Real.sqrt (n C) * (n C * Real.sqrt (n C))) = B := by
      apply Finset.sum_congr rfl
      intro C _
      have hs : Real.sqrt (n C) * Real.sqrt (n C) = n C :=
        Real.mul_self_sqrt (hn C)
      calc Real.sqrt (n C) * (n C * Real.sqrt (n C))
          = n C * (Real.sqrt (n C) * Real.sqrt (n C)) := by ring
        _ = n C ^ 2 := by rw [hs]; ring
    have e2 : (∑ C, Real.sqrt (n C) ^ 2) = A := by
      apply Finset.sum_congr rfl
      intro C _
      exact Real.sq_sqrt (hn C)
    have e3 : (∑ C, (n C * Real.sqrt (n C)) ^ 2) = C3 := by
      apply Finset.sum_congr rfl
      intro C _
      rw [mul_pow, Real.sq_sqrt (hn C)]; ring
    rw [e1, e2, e3] at h
    exact h
  by_cases hA0 : A = 0
  · rw [hA0, zero_pow (show (3 : ℕ) ≠ 0 by norm_num)]
    exact mul_nonneg (sq_nonneg _) hC3nn
  · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
    have hBpos : 0 < B := by
      refine lt_of_le_of_ne hBnn (fun hB0 => hA0 ?_)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset Q)) (f := fun C => n C ^ 2)
        (fun C _ => sq_nonneg (n C))).mp hB0.symm
      apply Finset.sum_eq_zero
      intro C hC
      have : n C ^ 2 = 0 := hz C hC
      exact (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp this
    have hABle : A * B ≤ (Fintype.card Q : ℝ) * C3 := by
      have hprod : (A * B) * (A * B) ≤ (A * B) * ((Fintype.card Q : ℝ) * C3) := by
        calc (A * B) * (A * B) = A ^ 2 * B ^ 2 := by ring
          _ ≤ ((Fintype.card Q : ℝ) * B) * (A * C3) :=
              mul_le_mul hA2 hB2 (sq_nonneg B)
                (mul_nonneg hcardnn hBnn)
          _ = (A * B) * ((Fintype.card Q : ℝ) * C3) := by ring
      exact le_of_mul_le_mul_left hprod (mul_pos hApos hBpos)
    calc A ^ 3 = A ^ 2 * A := by ring
      _ ≤ ((Fintype.card Q : ℝ) * B) * A :=
          mul_le_mul_of_nonneg_right hA2 hAnn
      _ = (Fintype.card Q : ℝ) * (A * B) := by ring
      _ ≤ (Fintype.card Q : ℝ) * ((Fintype.card Q : ℝ) * C3) :=
          mul_le_mul_of_nonneg_left hABle hcardnn
      _ = ((Fintype.card Q : ℝ)) ^ 2 * C3 := by ring

/-- Universal weak bound `F(n) ≥ (Σn)^3 / |Q|^2` (the Sub226
unconditional `|S|^3/|M|^2` level; sharp in general up to the
digit family, which shows no `1/(2|Q|)` or any fixed-constant
improvement is possible). -/
theorem cube_divide_card_sq_le_triple228 {n : Q → ℝ} (hn : ∀ C, 0 ≤ n C) :
    (∑ C, n C) ^ 3 / ((Fintype.card Q : ℝ)) ^ 2 ≤ triple228 n := by
  have hcardpos : (0 : ℝ) < (Fintype.card Q : ℝ) := by
    have : 0 < Fintype.card Q := Fintype.card_pos
    exact_mod_cast this
  rw [div_le_iff₀ (pow_pos hcardpos 2)]
  refine le_trans (cube_le_card_sq_mul_cube_sum228 hn) ?_
  calc ((Fintype.card Q : ℝ)) ^ 2 * (∑ C, n C ^ 3)
      ≤ ((Fintype.card Q : ℝ)) ^ 2 * triple228 n :=
        mul_le_mul_of_nonneg_left (sum_cube_le_triple228 hn) (sq_nonneg _)
    _ = triple228 n * ((Fintype.card Q : ℝ)) ^ 2 := by ring

end Abstract

section Indicator

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

/-- Indicator function of a finset, as a real function. -/
noncomputable def ind228 (T : Finset Q) : Q → ℝ :=
  fun x => if x ∈ T then 1 else 0

theorem ind228_nonneg (T : Finset Q) (x : Q) : 0 ≤ ind228 T x := by
  unfold ind228
  split_ifs <;> norm_num

theorem sum_ind228 (T : Finset Q) : (∑ x, ind228 T x) = (T.card : ℝ) := by
  simp [ind228]

/-- Midpoint triples counted by `F(1_T)`. -/
def triples228 (T : Finset Q) : Finset (Q × Q × Q) :=
  (T ×ˢ T ×ˢ T).filter (fun p => p.2.1 + p.2.2 = p.1 + p.1)

/-- For `n = 1_T`, `F(n)` is the number of triples
`(m,d,e) ∈ T^3` with `d + e = m + m`. -/
theorem triple_ind_eq_card228 (T : Finset Q) :
    triple228 (ind228 T) = ((triples228 T).card : ℝ) := by
  classical
  have step1 : triple228 (ind228 T)
      = ∑ m, ∑ d, ind228 T m * ind228 T d * ind228 T (m + m - d) := by
    unfold triple228 conv228
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have step2 : ∀ m d : Q,
      ind228 T m * ind228 T d * ind228 T (m + m - d)
        = ∑ e, ind228 T m * ind228 T d * ind228 T e
            * (if d + e = m + m then (1 : ℝ) else 0) := by
    intro m d
    have hterm : ∀ e : Q,
        ind228 T m * ind228 T d * ind228 T e
            * (if d + e = m + m then (1 : ℝ) else 0)
          = if e = m + m - d then ind228 T m * ind228 T d * ind228 T e else 0 := by
      intro e
      by_cases he : d + e = m + m
      · have hee : e = m + m - d := by
          rw [← he]; abel
        rw [ite_eq_left he, ite_eq_left hee]
        ring
      · have hne : e ≠ m + m - d := by
          intro hbad
          apply he
          rw [hbad]; abel
        rw [ite_eq_right he, ite_eq_right hne]
        ring
    rw [Finset.sum_congr rfl (fun e _ => hterm e)]
    exact (Fintype.sum_ite_eq' (m + m - d)
      (fun e => ind228 T m * ind228 T d * ind228 T e)).symm
  rw [step1]
  have step3 : (∑ m, ∑ d, ind228 T m * ind228 T d * ind228 T (m + m - d))
      = ∑ m, ∑ d, ∑ e, ind228 T m * ind228 T d * ind228 T e
          * (if d + e = m + m then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro d _
    exact step2 m d
  rw [step3]
  have hset : triples228 T = Finset.univ.filter
      (fun p : Q × Q × Q => p.1 ∈ T ∧ p.2.1 ∈ T ∧ p.2.2 ∈ T
        ∧ p.2.1 + p.2.2 = p.1 + p.1) := by
    ext p
    simp only [triples228, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    tauto
  have hcard : ((triples228 T).card : ℝ)
      = ∑ p : Q × Q × Q, (if p.1 ∈ T ∧ p.2.1 ∈ T ∧ p.2.2 ∈ T
          ∧ p.2.1 + p.2.2 = p.1 + p.1 then (1 : ℝ) else 0) := by
    rw [hset]
    exact (Finset.sum_boole _ _).symm
  have hprod : (∑ p : Q × Q × Q, (if p.1 ∈ T ∧ p.2.1 ∈ T ∧ p.2.2 ∈ T
        ∧ p.2.1 + p.2.2 = p.1 + p.1 then (1 : ℝ) else 0))
      = ∑ m, ∑ d, ∑ e, (if m ∈ T ∧ d ∈ T ∧ e ∈ T
          ∧ d + e = m + m then (1 : ℝ) else 0) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hcard, hprod]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  by_cases hm : m ∈ T <;> by_cases hd : d ∈ T <;> by_cases he : e ∈ T <;>
    by_cases hsum : d + e = m + m <;>
    simp [ind228, hm, hd, he, hsum]

end Indicator

section Counterexample

/-- The digit set `T = {0,1,3,4,9,10,12,13} ⊆ ZMod 27`
(subset sums of `{1,3,9}`). -/
def T27 : Finset (ZMod 27) := {0, 1, 3, 4, 9, 10, 12, 13}

theorem card_T27 : T27.card = 8 := by decide

/-- Digit argument, finite form: the only midpoint triple in `T27`
is diagonal. Plain kernel `decide` over `27^3` cases. -/
theorem diag27 : ∀ d e m : ZMod 27, d ∈ T27 → e ∈ T27 → m ∈ T27 →
    d + e = m + m → d = m ∧ e = m := by
  decide

/-- The triple finset for `T27` is exactly the diagonal. -/
theorem triples27_eq : triples228 T27 = T27.image (fun m => (m, m, m)) := by
  ext ⟨m, d, e⟩
  simp only [triples228, Finset.mem_filter, Finset.mem_product,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hm, hd, he⟩, hsum⟩
    obtain ⟨h1, h2⟩ := diag27 d e m hd he hm hsum
    exact ⟨m, hm, by rw [h1, h2]⟩
  · rintro ⟨x, hx, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨⟨hx, hx, hx⟩, by abel⟩

/-- `F(1_{T27}) = 8`. -/
theorem triple27_eq : triple228 (ind228 T27) = 8 := by
  rw [triple_ind_eq_card228, triples27_eq,
    Finset.card_image_of_injective]
  · simp [card_T27]
  · intro a b hab
    exact congrArg Prod.fst hab

/-- `Σ_C 1_{T27} = 8`. -/
theorem sum27_eq : (∑ C, ind228 T27 C) = 8 := by
  rw [sum_ind228, card_T27]
  norm_num

/-- The ratio for the digit example: `F·|Q|/(Σn)^3 = 27/64 < 1/2`. -/
theorem ratio27 : triple228 (ind228 T27) * 27 / (∑ C, ind228 T27 C) ^ 3
    = 27 / 64 := by
  rw [triple27_eq, sum27_eq]
  norm_num

/-- The conjectured pure inequality fails at `Q = ZMod 27`,
`n = 1_{T27}`: `(Σn)^3/(2|Q|) = 256/27 > 8 = F(n)`. -/
theorem not_bound27 :
    ¬ ((∑ C, ind228 T27 C) ^ 3 / (2 * (Fintype.card (ZMod 27) : ℝ)))
      ≤ triple228 (ind228 T27) := by
  rw [sum27_eq, triple27_eq, ZMod.card 27]
  norm_num

/-- **Main verdict**: the pure inequality
`∀ finite abelian Q, ∀ n ≥ 0, (Σn)^3/(2|Q|) ≤ F(n)` is FALSE
(counterexample `Q = ZMod 27`, `n = 1_{T27}`). -/
theorem pure_false228 :
    ¬ ∀ (Q : Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
        (n : Q → ℝ), (∀ C, 0 ≤ n C) →
        (∑ C, n C) ^ 3 / (2 * (Fintype.card Q : ℝ)) ≤ triple228 n := by
  intro h
  have h27 := h (ZMod 27) (ind228 T27) (ind228_nonneg T27)
  exact not_bound27 h27

end Counterexample

end Sub228CosetIneq

#print axioms Sub228CosetIneq.pure_false228
#print axioms Sub228CosetIneq.cube_divide_card_sq_le_triple228
#print axioms Sub228CosetIneq.triple_ind_eq_card228
