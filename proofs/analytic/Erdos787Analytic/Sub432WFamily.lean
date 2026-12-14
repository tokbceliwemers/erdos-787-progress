import Erdos787Analytic.Sub431Faces429

/- Sub432: the W-family (rich roots at depth t-2) test.

Notation shift from the assignment, made once and used throughout:
s := t-2 (root length), so the three F-count levels are
  A_y at s+1 = t-1,  B_y (=P_y) at s+2 = t,  D_y (=T_y) at s+3 = t+1,
M := mu S (s+1) = q_t/q_{t-1}, delta := delta k S, B := budget k S.
The drop is mu S (s+2) < exp(-B) * mu S (s+1), i.e. q_{t+1} < delta^3 M q_t.
All three counts use restriction to the FIRST s coordinates (oneface style
of Sub431, but with the uniform first-s restriction for all three maps, as
suggested in the handoff), via Sub431's `F`.

Results:
(1) `rich2`, its mass bound under the drop (constant-sharp light_roots),
    and `obstruction432`: an explicit two-type abstract model satisfying
    every counting/face constraint in the assignment (including
    sum B = M * sum A, P <= A^2, P <= T <= P*A, face-fail B-mass < 2*delta*q_t,
    and the strict drop) yet sum over rich2 roots is < delta * q_t.
    Hence counting + face inequalities alone cannot produce W; the missing
    input is exactly a lower bound on rich2 mass beyond face data.
(2) `diag_fail_mass`: the diagonal-triangle argument forces only
    sum_{fail} B > q_t (1 - delta^3 M), vacuous when delta^3 M >= 1.
(3) `light_const` / `light_const_F`: sharp constants. Coefficient
    (delta/c') on each root and mass >= c*delta*q_t contradict the drop
    iff c^2 >= c' (with strict drop, equality c^2 = c' already suffices).
    The borderline case c=2, c'=4 (factor 4 loss) is exactly sharp. -/
open Erdos787Analytic Erdos787Analytic.Sub426Window425
open Erdos787Analytic.Sub427Drop425 Erdos787Analytic.Sub428Delete425
open Erdos787Analytic.Sub431Faces429
open Classical

namespace Erdos787Analytic.Sub432WFamily
noncomputable section
set_option maxRecDepth 8192
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {s k : ℕ}

/-! ## The three F-counts at root length s (Sub431 style) -/

def restr {α : Type} (s n : ℕ) (x : Fin (s + n) → α) : Fin s → α :=
  fun i => x (Fin.castAdd n i)

/-- A_y = |V_y|: completions of the root y to level t-1 = s+1. -/
def Av (S : Finset (ZMod N)) (s : ℕ) (y : Fin s → ZMod N) : ℝ :=
  F (Q S (s + 1)) (restr s 1) y

/-- B_y = P_y: completions to level t = s+2 (ordered pairs in the link). -/
def Bv (S : Finset (ZMod N)) (s : ℕ) (y : Fin s → ZMod N) : ℝ :=
  F (Q S (s + 2)) (restr s 2) y

/-- D_y = T_y: completions to level t+1 = s+3 (ordered triangles). -/
def Dv (S : Finset (ZMod N)) (s : ℕ) (y : Fin s → ZMod N) : ℝ :=
  F (Q S (s + 3)) (restr s 3) y

theorem Av_nonneg (y : Fin s → ZMod N) : 0 ≤ Av S s y := by unfold Av F; positivity
theorem Bv_nonneg (y : Fin s → ZMod N) : 0 ≤ Bv S s y := by unfold Bv F; positivity
theorem Dv_nonneg (y : Fin s → ZMod N) : 0 ≤ Dv S s y := by unfold Dv F; positivity

theorem sum_Av : ∑ y, Av S s y = q S (s + 1) := sum_F _ _
theorem sum_Bv : ∑ y, Bv S s y = q S (s + 2) := sum_F _ _
theorem sum_Dv : ∑ y, Dv S s y = q S (s + 3) := sum_F _ _

/-- rich2: roots with delta * P_y^2 <= |V_y| * T_y, in F-count form. -/
def rich2 (k : ℕ) (S : Finset (ZMod N)) (s : ℕ) : Finset (Fin s → ZMod N) :=
  Finset.univ.filter (fun y => δ k S * Bv S s y ^ 2 ≤ Av S s y * Dv S s y)

theorem mem_rich2 {y : Fin s → ZMod N} :
    y ∈ rich2 k S s ↔ δ k S * Bv S s y ^ 2 ≤ Av S s y * Dv S s y := by
  simp [rich2]

/-! ## Abstract Cauchy core and the sharp light_roots constants -/

theorem core {ι : Type} (W : Finset ι) {A B D : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ y, 0 ≤ A y) (hB : ∀ y, 0 ≤ B y) (hD : ∀ y, 0 ≤ D y)
    (hw : ∀ y ∈ W, a * B y ^ 2 ≤ A y * D y) :
    a * (∑ y ∈ W, B y) ^ 2 ≤ (∑ y ∈ W, A y) * (∑ y ∈ W, D y) := by
  have hmid : Real.sqrt a * (∑ y ∈ W, B y) ≤
      ∑ y ∈ W, Real.sqrt (A y) * Real.sqrt (D y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    calc Real.sqrt a * B y = Real.sqrt (a * B y ^ 2) := by
          rw [Real.sqrt_mul ha, Real.sqrt_sq (hB y)]
      _ ≤ Real.sqrt (A y * D y) := Real.sqrt_le_sqrt (hw y hy)
      _ = Real.sqrt (A y) * Real.sqrt (D y) := Real.sqrt_mul (hA y) _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun y => Real.sqrt (A y))
    (fun y => Real.sqrt (D y))
  simp only [Real.sq_sqrt (hA _), Real.sq_sqrt (hD _)] at hcs
  have hBnn : 0 ≤ ∑ y ∈ W, B y := Finset.sum_nonneg fun y _ => hB y
  calc a * (∑ y ∈ W, B y) ^ 2 = (Real.sqrt a * (∑ y ∈ W, B y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha]
    _ ≤ (∑ y ∈ W, Real.sqrt (A y) * Real.sqrt (D y)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hBnn) hmid 2
    _ ≤ (∑ y ∈ W, A y) * (∑ y ∈ W, D y) := hcs

/-- Sharp constant form, abstract drop `prod < delta^3 * QB^2`:
    coefficient delta/c' per root and mass >= c*delta*QB contradict the
    drop whenever c' <= c^2 (equality included, since the drop is strict).
    Conclusion: such a W has mass < c*delta*QB. -/
theorem light_const {ι : Type} (W : Finset ι) {A B D : ι → ℝ}
    {δ c c' QB QA QD : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : 0 < c')
    (hcc' : c' ≤ c ^ 2) (hQB : 0 ≤ QB)
    (hA : ∀ y, 0 ≤ A y) (hB : ∀ y, 0 ≤ B y) (hD : ∀ y, 0 ≤ D y)
    (hsumA : ∑ y ∈ W, A y ≤ QA) (hsumD : ∑ y ∈ W, D y ≤ QD)
    (hdrop : QA * QD < δ ^ 3 * QB ^ 2)
    (hw : ∀ y ∈ W, (δ / c') * B y ^ 2 ≤ A y * D y) :
    (∑ y ∈ W, B y) < c * δ * QB := by
  by_contra! h
  have hkey := core W (div_nonneg hδ.le hc'.le) hA hB hD hw
  have hle1 : (δ / c') * (c * δ * QB) ^ 2 ≤ (δ / c') * (∑ y ∈ W, B y) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc hδ.le) hQB) h 2)
      (div_nonneg hδ.le hc'.le)
  have hle2 : (δ / c') * (∑ y ∈ W, B y) ^ 2 ≤ QA * QD :=
    hkey.trans (mul_le_mul hsumA hsumD (Finset.sum_nonneg fun y _ => hD y)
      (le_trans (Finset.sum_nonneg fun y _ => hA y) hsumA))
  have hratio : (1 : ℝ) ≤ c ^ 2 / c' := by
    rw [le_div_iff₀ hc']; simp [hcc']
  have hge : δ ^ 3 * QB ^ 2 ≤ (δ / c') * (c * δ * QB) ^ 2 := by
    have heq : (δ / c') * (c * δ * QB) ^ 2 = (c ^ 2 / c') * (δ ^ 3 * QB ^ 2) := by ring
    rw [heq]
    exact le_mul_of_one_le_left (by positivity) hratio
  linarith only [hle1, hle2, hge, hdrop]

/-- The same sharp form for the actual F-counts at root length s,
    deriving the drop product bound from the critical drop via `mu_step`
    (exactly as in Sub431 `light_roots`, but with general constants). -/
theorem light_const_F {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 < c') (hcc' : c' ≤ c ^ 2)
    (hs : 0 < S.card)
    (hd : mu S (s + 2) < Real.exp (-budget k S) * mu S (s + 1))
    (W : Finset (Fin s → ZMod N))
    (hw : ∀ y ∈ W, (δ k S / c') * Bv S s y ^ 2 ≤ Av S s y * Dv S s y) :
    (∑ y ∈ W, Bv S s y) < c * δ k S * q S (s + 2) := by
  have hδ : 0 < δ k S := Real.exp_pos _
  have hA : (∑ y ∈ W, Av S s y) ≤ q S (s + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
      (fun y _ _ => Av_nonneg y)).trans_eq sum_Av
  have hD : (∑ y ∈ W, Dv S s y) ≤ q S (s + 3) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
      (fun y _ _ => Dv_nonneg y)).trans_eq sum_Dv
  have hprod : q S (s + 1) * q S (s + 3) < δ k S ^ 3 * (q S (s + 2)) ^ 2 := by
    by_contra! hle
    apply (not_le.mpr hd)
    have hstep := mu_step hs (z := δ k S ^ 3) (r := s + 1) (by
      rw [mul_comm (q S (s + 3))]; exact hle)
    rw [δ_cube] at hstep
    exact hstep
  exact light_const W hδ hc hc' hcc' (qnn S _) Av_nonneg Bv_nonneg Dv_nonneg
    hA hD hprod hw

/-- rich2 mass bound: c = c' = 1 recovers Sub431 `light_roots` for the
    first-s restriction maps. In particular the rich2 B-mass is forced
    below delta*q_t at the drop -- so W = rich2 can NEVER witness the
    contradiction; one needs the converse lower bound, which is false
    in general (see obstruction432). -/
theorem rich2_mass_lt (hs : 0 < S.card)
    (hd : mu S (s + 2) < Real.exp (-budget k S) * mu S (s + 1)) :
    (∑ y ∈ rich2 k S s, Bv S s y) < δ k S * q S (s + 2) := by
  have h := light_const_F (c := 1) (c' := 1) zero_le_one one_pos (by norm_num) hs hd
    (rich2 k S s) (fun y hy => by
      have := mem_rich2.mp hy
      simpa using this)
  simpa using h

/-! ## Face-gap implies anti-rich (abstract Sub431 face_ratio) -/

theorem gap_anti_rich {A B D δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hl : δ * M * A ≤ B) (hh : D < δ ^ 2 * M * B) :
    A * D < δ * B ^ 2 := by
  have hB : 0 < B := by
    by_contra! h
    have hu := mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (pow_pos hδ 2) hM).le h
    exact (not_lt_of_ge hD) (hh.trans_le hu)
  rcases hA.eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  calc A * D < A * (δ ^ 2 * M * B) := mul_lt_mul_of_pos_left hh h
    _ = (δ * M * A) * (δ * B) := by ring
    _ ≤ B * (δ * B) := mul_le_mul_of_nonneg_right hl (mul_pos hδ hB).le
    _ = δ * B ^ 2 := by ring

/-! ## Face-fail mass for the first-s face, from Sub431 one_face -/

theorem face_fail_mass (hs : 0 < S.card)
    (hd : mu S (s + 2) < Real.exp (-budget k S) * mu S (s + 1)) :
    (∑ y ∈ Finset.univ.filter (fun y => ¬ Gap (δ k S * mu S (s + 1))
        (δ k S ^ 2 * mu S (s + 1)) (Av S s y) (Bv S s y) (Dv S s y)),
      Bv S s y) < 2 * δ k S * q S (s + 2) := by
  have hone := one_face (restr s 1) (restr s 2) (restr s 3) hs hd
  have hsum := sum_bad (Q S (s + 2)) (restr s 2)
    (fun y => Gap (δ k S * mu S (s + 1)) (δ k S ^ 2 * mu S (s + 1))
      (Av S s y) (Bv S s y) (Dv S s y))
  have hfil : (∑ y ∈ Finset.univ.filter (fun y => ¬ Gap (δ k S * mu S (s + 1))
        (δ k S ^ 2 * mu S (s + 1)) (Av S s y) (Bv S s y) (Dv S s y)), Bv S s y)
      = ∑ y, (if Gap (δ k S * mu S (s + 1)) (δ k S ^ 2 * mu S (s + 1))
          (Av S s y) (Bv S s y) (Dv S s y) then 0 else Bv S s y) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : Gap (δ k S * mu S (s + 1)) (δ k S ^ 2 * mu S (s + 1))
        (Av S s y) (Bv S s y) (Dv S s y) <;> simp [h]
  have hsum' : ((Q S (s + 2)).filter (fun x => ¬ Gap (δ k S * mu S (s + 1))
        (δ k S ^ 2 * mu S (s + 1)) (Av S s (restr s 2 x)) (Bv S s (restr s 2 x))
        (Dv S s (restr s 2 x)))).card =
      ∑ y, (if Gap (δ k S * mu S (s + 1)) (δ k S ^ 2 * mu S (s + 1))
        (Av S s y) (Bv S s y) (Dv S s y) then 0 else Bv S s y) := hsum
  rw [hfil, ← hsum']
  exact hone

/-! ## (2) The diagonal argument is insufficient -/

/-- Abstract root data with diagonal bound B_y <= D_y (triangles (a,b,a)).
    Pure counting then forces only sum_fail B > QB*(1 - delta^3*M). -/
theorem diag_fail_mass {ι : Type} [Fintype ι] {A B D : ι → ℝ} {δ M QB QD : ℝ}
    (hBsum : ∑ y, B y = QB) (hDsum : ∑ y, D y = QD)
    (hB : ∀ y, 0 ≤ B y) (hD : ∀ y, 0 ≤ D y)
    (hdiag : ∀ y, B y ≤ D y) (hdrop : QD < δ ^ 3 * M * QB) :
    QB * (1 - δ ^ 3 * M) <
      ∑ y ∈ Finset.univ.filter (fun y => ¬ (δ * M * A y ≤ B y ∧
        D y < δ ^ 2 * M * B y)), B y := by
  classical
  set P : ι → Prop := fun y => δ * M * A y ≤ B y ∧ D y < δ ^ 2 * M * B y with hP
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ P B
  rw [hBsum] at hpart
  have hholds : (∑ y ∈ Finset.univ.filter P, B y) ≤ QD := by
    calc (∑ y ∈ Finset.univ.filter P, B y) ≤ ∑ y ∈ Finset.univ.filter P, D y :=
          Finset.sum_le_sum fun y _ => hdiag y
      _ ≤ ∑ y, D y := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun y _ _ => hD y)
      _ = QD := hDsum
  have hfail : (∑ y ∈ Finset.univ.filter (fun y => ¬ P y), B y) =
      ∑ y ∈ Finset.univ.filter (fun y => ¬ (δ * M * A y ≤ B y ∧
        D y < δ ^ 2 * M * B y)), B y := rfl
  rw [← hfail]
  linarith only [hpart, hholds, hdrop]

/-- When delta^3*M >= 1 (in the critical regime delta^3*M >= delta^2*sqrt|S|
    via Sub428 `sqrt_size`: delta*M >= sqrt|S|), the diagonal conclusion
    QB*(1-delta^3*M) < sum_fail B has nonpositive left side: vacuous. -/
theorem diag_bound_vacuous {δ M QB : ℝ} (hbig : 1 ≤ δ ^ 3 * M) (hQB : 0 ≤ QB) :
    QB * (1 - δ ^ 3 * M) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos hQB
  linarith only [hbig]

/-! ## (3) Borderline roots: factor-4 loss is exactly at the sharp constant -/

theorem borderline_point {A B D δ M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hbord : B ≤ 2 * δ * M * A) (hfail : δ ^ 2 * M * B / 2 ≤ D) :
    (δ / 4) * B ^ 2 ≤ A * D := by
  have h1 : δ * B ≤ δ * (2 * δ * M * A) := mul_le_mul_of_nonneg_left hbord hδ.le
  calc (δ / 4) * B ^ 2 = B * (δ * B) / 4 := by ring
    _ ≤ B * (δ * (2 * δ * M * A)) / 4 := by
        have h2 := mul_le_mul_of_nonneg_left h1 hB
        linarith only [h2]
    _ = A * (δ ^ 2 * M * B / 2) := by ring
    _ ≤ A * D := mul_le_mul_of_nonneg_left hfail hA

/-- Borderline+face-fail roots have (delta/4)-richness (c'=4). They can
    contradict the drop only with mass >= 2*delta*QB (c=2, c^2=c'), and
    then only because the drop product inequality is strict. -/
theorem borderline_contra {ι : Type} (W : Finset ι) {A B D : ι → ℝ}
    {δ M QB : ℝ} (hδ : 0 < δ) (hQB : 0 < QB)
    (hA : ∀ y, 0 ≤ A y) (hB : ∀ y, 0 ≤ B y) (hD : ∀ y, 0 ≤ D y)
    (hw : ∀ y ∈ W, B y ≤ 2 * δ * M * A y ∧ δ ^ 2 * M * B y / 2 ≤ D y)
    (hmass : 2 * δ * QB ≤ ∑ y ∈ W, B y)
    (hdrop : (∑ y ∈ W, A y) * (∑ y ∈ W, D y) < δ ^ 3 * QB ^ 2) : False := by
  have hpt : ∀ y ∈ W, (δ / 4) * B y ^ 2 ≤ A y * D y :=
    fun y hy => borderline_point (hA y) (hB y) hδ (hw y hy).1 (hw y hy).2
  have hlt := light_const (c := 2) (c' := 4) W hδ zero_le_two (by norm_num)
    (by norm_num) hQB.le hA hB hD le_rfl le_rfl hdrop hpt
  linarith only [hlt, hmass]

/-! ## (1) Sharp obstruction: explicit two-type abstract model

Parameters: delta = 1/2, M = 64 (so delta*M = 32, delta^2*M = 16,
delta^3*M = 8). Type J (3 roots, joint-type, face holds, anti-rich):
  A=128, B=16384 (=delta*M*A*4, i.e. epsilon=3), D=65536 (=delta^2*M*B/4).
  AD / (delta B^2) = 1/(1+epsilon)^2 = 1/16 < 1.
Type X (4 roots, exceptional, face-fail, rich):
  A=128, B=2048 (< delta*M*A=4096), D=32768 (>= delta*B^2/A=16384).
Totals: sum A=896, sum B=57344=64*896 (so M=q_t/q_{t-1} exactly),
sum D=327680 < 8*57344=458752 (drop). Rich/face-fail B-mass = 8192,
while delta*sum B = 28672 and 2*delta*sum B = 57344. -/

def obA : (Fin 3 ⊕ Fin 4) → ℝ := fun _ => 128
def obB : (Fin 3 ⊕ Fin 4) → ℝ | Sum.inl _ => 16384 | Sum.inr _ => 2048
def obD : (Fin 3 ⊕ Fin 4) → ℝ | Sum.inl _ => 65536 | Sum.inr _ => 32768

def obRich : Finset (Fin 3 ⊕ Fin 4) :=
  Finset.univ.filter (fun y => (1 / 2 : ℝ) * obB y ^ 2 ≤ obA y * obD y)

def obFail : Finset (Fin 3 ⊕ Fin 4) :=
  Finset.univ.filter (fun y => ¬ ((1 / 2 : ℝ) * 64 * obA y ≤ obB y ∧
    obD y < (1 / 2 : ℝ) ^ 2 * 64 * obB y))

theorem ob_sumA : ∑ y, obA y = 896 := by
  rw [Fintype.sum_sum_type]; simp [obA, Finset.sum_const]; norm_num

theorem ob_sumB : ∑ y, obB y = 57344 := by
  rw [Fintype.sum_sum_type]; simp [obB, Finset.sum_const]; norm_num

theorem ob_sumD : ∑ y, obD y = 327680 := by
  rw [Fintype.sum_sum_type]; simp [obD, Finset.sum_const]; norm_num

theorem obRich_eq : obRich = Finset.univ.image Sum.inr := by
  ext y
  cases y with
  | inl i => simp [obRich, obA, obB, obD]; norm_num
  | inr i => simp [obRich, obA, obB, obD]; norm_num

theorem obFail_eq : obFail = Finset.univ.image Sum.inr := by
  ext y
  cases y with
  | inl i => simp [obFail, obA, obB, obD]; norm_num
  | inr i => simp [obFail, obA, obB, obD]; norm_num

theorem ob_rich_mass : ∑ y ∈ obRich, obB y = 8192 := by
  rw [obRich_eq, Finset.sum_image (fun x _ y _ h => Sum.inr.inj h)]
  simp only [obB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  norm_num

theorem ob_fail_mass : ∑ y ∈ obFail, obB y = 8192 := by
  rw [obFail_eq, Finset.sum_image (fun x _ y _ h => Sum.inr.inj h)]
  simp only [obB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  norm_num

/-- The obstruction package. Every assignment constraint holds, yet the
    rich2 B-mass 8192 is < delta * (sum B) = 28672. Hence no proof from
    counting + face inequalities (in the listed abstract form) can give
    a W with mass >= delta*q_t and per-root |V|T >= delta P^2. -/
theorem obstruction432 :
    (∑ y, obA y) = 896 ∧ (∑ y, obB y) = 57344 ∧ (∑ y, obD y) = 327680 ∧
    ((∑ y, obB y) = 64 * (∑ y, obA y)) ∧
    ((∑ y, obD y) < (1 / 2 : ℝ) ^ 3 * 64 * (∑ y, obB y)) ∧
    (∀ y, obB y ≤ obA y ^ 2) ∧ (∀ y, obD y ≤ obB y * obA y) ∧
    (∀ y, obB y ≤ obD y) ∧
    (∀ y, 0 ≤ obA y ∧ 0 ≤ obB y ∧ 0 ≤ obD y) ∧
    ((∑ y ∈ obFail, obB y) < 2 * (1 / 2 : ℝ) * (∑ y, obB y)) ∧
    ((∑ y ∈ obRich, obB y) < (1 / 2 : ℝ) * (∑ y, obB y)) ∧
    (∀ i : Fin 3, (1 / 2 : ℝ) * 64 * obA (Sum.inl i) ≤ obB (Sum.inl i) ∧
      obD (Sum.inl i) < (1 / 2 : ℝ) ^ 2 * 64 * obB (Sum.inl i) ∧
      ¬ ((1 / 2 : ℝ) * obB (Sum.inl i) ^ 2 ≤ obA (Sum.inl i) * obD (Sum.inl i))) ∧
    (∀ i : Fin 4, (1 / 2 : ℝ) * obB (Sum.inr i) ^ 2 ≤
      obA (Sum.inr i) * obD (Sum.inr i)) := by
  refine ⟨ob_sumA, ob_sumB, ob_sumD, by rw [ob_sumA, ob_sumB]; norm_num,
    by rw [ob_sumB, ob_sumD]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; cases y <;> norm_num [obA, obB]
  · intro y; cases y <;> norm_num [obA, obB, obD]
  · intro y; cases y <;> norm_num [obB, obD]
  · intro y; cases y <;> norm_num [obA, obB, obD]
  · rw [ob_fail_mass, ob_sumB]; norm_num
  · rw [ob_rich_mass, ob_sumB]; norm_num
  · intro i; norm_num [obA, obB, obD]
  · intro i; norm_num [obA, obB, obD]

#print axioms light_const_F
#print axioms rich2_mass_lt
#print axioms face_fail_mass
#print axioms diag_fail_mass
#print axioms borderline_contra
#print axioms obstruction432

end
end Erdos787Analytic.Sub432WFamily
