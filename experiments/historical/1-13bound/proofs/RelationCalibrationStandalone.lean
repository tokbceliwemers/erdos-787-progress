import Init

/-!
# RelationCalibrationStandalone.lean
Pure Lean 4 (`Init` only) machine-checked proofs for Ruzsa-calibration barriers:
1. Abstract 11-point / 8-relation parallelogram scaling theorem (`parallelogram_double_scaling`).
2. Concrete Z^d Ruzsa ball-tower scaling (`ruzsa_center_scales_all`, `ruzsa_axis0_scales_all`) and
   `core_depth` lower bound (`core_depth_barrier_of_dyadic_chain`).
3. Exact greedy separator-palette bound (`separator_palette_greedy_bound`): if an independent set `I`
   of a separated component avoids `A` outside a palette `P`, then `I.length ≤ k * (P.length + 1)`
   whenever every `Nodup` sum-avoiding subset of `I` has size at most `k`.
-/

namespace Erdos787RelationCalibration

/-! ### Section 1: Abstract 11-Point / 8-Relation Parallelogram Scaling -/

theorem parallelogram_double_scaling
    (H : Int → Prop) (f : Int → Int)
    (h_hom : ∀ a b c, H a → H b → H c → a ≠ b → a + b = c → f a + f b = f c)
    (x0 xp2 xm2 xpp xpm xmp xmm y0 yp ym z0 : Int)
    (hx0 : H x0) (hxp2 : H xp2) (hxm2 : H xm2)
    (hxpp : H xpp) (hxpm : H xpm) (hxmp : H xmp) (hxmm : H xmm)
    (hy0 : H y0) (hyp : H yp) (hym : H ym) (hz0 : H z0)
    (d1 : x0 ≠ xp2) (d2 : xpp ≠ xpm) (d3 : x0 ≠ xm2) (d4 : xmp ≠ xmm)
    (d5 : xp2 ≠ xm2) (d6 : xpp ≠ xmm) (d7 : xpm ≠ xmp) (d8 : yp ≠ ym)
    (e1 : x0 + xp2 = yp) (e2 : xpp + xpm = yp)
    (e3 : x0 + xm2 = ym) (e4 : xmp + xmm = ym)
    (e5 : xp2 + xm2 = y0) (e6 : xpp + xmm = y0) (e7 : xpm + xmp = y0)
    (e8 : yp + ym = z0) :
    f y0 = 2 * f x0 ∧ f z0 = 2 * f y0 := by
  have r1 : f x0 + f xp2 = f yp := h_hom x0 xp2 yp hx0 hxp2 hyp d1 e1
  have r2 : f xpp + f xpm = f yp := h_hom xpp xpm yp hxpp hxpm hyp d2 e2
  have r3 : f x0 + f xm2 = f ym := h_hom x0 xm2 ym hx0 hxm2 hym d3 e3
  have r4 : f xmp + f xmm = f ym := h_hom xmp xmm ym hxmp hxmm hym d4 e4
  have r5 : f xp2 + f xm2 = f y0 := h_hom xp2 xm2 y0 hxp2 hxm2 hy0 d5 e5
  have r6 : f xpp + f xmm = f y0 := h_hom xpp xmm y0 hxpp hxmm hy0 d6 e6
  have r7 : f xpm + f xmp = f y0 := h_hom xpm xmp y0 hxpm hxmp hy0 d7 e7
  have r8 : f yp + f ym = f z0 := h_hom yp ym z0 hyp hym hz0 d8 e8
  constructor <;> omega

/-! ### Section 2: Lattice Vectors, Squared Norms, and Carry-Free Radix Projection -/

def vecAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
  | _, _ => []

def vecScale (k : Int) (v : List Int) : List Int :=
  v.map (fun x => k * x)

def normSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + normSq xs

def radix (Q : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + Q * radix Q xs

theorem vecAdd_length (u v : List Int) (h : u.length = v.length) :
    (vecAdd u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [vecAdd] at h ⊢
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      simp only [vecAdd, List.length_cons]
      have h' : xs.length = ys.length := by omega
      rw [ih ys h']

theorem vecScale_length (k : Int) (v : List Int) :
    (vecScale k v).length = v.length := by
  simp [vecScale]

theorem mem_vecAdd (u v : List Int) (a : Int) (ha : a ∈ vecAdd u v) :
    ∃ x ∈ u, ∃ y ∈ v, a = x + y := by
  induction u generalizing v with
  | nil => simp [vecAdd] at ha
  | cons x xs ih =>
    cases v with
    | nil => simp [vecAdd] at ha
    | cons y ys =>
      simp only [vecAdd, List.mem_cons] at ha
      rcases ha with rfl | htail
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · rcases ih ys htail with ⟨x', hx', y', hy', rfl⟩
        exact ⟨x', by simp [hx'], y', by simp [hy'], rfl⟩

theorem mem_vecScale (k : Int) (u : List Int) (a : Int) (ha : a ∈ vecScale k u) :
    ∃ x ∈ u, a = k * x := by
  induction u with
  | nil => simp [vecScale] at ha
  | cons x xs ih =>
    simp only [vecScale, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | htail
    · exact ⟨x, by simp, rfl⟩
    · rcases ih htail with ⟨x', hx', rfl⟩
      exact ⟨x', by simp [hx'], rfl⟩

theorem radix_vecAdd (Q : Int) (u v : List Int) (h : u.length = v.length) :
    radix Q (vecAdd u v) = radix Q u + radix Q v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [vecAdd, radix]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      have h' : xs.length = ys.length := by omega
      simp only [vecAdd, radix]
      rw [ih ys h']
      have hd : Q * (radix Q xs + radix Q ys) = Q * radix Q xs + Q * radix Q ys :=
        Int.mul_add Q (radix Q xs) (radix Q ys)
      omega

theorem radix_vecScale (Q k : Int) (v : List Int) :
    radix Q (vecScale k v) = k * radix Q v := by
  induction v with
  | nil => simp [vecScale, radix]
  | cons x xs ih =>
    have hcons : radix Q (vecScale k (x :: xs)) = k * x + Q * radix Q (vecScale k xs) := rfl
    have hcons2 : radix Q (x :: xs) = x + Q * radix Q xs := rfl
    rw [hcons, hcons2, ih]
    have hmul : Q * (k * radix Q xs) = k * (Q * radix Q xs) := by
      rw [← Int.mul_assoc, Int.mul_comm Q k, Int.mul_assoc]
    have hadd : k * x + k * (Q * radix Q xs) = k * (x + Q * radix Q xs) :=
      (Int.mul_add k x (Q * radix Q xs)).symm
    omega

theorem radix_inj_nonneg (Q : Int) (hQ : 0 < Q) :
    ∀ (u v : List Int), u.length = v.length →
      (∀ x ∈ u, 0 ≤ x ∧ x < Q) →
      (∀ y ∈ v, 0 ≤ y ∧ y < Q) →
      radix Q u = radix Q v → u = v := by
  intro u v hlen hu hv heq
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      have hx := hu x (by simp)
      have hy := hv y (by simp)
      simp only [radix] at heq
      have hmod1 : (x + Q * radix Q xs) % Q = x := by
        rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hx.1 hx.2
      have hmod2 : (y + Q * radix Q ys) % Q = y := by
        rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hy.1 hy.2
      have hxy : x = y := by
        calc
          x = (x + Q * radix Q xs) % Q := hmod1.symm
          _ = (y + Q * radix Q ys) % Q := by rw [heq]
          _ = y := hmod2
      subst hxy
      have htail_mul : Q * radix Q xs = Q * radix Q ys := by omega
      have htail : radix Q xs = radix Q ys :=
        Int.eq_of_mul_eq_mul_left (by omega : Q ≠ 0) htail_mul
      have hrest : xs = ys :=
        ih ys hlen' (fun a ha => hu a (by simp [ha])) (fun b hb => hv b (by simp [hb])) htail
      rw [hrest]

theorem vecScale_inj (k : Int) (hk : k ≠ 0) (u v : List Int) :
    vecScale k u = vecScale k v → u = v := by
  intro h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp [vecScale] at h
  | cons x xs ih =>
    cases v with
    | nil => simp [vecScale] at h
    | cons y ys =>
      simp only [vecScale, List.map_cons, List.cons.injEq] at h
      have hxy : x = y := Int.eq_of_mul_eq_mul_left hk h.1
      have hrest : xs = ys := ih ys h.2
      rw [hxy, hrest]

theorem vecAdd_replicate_inj (d : Nat) (c0 : Int) (u v : List Int)
    (hu : u.length = d) (hv : v.length = d) :
    vecAdd (List.replicate d c0) u = vecAdd (List.replicate d c0) v → u = v := by
  intro h
  induction d generalizing u v with
  | zero =>
    cases u <;> cases v <;> simp at hu hv ⊢
  | succ d ih =>
    cases u with
    | nil => simp at hu
    | cons x xs =>
      cases v with
      | nil => simp at hv
      | cons y ys =>
        simp only [List.length_cons] at hu hv
        simp only [List.replicate_succ, vecAdd, List.cons.injEq] at h
        have hxy : x = y := by omega
        have hrest : xs = ys := ih xs ys (by omega) (by omega) h.2
        rw [hxy, hrest]

theorem replicate_zero_normSq (m : Nat) : normSq (List.replicate m (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate, normSq, ih]

theorem normSq_front2 (a b : Int) (m : Nat) :
    normSq (a :: b :: List.replicate m (0 : Int)) = a * a + b * b := by
  simp [normSq, replicate_zero_normSq]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg hn hn

theorem normSq_nonneg (u : List Int) : 0 ≤ normSq u := by
  induction u with
  | nil => simp [normSq]
  | cons x xs ih =>
    simp only [normSq]
    have hx := int_sq_nonneg x
    omega

theorem int_lt_succ_sq (s : Nat) : (s : Int) < ((s : Int) + 1) * ((s : Int) + 1) := by
  have h1 : ((s : Int) + 1) * ((s : Int) + 1) = (s : Int) * (s : Int) + 2 * (s : Int) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have hsq : 0 ≤ (s : Int) * (s : Int) := int_sq_nonneg (s : Int)
  omega

theorem mem_bound_of_normSq_le (u : List Int) (s : Nat) (h : normSq u ≤ (s : Int)) :
    ∀ x ∈ u, -(s : Int) ≤ x ∧ x ≤ (s : Int) := by
  induction u with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    simp only [normSq] at h
    have hy := int_sq_nonneg y
    have hys := normSq_nonneg ys
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · have hx_le : x * x ≤ (s : Int) := by omega
      have hs1 : (s : Int) < ((s : Int) + 1) * ((s : Int) + 1) := int_lt_succ_sq s
      constructor
      · by_cases hlt : -(s : Int) ≤ x
        · exact hlt
        · have hneg : (s : Int) + 1 ≤ -x := by omega
          have hsq : ((s : Int) + 1) * ((s : Int) + 1) ≤ (-x) * (-x) :=
            Int.mul_self_le_mul_self (by omega) hneg
          rw [Int.neg_mul_neg] at hsq
          omega
      · by_cases hlt : x ≤ (s : Int)
        · exact hlt
        · have hpos : (s : Int) + 1 ≤ x := by omega
          have hsq : ((s : Int) + 1) * ((s : Int) + 1) ≤ x * x :=
            Int.mul_self_le_mul_self (by omega) hpos
          omega
    · exact ih (by omega) x hx_tail

/-! ### Section 3: Ruzsa Ball-Tower Scaling & `core_depth` Barrier -/

def ruzsaCenter (d : Nat) (c0 : Int) : List Int :=
  List.replicate d c0

def InRuzsaHost (d r : Nat) (c0 Q : Int) (x : Int) : Prop :=
  ∃ i : Nat, i ≤ r ∧ ∃ u : List Int,
    u.length = d ∧ normSq u ≤ ((r - i : Nat) : Int) ∧
    x = radix Q (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) u))

theorem layer_coords_bounded (d r i : Nat) (hi : i ≤ r) (c0 Q : Int)
    (hc0 : (r : Int) < c0) (hQ : ((2 ^ r : Nat) : Int) * (c0 + (r : Int)) < Q)
    (u : List Int) (hnu : normSq u ≤ ((r - i : Nat) : Int)) :
    ∀ x ∈ vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) u), 0 ≤ x ∧ x < Q := by
  intro x hx
  rcases mem_vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) u) x hx with ⟨a, ha, rfl⟩
  rcases mem_vecAdd (ruzsaCenter d c0) u a ha with ⟨xc, hxc, xu, hxu, rfl⟩
  have hxc_eq : xc = c0 := List.eq_of_mem_replicate hxc
  rw [hxc_eq]
  have hri : ((r - i : Nat) : Int) ≤ (r : Int) := by omega
  have hbu := mem_bound_of_normSq_le u (r - i) hnu xu hxu
  have ha_lo : 0 ≤ c0 + xu := by omega
  have ha_hi : c0 + xu ≤ c0 + (r : Int) := by omega
  have hpow_nat : 2 ^ i ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hi
  have hpow_int : ((2 ^ i : Nat) : Int) ≤ ((2 ^ r : Nat) : Int) := by exact_mod_cast hpow_nat
  have hpow_nn : (0 : Int) ≤ ((2 ^ i : Nat) : Int) := Int.natCast_nonneg _
  have hcr_nn : (0 : Int) ≤ c0 + (r : Int) := by omega
  constructor
  · exact Int.mul_nonneg hpow_nn ha_lo
  · have h1 : ((2 ^ i : Nat) : Int) * (c0 + xu) ≤ ((2 ^ i : Nat) : Int) * (c0 + (r : Int)) :=
      Int.mul_le_mul_of_nonneg_left ha_hi hpow_nn
    have h2 : ((2 ^ i : Nat) : Int) * (c0 + (r : Int)) ≤ ((2 ^ r : Nat) : Int) * (c0 + (r : Int)) :=
      Int.mul_le_mul_of_nonneg_right hpow_int hcr_nn
    omega

theorem layer_radix_ne_of_ne (d r i : Nat) (hi : i ≤ r) (c0 Q : Int)
    (hc0 : (r : Int) < c0) (hQ : ((2 ^ r : Nat) : Int) * (c0 + (r : Int)) < Q)
    (u v : List Int) (hu_len : u.length = d) (hv_len : v.length = d)
    (hnu : normSq u ≤ ((r - i : Nat) : Int)) (hnv : normSq v ≤ ((r - i : Nat) : Int))
    (hne : u ≠ v) :
    radix Q (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) u)) ≠
    radix Q (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) v)) := by
  intro heq
  have hpos_pow : (2 ^ i : Nat) > 0 := Nat.pow_pos (by omega)
  have hpos_int : ((2 ^ i : Nat) : Int) ≠ 0 := by omega
  have hQ_pos : 0 < Q := by
    have hp : (2 ^ r : Nat) ≥ 1 := Nat.pow_pos (by omega)
    have hcr : (0 : Int) < c0 + (r : Int) := by omega
    have hmul : 0 < ((2 ^ r : Nat) : Int) * (c0 + (r : Int)) :=
      Int.mul_pos (by omega) hcr
    omega
  have hlen1 : (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) u)).length = d := by
    rw [vecScale_length, vecAdd_length]
    · simp [ruzsaCenter]
    · simp [ruzsaCenter, hu_len]
  have hlen2 : (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) v)).length = d := by
    rw [vecScale_length, vecAdd_length]
    · simp [ruzsaCenter]
    · simp [ruzsaCenter, hv_len]
  have hvec := radix_inj_nonneg Q hQ_pos _ _ (by omega)
    (layer_coords_bounded d r i hi c0 Q hc0 hQ u hnu)
    (layer_coords_bounded d r i hi c0 Q hc0 hQ v hnv) heq
  have hadd := vecScale_inj ((2 ^ i : Nat) : Int) hpos_int _ _ hvec
  have huv := vecAdd_replicate_inj d c0 u v hu_len hv_len hadd
  exact hne huv

theorem radix_layer_sum (d i : Nat) (c0 Q : Int) (u v w : List Int)
    (hu : u.length = d) (hv : v.length = d) (_hw : w.length = d)
    (hsum : vecAdd (vecAdd (ruzsaCenter d c0) u) (vecAdd (ruzsaCenter d c0) v) =
      vecScale (2 : Int) (vecAdd (ruzsaCenter d c0) w)) :
    radix Q (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) u)) +
    radix Q (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) v)) =
    radix Q (vecScale ((2 ^ (i + 1) : Nat) : Int) (vecAdd (ruzsaCenter d c0) w)) := by
  have hlen1 : (vecAdd (ruzsaCenter d c0) u).length = (vecAdd (ruzsaCenter d c0) v).length := by
    rw [vecAdd_length _ _ (by simp [ruzsaCenter, hu]), vecAdd_length _ _ (by simp [ruzsaCenter, hv])]
  have hpow : ((2 ^ (i + 1) : Nat) : Int) = ((2 ^ i : Nat) : Int) * (2 : Int) := by
    rw [Nat.pow_succ, Int.natCast_mul]
    rfl
  rw [radix_vecScale, radix_vecScale, radix_vecScale]
  rw [← Int.mul_add]
  rw [← radix_vecAdd Q _ _ hlen1, hsum, radix_vecScale, hpow, Int.mul_assoc]

theorem vecAdd_center_add (d : Nat) (c0 : Int) (u v w : List Int)
    (hu : u.length = d) (hv : v.length = d) (hw : w.length = d)
    (huv : vecAdd u v = vecScale 2 w) :
    vecAdd (vecAdd (ruzsaCenter d c0) u) (vecAdd (ruzsaCenter d c0) v) =
      vecScale (2 : Int) (vecAdd (ruzsaCenter d c0) w) := by
  induction d generalizing u v w with
  | zero => cases u <;> cases v <;> cases w <;> simp [ruzsaCenter, vecAdd, vecScale] at hu hv hw ⊢
  | succ d ih =>
    cases u with
    | nil => simp at hu
    | cons ux uxs =>
      cases v with
      | nil => simp at hv
      | cons vx vxs =>
        cases w with
        | nil => simp at hw
        | cons wx wxs =>
          simp only [List.length_cons] at hu hv hw
          simp only [vecAdd, vecScale, List.map_cons, List.cons.injEq] at huv
          simp only [ruzsaCenter, List.replicate_succ, vecAdd, vecScale, List.map_cons, List.cons.injEq]
          constructor
          · omega
          · exact ih uxs vxs wxs (by omega) (by omega) (by omega) huv.2

theorem ruzsa_shifted_double_step (d r i : Nat) (hi : i + 4 ≤ r) (c0 Q : Int)
    (hc0 : (r : Int) < c0) (hQ : ((2 ^ r : Nat) : Int) * (c0 + (r : Int)) < Q)
    (s0 s1 : Int) (hs_bound : ∀ a b : Int,
      ((a = s0 ∧ b = s1) ∨
       (a = s0 + 2 ∧ b = s1) ∨ (a = s0 - 2 ∧ b = s1) ∨
       (a = s0 + 1 ∧ b = s1 + 1) ∨ (a = s0 + 1 ∧ b = s1 - 1) ∨
       (a = s0 - 1 ∧ b = s1 + 1) ∨ (a = s0 - 1 ∧ b = s1 - 1)) →
      a * a + b * b ≤ ((r - i : Nat) : Int))
    (hm_bound : ∀ a b : Int,
      ((a = s0 ∧ b = s1) ∨ (a = s0 + 1 ∧ b = s1) ∨ (a = s0 - 1 ∧ b = s1)) →
      a * a + b * b ≤ ((r - (i + 1) : Nat) : Int))
    (ht_bound : s0 * s0 + s1 * s1 ≤ ((r - (i + 2) : Nat) : Int))
    (hd : 2 ≤ d)
    (f : Int → Int)
    (h_hom : ∀ a b c, InRuzsaHost d r c0 Q a → InRuzsaHost d r c0 Q b →
      InRuzsaHost d r c0 Q c → a ≠ b → a + b = c → f a + f b = f c) :
    let m := d - 2
    let pt (j : Nat) (a b : Int) : Int :=
      radix Q (vecScale ((2 ^ j : Nat) : Int) (vecAdd (ruzsaCenter d c0) (a :: b :: List.replicate m 0)))
    f (pt (i + 1) s0 s1) = 2 * f (pt i s0 s1) ∧
    f (pt (i + 2) s0 s1) = 2 * f (pt (i + 1) s0 s1) := by
  intro m pt
  have hm_len : ∀ a b : Int, (a :: b :: List.replicate m 0).length = d := by
    intro a b
    simp [m]
    omega
  have hmem_i : ∀ a b : Int, a * a + b * b ≤ ((r - i : Nat) : Int) →
      InRuzsaHost d r c0 Q (pt i a b) := by
    intro a b hnorm
    refine ⟨i, by omega, a :: b :: List.replicate m 0, hm_len a b, ?_, rfl⟩
    rw [normSq_front2]
    exact hnorm
  have hmem_i1 : ∀ a b : Int, a * a + b * b ≤ ((r - (i + 1) : Nat) : Int) →
      InRuzsaHost d r c0 Q (pt (i + 1) a b) := by
    intro a b hnorm
    refine ⟨i + 1, by omega, a :: b :: List.replicate m 0, hm_len a b, ?_, rfl⟩
    rw [normSq_front2]
    exact hnorm
  have hmem_i2 : InRuzsaHost d r c0 Q (pt (i + 2) s0 s1) := by
    refine ⟨i + 2, by omega, s0 :: s1 :: List.replicate m 0, hm_len s0 s1, ?_, rfl⟩
    rw [normSq_front2]
    exact ht_bound
  have hne_i : ∀ a1 b1 a2 b2 : Int,
      a1 * a1 + b1 * b1 ≤ ((r - i : Nat) : Int) →
      a2 * a2 + b2 * b2 ≤ ((r - i : Nat) : Int) →
      (a1 ≠ a2 ∨ b1 ≠ b2) → pt i a1 b1 ≠ pt i a2 b2 := by
    intro a1 b1 a2 b2 hn1 hn2 hdiff
    apply layer_radix_ne_of_ne d r i (by omega) c0 Q hc0 hQ _ _ (hm_len a1 b1) (hm_len a2 b2)
    · rw [normSq_front2]; exact hn1
    · rw [normSq_front2]; exact hn2
    · intro heq
      simp only [List.cons.injEq] at heq
      rcases hdiff with h | h <;> exact h (by first | exact heq.1 | exact heq.2.1)
  have hne_i1 : ∀ a1 b1 a2 b2 : Int,
      a1 * a1 + b1 * b1 ≤ ((r - (i + 1) : Nat) : Int) →
      a2 * a2 + b2 * b2 ≤ ((r - (i + 1) : Nat) : Int) →
      (a1 ≠ a2 ∨ b1 ≠ b2) → pt (i + 1) a1 b1 ≠ pt (i + 1) a2 b2 := by
    intro a1 b1 a2 b2 hn1 hn2 hdiff
    apply layer_radix_ne_of_ne d r (i + 1) (by omega) c0 Q hc0 hQ _ _ (hm_len a1 b1) (hm_len a2 b2)
    · rw [normSq_front2]; exact hn1
    · rw [normSq_front2]; exact hn2
    · intro heq
      simp only [List.cons.injEq] at heq
      rcases hdiff with h | h <;> exact h (by first | exact heq.1 | exact heq.2.1)
  have hsum_step : ∀ (j : Nat) (a1 b1 a2 b2 aw bw : Int),
      a1 + a2 = 2 * aw → b1 + b2 = 2 * bw → pt j a1 b1 + pt j a2 b2 = pt (j + 1) aw bw := by
    intro j a1 b1 a2 b2 aw bw ha hb
    apply radix_layer_sum d j c0 Q _ _ _ (hm_len a1 b1) (hm_len a2 b2) (hm_len aw bw)
    apply vecAdd_center_add d c0 _ _ _ (hm_len a1 b1) (hm_len a2 b2) (hm_len aw bw)
    simp only [vecAdd, vecScale, List.map_cons, List.cons.injEq]
    refine ⟨ha, hb, ?_⟩
    clear ha hb
    induction m with
    | zero => simp [vecAdd]
    | succ k ihk =>
      simp only [List.replicate_succ, vecAdd, Int.add_zero]
      exact congrArg ((0 : Int) :: ·) ihk
  have hb00 := hs_bound s0 s1 (Or.inl ⟨rfl, rfl⟩)
  have hbp2 := hs_bound (s0 + 2) s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hbm2 := hs_bound (s0 - 2) s1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hbpp := hs_bound (s0 + 1) (s1 + 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hbpm := hs_bound (s0 + 1) (s1 - 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hbmp := hs_bound (s0 - 1) (s1 + 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hbmm := hs_bound (s0 - 1) (s1 - 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
  have hm0 := hm_bound s0 s1 (Or.inl ⟨rfl, rfl⟩)
  have hmp := hm_bound (s0 + 1) s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hmm := hm_bound (s0 - 1) s1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  exact parallelogram_double_scaling (InRuzsaHost d r c0 Q) f h_hom
    (pt i s0 s1) (pt i (s0 + 2) s1) (pt i (s0 - 2) s1)
    (pt i (s0 + 1) (s1 + 1)) (pt i (s0 + 1) (s1 - 1))
    (pt i (s0 - 1) (s1 + 1)) (pt i (s0 - 1) (s1 - 1))
    (pt (i + 1) s0 s1) (pt (i + 1) (s0 + 1) s1) (pt (i + 1) (s0 - 1) s1)
    (pt (i + 2) s0 s1)
    (hmem_i _ _ hb00) (hmem_i _ _ hbp2) (hmem_i _ _ hbm2)
    (hmem_i _ _ hbpp) (hmem_i _ _ hbpm) (hmem_i _ _ hbmp) (hmem_i _ _ hbmm)
    (hmem_i1 _ _ hm0) (hmem_i1 _ _ hmp) (hmem_i1 _ _ hmm) hmem_i2
    (hne_i _ _ _ _ hb00 hbp2 (Or.inl (by omega)))
    (hne_i _ _ _ _ hbpp hbpm (Or.inr (by omega)))
    (hne_i _ _ _ _ hb00 hbm2 (Or.inl (by omega)))
    (hne_i _ _ _ _ hbmp hbmm (Or.inr (by omega)))
    (hne_i _ _ _ _ hbp2 hbm2 (Or.inl (by omega)))
    (hne_i _ _ _ _ hbpp hbmm (Or.inl (by omega)))
    (hne_i _ _ _ _ hbpm hbmp (Or.inl (by omega)))
    (hne_i1 _ _ _ _ hmp hmm (Or.inl (by omega)))
    (hsum_step i s0 s1 (s0 + 2) s1 (s0 + 1) s1 (by omega) (by omega))
    (hsum_step i (s0 + 1) (s1 + 1) (s0 + 1) (s1 - 1) (s0 + 1) s1 (by omega) (by omega))
    (hsum_step i s0 s1 (s0 - 2) s1 (s0 - 1) s1 (by omega) (by omega))
    (hsum_step i (s0 - 1) (s1 + 1) (s0 - 1) (s1 - 1) (s0 - 1) s1 (by omega) (by omega))
    (hsum_step i (s0 + 2) s1 (s0 - 2) s1 s0 s1 (by omega) (by omega))
    (hsum_step i (s0 + 1) (s1 + 1) (s0 - 1) (s1 - 1) s0 s1 (by omega) (by omega))
    (hsum_step i (s0 + 1) (s1 - 1) (s0 - 1) (s1 + 1) s0 s1 (by omega) (by omega))
    (hsum_step (i + 1) (s0 + 1) s1 (s0 - 1) s1 s0 s1 (by omega) (by omega))

theorem int_two_pow_succ (j : Nat) :
    ((2 ^ (j + 1) : Nat) : Int) = 2 * ((2 ^ j : Nat) : Int) := by
  rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
  rfl

theorem vecAdd_replicate_zero (d : Nat) (c0 : Int) :
    vecAdd (List.replicate d c0) (List.replicate d 0) = List.replicate d c0 := by
  induction d with
  | zero => rfl
  | succ k ihk => simp only [List.replicate_succ, vecAdd, Int.add_zero, ihk]

theorem ruzsa_center_scales_all (d r : Nat) (hd : 2 ≤ d) (hr : 4 ≤ r) (c0 Q : Int)
    (hc0 : (r : Int) < c0) (hQ : ((2 ^ r : Nat) : Int) * (c0 + (r : Int)) < Q)
    (f : Int → Int)
    (h_hom : ∀ a b c, InRuzsaHost d r c0 Q a → InRuzsaHost d r c0 Q b →
      InRuzsaHost d r c0 Q c → a ≠ b → a + b = c → f a + f b = f c) :
    ∀ i : Nat, i ≤ r - 2 →
      f (radix Q (vecScale ((2 ^ i : Nat) : Int) (ruzsaCenter d c0))) =
      ((2 ^ i : Nat) : Int) * f (radix Q (ruzsaCenter d c0)) := by
  have hzero_vec : (0 :: 0 :: List.replicate (d - 2) (0 : Int)) = List.replicate d 0 := by
    cases d with
    | zero => omega
    | succ d1 =>
      cases d1 with
      | zero => omega
      | succ d2 => rfl
  have hadd0 : vecAdd (ruzsaCenter d c0) (List.replicate d 0) = ruzsaCenter d c0 :=
    vecAdd_replicate_zero d c0
  have hpt_eq : ∀ j : Nat,
      radix Q (vecScale ((2 ^ j : Nat) : Int) (vecAdd (ruzsaCenter d c0) (0 :: 0 :: List.replicate (d - 2) 0))) =
      radix Q (vecScale ((2 ^ j : Nat) : Int) (ruzsaCenter d c0)) := by
    intro j
    rw [hzero_vec, hadd0]
  have hstep : ∀ i : Nat, i + 4 ≤ r →
      f (radix Q (vecScale ((2 ^ (i + 1) : Nat) : Int) (ruzsaCenter d c0))) =
        2 * f (radix Q (vecScale ((2 ^ i : Nat) : Int) (ruzsaCenter d c0))) ∧
      f (radix Q (vecScale ((2 ^ (i + 2) : Nat) : Int) (ruzsaCenter d c0))) =
        2 * f (radix Q (vecScale ((2 ^ (i + 1) : Nat) : Int) (ruzsaCenter d c0))) := by
    intro i hi
    have hraw := ruzsa_shifted_double_step d r i hi c0 Q hc0 hQ 0 0
      (by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by omega) hd f h_hom
    dsimp only at hraw
    rw [hpt_eq (i + 1), hpt_eq i, hpt_eq (i + 2)] at hraw
    exact hraw
  have h0_eq : radix Q (vecScale ((2 ^ 0 : Nat) : Int) (ruzsaCenter d c0)) = radix Q (ruzsaCenter d c0) := by
    have hs : vecScale 1 (ruzsaCenter d c0) = ruzsaCenter d c0 := by
      unfold vecScale; simp
    change radix Q (vecScale 1 (ruzsaCenter d c0)) = radix Q (ruzsaCenter d c0)
    rw [hs]
  intro i hi
  induction i with
  | zero =>
    rw [h0_eq]
    simp
  | succ j ih =>
    by_cases hj : j + 4 ≤ r
    · have hst := hstep j hj
      have ihj := ih (by omega)
      rw [hst.1, ihj, int_two_pow_succ, Int.mul_assoc]
    · have hlast : j = r - 3 := by omega
      subst hlast
      have hst := hstep (r - 4) (by omega)
      have heq1 : r - 4 + 2 = r - 3 + 1 := by omega
      have heq2 : r - 4 + 1 = r - 3 := by omega
      rw [heq1, heq2] at hst
      have ihj := ih (by omega)
      rw [hst.2, ihj, int_two_pow_succ, Int.mul_assoc]

theorem ruzsa_axis0_scales_all (d r : Nat) (hd : 2 ≤ d) (hr : 9 ≤ r) (c0 Q : Int)
    (hc0 : (r : Int) < c0) (hQ : ((2 ^ r : Nat) : Int) * (c0 + (r : Int)) < Q)
    (f : Int → Int)
    (h_hom : ∀ a b c, InRuzsaHost d r c0 Q a → InRuzsaHost d r c0 Q b →
      InRuzsaHost d r c0 Q c → a ≠ b → a + b = c → f a + f b = f c) :
    let e0 := (1 : Int) :: 0 :: List.replicate (d - 2) 0
    ∀ i : Nat, i ≤ r - 7 →
      f (radix Q (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) e0))) =
      ((2 ^ i : Nat) : Int) * f (radix Q (vecAdd (ruzsaCenter d c0) e0)) := by
  intro e0
  have hstep : ∀ i : Nat, i + 9 ≤ r →
      f (radix Q (vecScale ((2 ^ (i + 1) : Nat) : Int) (vecAdd (ruzsaCenter d c0) e0))) =
        2 * f (radix Q (vecScale ((2 ^ i : Nat) : Int) (vecAdd (ruzsaCenter d c0) e0))) ∧
      f (radix Q (vecScale ((2 ^ (i + 2) : Nat) : Int) (vecAdd (ruzsaCenter d c0) e0))) =
        2 * f (radix Q (vecScale ((2 ^ (i + 1) : Nat) : Int) (vecAdd (ruzsaCenter d c0) e0))) := by
    intro i hi
    exact ruzsa_shifted_double_step d r i (by omega) c0 Q hc0 hQ 1 0
      (by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by omega) hd f h_hom
  have h0_eq : radix Q (vecScale ((2 ^ 0 : Nat) : Int) (vecAdd (ruzsaCenter d c0) e0)) =
      radix Q (vecAdd (ruzsaCenter d c0) e0) := by
    have hs : vecScale 1 (vecAdd (ruzsaCenter d c0) e0) = vecAdd (ruzsaCenter d c0) e0 := by
      unfold vecScale; simp
    change radix Q (vecScale 1 (vecAdd (ruzsaCenter d c0) e0)) = radix Q (vecAdd (ruzsaCenter d c0) e0)
    rw [hs]
  intro i hi
  induction i with
  | zero =>
    rw [h0_eq]
    simp
  | succ j ih =>
    by_cases hj : j + 9 ≤ r
    · have hst := hstep j hj
      have ihj := ih (by omega)
      rw [hst.1, ihj, int_two_pow_succ, Int.mul_assoc]
    · have hlast : j = r - 8 := by omega
      subst hlast
      have hst := hstep (r - 9) (by omega)
      have heq1 : r - 9 + 2 = r - 8 + 1 := by omega
      have heq2 : r - 9 + 1 = r - 8 := by omega
      rw [heq1, heq2] at hst
      have ihj := ih (by omega)
      rw [hst.2, ihj, int_two_pow_succ, Int.mul_assoc]

/-! ### Section 4: Core-Depth Lower Bound from Dyadic Chain -/

def maxAbsNat (vals : List Int) : Nat :=
  vals.foldl (fun acc v => max acc v.natAbs) 0

theorem natAbs_le_foldl (vals : List Int) (init : Nat) :
    init ≤ vals.foldl (fun acc v => max acc v.natAbs) init ∧
    ∀ v ∈ vals, v.natAbs ≤ vals.foldl (fun acc v => max acc v.natAbs) init := by
  induction vals generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hrest := ih (max init x.natAbs)
    constructor
    · have hle : init ≤ max init x.natAbs := Nat.le_max_left _ _
      exact Nat.le_trans hle hrest.1
    · intro v hv
      rcases hv with rfl | htail
      · exact Nat.le_trans (Nat.le_max_right _ _) hrest.1
      · exact hrest.2 v htail

theorem core_depth_barrier_of_dyadic_chain (vals : List Int) (L : Nat) (a : Int)
    (_ha : a ≠ 0) (h0 : (0 : Int) ∈ vals)
    (hchain : ∀ i : Nat, i ≤ L → ((2 ^ i : Nat) : Int) * a ∈ vals) :
    ∀ depth : Nat, depth < L →
      0 ∈ vals.filter (fun v => decide (v.natAbs * 2 ^ depth ≤ maxAbsNat vals)) ∧
      a ∈ vals.filter (fun v => decide (v.natAbs * 2 ^ depth ≤ maxAbsNat vals)) := by
  intro depth hlt
  have htop := hchain L (Nat.le_refl L)
  have hle_max : (((2 ^ L : Nat) : Int) * a).natAbs ≤ maxAbsNat vals :=
    (natAbs_le_foldl vals 0).2 _ htop
  have hnat_mul : (((2 ^ L : Nat) : Int) * a).natAbs = 2 ^ L * a.natAbs := by
    rw [Int.natAbs_mul]
    simp
  rw [hnat_mul] at hle_max
  have hpow : 2 ^ depth ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
  have ha_le : a.natAbs * 2 ^ depth ≤ maxAbsNat vals := by
    have h1 : 2 ^ depth * a.natAbs ≤ 2 ^ L * a.natAbs := Nat.mul_le_mul_right a.natAbs hpow
    rw [Nat.mul_comm] at h1
    omega
  have ha0 : a ∈ vals := by
    have h0' := hchain 0 (Nat.zero_le L)
    simpa using h0'
  constructor
  · apply List.mem_filter.mpr
    refine ⟨h0, ?_⟩
    simp
  · apply List.mem_filter.mpr
    refine ⟨ha0, ?_⟩
    simp [ha_le]

/-! ### Section 5: Greedy Separator-Palette Bound (Fuel-Indexed Structural Recursion) -/

def greedyIndepFuel : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, P, x :: xs =>
    x :: greedyIndepFuel fuel P (xs.filter (fun y => !(P.contains (x + y))))

theorem nodup_subset_length_le :
    ∀ (A P : List Int), A.Nodup → (∀ z ∈ A, z ∈ P) → A.length ≤ P.length := by
  intro A
  induction A with
  | nil => intro P _ _; simp
  | cons a as ih =>
    intro P hnd hsub
    rw [List.nodup_cons] at hnd
    have haP : a ∈ P := hsub a (by simp)
    have hpos : 0 < P.length := List.length_pos_of_mem haP
    have hsub_erase : ∀ z ∈ as, z ∈ P.erase a := by
      intro z hz
      have hne : z ≠ a := fun h => hnd.1 (h ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (by simp [hz]))
    have hlen_tail : as.length ≤ (P.erase a).length := ih (P.erase a) hnd.2 hsub_erase
    have hlen_erase : (P.erase a).length = P.length - 1 := List.length_erase_of_mem haP
    simp only [List.length_cons]
    omega

theorem length_filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun y => !p y)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases h : p x <;> simp <;> omega

theorem nodup_filter_list {α : Type} (p : α → Bool) (xs : List α) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2

theorem nodup_map_add (x : Int) (xs : List Int) (h : xs.Nodup) :
    (xs.map (fun y => x + y)).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons]
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
    have hab : b = a := by omega
    exact h.1 (hab ▸ hb)

theorem greedyIndepFuel_len_bound :
    ∀ (fuel : Nat) (P xs : List Int), xs.length ≤ fuel → xs.Nodup →
      xs.length ≤ (greedyIndepFuel fuel P xs).length * (P.length + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro P xs hlen _
    cases xs with
    | nil => simp [greedyIndepFuel]
    | cons _ _ => simp at hlen
  | succ f ih =>
    intro P xs hlen hnd
    cases xs with
    | nil => simp [greedyIndepFuel]
    | cons x rest =>
      simp only [List.length_cons] at hlen
      rw [List.nodup_cons] at hnd
      let qfn : Int → Bool := fun y => P.contains (x + y)
      let dropped := rest.filter qfn
      let kept := rest.filter (fun y => !qfn y)
      have hpart : dropped.length + kept.length = rest.length := length_filter_partition qfn rest
      have hnd_drop : dropped.Nodup := nodup_filter_list qfn rest hnd.2
      have hnd_map : (dropped.map (fun y => x + y)).Nodup := nodup_map_add x dropped hnd_drop
      have hsub_P : ∀ z ∈ dropped.map (fun y => x + y), z ∈ P := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        exact List.contains_iff_mem.mp (List.mem_filter.mp hy).2
      have hdrop_le : dropped.length ≤ P.length := by
        have hle := nodup_subset_length_le _ P hnd_map hsub_P
        simpa using hle
      have hkept_len : kept.length ≤ rest.length := List.length_filter_le _ _
      have hnd_kept : kept.Nodup := nodup_filter_list (fun y => !qfn y) rest hnd.2
      have hrec : kept.length ≤ (greedyIndepFuel f P kept).length * (P.length + 1) :=
        ih P kept (by omega) hnd_kept
      have hmul : ((greedyIndepFuel f P kept).length + 1) * (P.length + 1) =
          (greedyIndepFuel f P kept).length * (P.length + 1) + (P.length + 1) :=
        Nat.succ_mul _ _
      simp only [greedyIndepFuel, List.length_cons]
      have hkeq : (rest.filter (fun y => !P.contains (x + y))) = kept := rfl
      rw [hkeq]
      omega

theorem greedyIndepFuel_mem :
    ∀ (fuel : Nat) (P xs : List Int) (z : Int),
      z ∈ greedyIndepFuel fuel P xs → z ∈ xs := by
  intro fuel
  induction fuel with
  | zero => intro P xs z hz; simp [greedyIndepFuel] at hz
  | succ f ih =>
    intro P xs z hz
    cases xs with
    | nil => simp [greedyIndepFuel] at hz
    | cons x rest =>
      simp only [greedyIndepFuel, List.mem_cons] at hz
      rcases hz with rfl | htail
      · simp
      · have hk := ih P (rest.filter (fun y => !(P.contains (x + y)))) z htail
        exact List.mem_cons_of_mem x (List.mem_filter.mp hk).1

theorem greedyIndepFuel_nodup :
    ∀ (fuel : Nat) (P xs : List Int), xs.Nodup → (greedyIndepFuel fuel P xs).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro P xs _; simp [greedyIndepFuel]
  | succ f ih =>
    intro P xs hnd
    cases xs with
    | nil => simp [greedyIndepFuel]
    | cons x rest =>
      rw [List.nodup_cons] at hnd
      simp only [greedyIndepFuel]
      rw [List.nodup_cons]
      refine ⟨?_, ih P _ (nodup_filter_list _ rest hnd.2)⟩
      intro hx
      have hmem := greedyIndepFuel_mem f P (rest.filter (fun y => !(P.contains (x + y)))) x hx
      exact hnd.1 (List.mem_filter.mp hmem).1

theorem greedyIndepFuel_avoids_palette :
    ∀ (fuel : Nat) (P xs : List Int),
      ∀ u ∈ greedyIndepFuel fuel P xs, ∀ v ∈ greedyIndepFuel fuel P xs, u ≠ v → (u + v) ∉ P := by
  intro fuel
  induction fuel with
  | zero => intro P xs u hu; simp [greedyIndepFuel] at hu
  | succ f ih =>
    intro P xs u hu v hv hne
    cases xs with
    | nil => simp [greedyIndepFuel] at hu
    | cons x rest =>
      simp only [greedyIndepFuel, List.mem_cons] at hu hv
      rcases hu with rfl | hu_tail <;> rcases hv with rfl | hv_tail
      · exact absurd rfl hne
      · have hv_fil := greedyIndepFuel_mem f P _ v hv_tail
        have hnb := (List.mem_filter.mp hv_fil).2
        intro hmem
        simp at hnb
        exact hnb hmem
      · have hu_fil := greedyIndepFuel_mem f P _ u hu_tail
        have hnb := (List.mem_filter.mp hu_fil).2
        intro hmem
        rw [Int.add_comm] at hmem
        simp at hnb
        exact hnb hmem
      · exact ih P _ u hu_tail v hv_tail hne

theorem separator_palette_greedy_bound (A P I : List Int) (k : Nat)
    (hnd : I.Nodup)
    (h_sep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → (u + v) ∈ A → (u + v) ∈ P)
    (h_cap : ∀ B : List Int, (∀ z ∈ B, z ∈ I) → B.Nodup →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u + v) ∉ A) → B.length ≤ k) :
    I.length ≤ k * (P.length + 1) := by
  let B := greedyIndepFuel I.length P I
  have hB_sub : ∀ z ∈ B, z ∈ I := greedyIndepFuel_mem I.length P I
  have hB_nd : B.Nodup := greedyIndepFuel_nodup I.length P I hnd
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u + v) ∉ A := by
    intro u hu v hv hne hA
    have hP := h_sep u (hB_sub u hu) v (hB_sub v hv) hne hA
    exact greedyIndepFuel_avoids_palette I.length P I u hu v hv hne hP
  have hk : B.length ≤ k := h_cap B hB_sub hB_nd hB_indep
  have hlen : I.length ≤ B.length * (P.length + 1) :=
    greedyIndepFuel_len_bound I.length P I (Nat.le_refl _) hnd
  exact Nat.le_trans hlen (Nat.mul_le_mul_right (P.length + 1) hk)

#print axioms parallelogram_double_scaling
#print axioms ruzsa_center_scales_all
#print axioms ruzsa_axis0_scales_all
#print axioms core_depth_barrier_of_dyadic_chain
#print axioms separator_palette_greedy_bound

end Erdos787RelationCalibration
