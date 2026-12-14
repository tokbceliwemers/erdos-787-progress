import Erdos787Analytic.Sub276Km5
import Erdos787Analytic.Sub270Km44

/-!
# Sub261 (KM §6 assignment): boxes, local density, Freiman-2 preservation,
good increments and spread configurations (first self-contained §6 block)

Scratch only: `C:\Temp\opencode\sub261_km6.lean` (+ report
`C:\Temp\opencode\sub261_km6.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub261_km6.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §6
"FINDING A 3-PROGRESSION IN $A \subseteq [N]$ -- AN OVERVIEW"
(Thm 6.1 = `many-3-progs`; Def 6.3 = `spreadness` (good increments/spread);
Prop 6.4 = `pass-to-spread`; Lem 6.5 = `progressions-in-spread-sets`;
Lem 6.6 = `progressions-in-spread-sets-specific`; Lem 6.7 = `svr`).
This file formalizes the §6 *framework layer* completely:

* boxes $P=\prod_{i=1}^r[N_i]\subseteq\Z^r$ (`box261`, `card_box261`),
  density relative to a container (`density261`), local density on a
  sub-box (`localDensity261`) and the partition-averaging lemma
  (`exists_localDensity_ge261`: some member of a finite partition of
  the container has local density at least the global density --
  the pure pigeonhole used in §6.1/§8 to pass to a sub-box/subcube);
* midpoint-triple counts on $\Z^r$ (`midCount261`) and Freiman
  $2$-homomorphisms (`Freiman2Hom261`, KM Def 7.11 specialized to
  order 2, as used in KM Def 6.3(1)): injectivity on the set,
  restriction and composition closure, and the paper's key
  observation after Def 6.3 that passing to a Freiman $2$-image
  does not increase the number of solutions of $x+y=2z$
  (`midCount_image_le261`);
* **KM Definition 6.3** (`IsGoodIncrement261`, `IsSpread261`):
  $(A',\phi)$ is a $(1+\eps)$-good increment of $A\subseteq P$ with
  parameters $(c,K,\eps)$ when (1) $\phi$ is a Freiman $2$-homomorphism,
  (2) $|A'|/|P'|\ge(1+\eps)|A|/|P|$, (3) $r'\le r+Kd^c$, and
  (4) $\lg|A'|\ge\lg|A|-Kd^c-Kr^c$; $A$ is $(1+\eps)$-spread if it has
  no good increment. Consequences: a good increment does not increase
  the triple count (`goodIncrement_midCount_le261`);
* the quantitative core of KM Prop 6.4's greedy iteration
  (`density_iter261`, `dim_iter261`, `logsize_iter261`,
  `log_steps_bound261`): after $n$ increments the density is
  multiplied by $\ge(1+\eps)^n$, the dimension grows by $\le nKd^c$,
  the $\log_2$-size drops by $\le n(Kd^c+Kr^c)$, and $n$ itself is
  bounded by $(d\ln2)/\ln(1+\eps)$ since densities are $\le1$.

Not formalized here (see report for the full remaining map):
the greedy *existence* of a spread configuration (Prop 6.4, chain
construction), Lemmas 6.5/6.6 (proved in §8 via nice configurations,
Prop 8.9 embedding, Lem 8.4 `svr-local`), and Thm 6.1 itself.
Nothing here proves or discharges `KMInput230` (Sub230).
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub281Km6

/-! ## §1. Boxes in $\Z^r$, densities, and local densities

Paper §6: containers are $P=\prod_{i=1}^r[N_i]\subseteq\Z^r$ with
$[N_i]=\{1,\dots,N_i\}$; density is $\mu=|A|/|P|\ge2^{-d}$. -/

/-- **Box** $P=\prod_i[N_i]\subseteq\Z^r$ (KM §6 container), as
`Fintype.piFinset` of intervals $[1,N_i]$ in $\Z$. -/
def box261 {r : ℕ} (N : Fin r → ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (1 : ℤ) (N i : ℤ))

theorem mem_box261 {r : ℕ} (N : Fin r → ℕ) (x : Fin r → ℤ) :
    x ∈ box261 N ↔ ∀ i, (1 : ℤ) ≤ x i ∧ x i ≤ (N i : ℤ) := by
  unfold box261
  simp [Fintype.mem_piFinset, Finset.mem_Icc]

theorem card_box261 {r : ℕ} (N : Fin r → ℕ) :
    (box261 N).card = ∏ i, N i := by
  unfold box261
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.card_Icc]
  simp

theorem box261_nonempty261 {r : ℕ} {N : Fin r → ℕ} :
    (box261 N).Nonempty ↔ ∀ i, 0 < N i := by
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := h
    rw [mem_box261] at hx
    have hxi := hx i
    have : (1 : ℤ) ≤ (N i : ℤ) := le_trans hxi.1 hxi.2
    exact_mod_cast this
  · intro hN
    refine ⟨fun _ => 1, ?_⟩
    rw [mem_box261]
    intro i
    constructor
    · exact le_rfl
    · have h := hN i
      omega

/-- **Density in a container**: $\mu=|A|/|P|$ (KM §6). -/
noncomputable def density261 {r : ℕ} (A P : Finset (Fin r → ℤ)) : ℝ :=
  (A.card : ℝ) / (P.card : ℝ)

theorem density261_nonneg {r : ℕ} (A P : Finset (Fin r → ℤ)) :
    0 ≤ density261 A P := by
  unfold density261
  positivity

theorem density261_le_one {r : ℕ} {A P : Finset (Fin r → ℤ)} (hAP : A ⊆ P) :
    density261 A P ≤ 1 := by
  by_cases hP : P.Nonempty
  · unfold density261
    rw [div_le_one (by exact_mod_cast Finset.card_pos.mpr hP)]
    exact_mod_cast Finset.card_le_card hAP
  · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    have hAempty : A = ∅ := Finset.subset_empty.mp (hPempty ▸ hAP)
    simp [density261, hAempty, hPempty]

theorem density261_mono_A {r : ℕ} {A A' P : Finset (Fin r → ℤ)}
    (h : A ⊆ A') : density261 A P ≤ density261 A' P := by
  by_cases hP : P.Nonempty
  · unfold density261
    gcongr
  · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    simp [density261, hPempty]

/-- **Local density** of $A$ on a sub-container $B$: $|A\cap B|/|B|$. -/
noncomputable def localDensity261 {r : ℕ} (A B : Finset (Fin r → ℤ)) : ℝ :=
  density261 (A ∩ B) B

theorem localDensity261_le_one {r : ℕ} (A B : Finset (Fin r → ℤ)) :
    localDensity261 A B ≤ 1 :=
  density261_le_one Finset.inter_subset_right

/-- Uniform expectation over a finite sub-box $B\subseteq\Z^r$
(companion of Sub270's `expectReal259`). -/
noncomputable def localExpect261 {r : ℕ} (B : Finset (Fin r → ℤ))
    (f : (Fin r → ℤ) → ℝ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ x ∈ B, f x

theorem localDensity_eq_localExpect261 {r : ℕ} (A B : Finset (Fin r → ℤ)) :
    localDensity261 A B
      = localExpect261 B (fun x => if x ∈ A then (1 : ℝ) else 0) := by
  have hfilter : B.filter (fun x => x ∈ A) = A ∩ B := by
    ext x
    simp [Finset.mem_filter, Finset.mem_inter, and_comm]
  unfold localDensity261 density261 localExpect261
  rw [div_eq_inv_mul, Finset.sum_boole, hfilter]

/-- **Partition averaging (local-to-global for densities)**: if the
sub-boxes $B_i$ ($i\in s$) are pairwise disjoint, lie in $P$, and
cover $P$, then some $B_i$ has local density of $A$ at least the
global density $|A|/|P|$. Pure pigeonhole: this is the step used in
KM §6.1 ("one of the densities $\mu_i'$ is at least as large as
$\mu'$" for $[N]=I_1\cup I_2\cup I_3$) and in §8.3 to pass to a
subcube retaining density up to $(1-O(\eps))$. -/
theorem exists_localDensity_ge261 {r : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (B : ι → Finset (Fin r → ℤ)) (A P : Finset (Fin r → ℤ))
    (hAP : A ⊆ P)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hsub : ∀ i ∈ s, B i ⊆ P)
    (hunion : P ⊆ s.biUnion B)
    (hBpos : ∀ i ∈ s, 0 < (B i).card) :
    ∃ i ∈ s, density261 A P ≤ localDensity261 A (B i) := by
  classical
  have hdisj' : (s : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    exact hdisj i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij
  have hPunion : s.biUnion B = P := by
    apply Finset.Subset.antisymm _ hunion
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi hxi
  have hsumB : ∑ i ∈ s, (B i).card = P.card := by
    rw [← hPunion, Finset.card_biUnion hdisj']
  have hAunion : s.biUnion (fun i => A ∩ B i) = A := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxi).1
    · intro x hxA
      have hxP : x ∈ P := hAP hxA
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hunion hxP)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hxA, hxi⟩⟩
  have hdisjA : (s : Set ι).PairwiseDisjoint (fun i => A ∩ B i) := by
    intro i hi j hj hij
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hdisj' hi hj hij)
  have hsumA : ∑ i ∈ s, (A ∩ B i).card = A.card := by
    rw [← Finset.card_biUnion hdisjA, hAunion]
  -- The container is nonempty (some $B_i$ is).
  obtain ⟨i0, hi0⟩ := hs
  have hPpos : 0 < (P.card : ℝ) := by
    have h1 : 0 < (B i0).card := hBpos i0 hi0
    have h2 : (B i0).card ≤ P.card := Finset.card_le_card (hsub i0 hi0)
    exact_mod_cast lt_of_lt_of_le h1 h2
  by_contra hcon
  push Not at hcon
  -- Each local density is $< \mu$, i.e. $|A\cap B_i| < \mu |B_i|$.
  have hterm : ∀ i ∈ s, ((A ∩ B i).card : ℝ)
      < density261 A P * ((B i).card : ℝ) := by
    intro i hi
    have hlt := hcon i hi
    have hpos : (0 : ℝ) < ((B i).card : ℝ) := by exact_mod_cast hBpos i hi
    unfold localDensity261 density261 at hlt
    exact (div_lt_iff₀ hpos).mp hlt
  have hsumlt : (∑ i ∈ s, ((A ∩ B i).card : ℝ))
      < ∑ i ∈ s, density261 A P * ((B i).card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨i0, hi0⟩ hterm
  have hsumA' : (∑ i ∈ s, ((A ∩ B i).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast hsumA
  have hsumB' : (∑ i ∈ s, density261 A P * ((B i).card : ℝ))
      = (density261 A P) * (P.card : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    exact_mod_cast hsumB
  have hμP : density261 A P * (P.card : ℝ) = (A.card : ℝ) := by
    unfold density261
    rw [div_mul_cancel₀]
    exact ne_of_gt hPpos
  rw [hsumA', hsumB', hμP] at hsumlt
  exact lt_irrefl _ hsumlt

/-! ## §2. Midpoint triples and Freiman $2$-homomorphisms

Paper §6/§7.5: a triple $(x,y,z)$ is a $3$-progression iff
$x+y=2z$; a map $\phi$ is a Freiman homomorphism of order $2$ if
$\phi(x)+\phi(y)=\phi(u)+\phi(v)$ implies $x+y=u+v$ on the set. -/

/-- The set of midpoint triples $\{(x,y,z)\in A^3 : x+y=z+z\}$. -/
def midTripleSet261 {r : ℕ} (A : Finset (Fin r → ℤ)) :
    Finset ((Fin r → ℤ) × (Fin r → ℤ) × (Fin r → ℤ)) :=
  (A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)

/-- **Number of solutions of $x+y=2z$ in $A$** (KM §6 count). -/
def midCount261 {r : ℕ} (A : Finset (Fin r → ℤ)) : ℕ :=
  (midTripleSet261 A).card

theorem midCount261_mono {r : ℕ} {A' A : Finset (Fin r → ℤ)} (h : A' ⊆ A) :
    midCount261 A' ≤ midCount261 A := by
  unfold midCount261 midTripleSet261
  apply Finset.card_le_card
  intro t ht
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht ⊢
  obtain ⟨⟨h1, h2, h3⟩, hsum⟩ := ht
  exact ⟨⟨h h1, h h2, h h3⟩, hsum⟩

/-- **Freiman $2$-homomorphism** on $A$ (KM Def 7.11 at $t=2$, the
notion used in KM Def 6.3(1)): $\phi(x)+\phi(y)=\phi(u)+\phi(v)$
(with $x,y,u,v\in A$) implies $x+y=u+v$. -/
def Freiman2Hom261 {r r' : ℕ} (A : Finset (Fin r → ℤ))
    (φ : (Fin r → ℤ) → (Fin r' → ℤ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
    φ x + φ y = φ u + φ v → x + y = u + v

theorem Freiman2Hom261.restrict261 {r r' : ℕ} {A A' : Finset (Fin r → ℤ)}
    {φ : (Fin r → ℤ) → (Fin r' → ℤ)} (hφ : Freiman2Hom261 A φ) (hA' : A' ⊆ A) :
    Freiman2Hom261 A' φ :=
  fun x hx y hy u hu v hv h =>
    hφ x (hA' hx) y (hA' hy) u (hA' hu) v (hA' hv) h

/-- A Freiman $2$-homomorphism is injective on the set (paper §7.5:
"any Freiman homomorphism must at least be an injection"). -/
theorem Freiman2Hom261.injOn261 {r r' : ℕ} {A : Finset (Fin r → ℤ)}
    {φ : (Fin r → ℤ) → (Fin r' → ℤ)} (hφ : Freiman2Hom261 A φ) :
    ∀ x ∈ A, ∀ y ∈ A, φ x = φ y → x = y := by
  intro x hx y hy hxy
  have hsum : x + x = y + y := hφ x hx x hx y hy y hy (by rw [hxy])
  funext i
  have hi := congrFun hsum i
  simp only [Pi.add_apply] at hi
  linarith

/-- Freiman $2$-homomorphisms compose (used in KM Prop 6.4:
$\phi:=\phi_n\circ\cdots\circ\phi_1$ is again a $2$-homomorphism). -/
theorem Freiman2Hom261.comp261 {r r' r'' : ℕ} {A : Finset (Fin r → ℤ)}
    {φ : (Fin r → ℤ) → (Fin r' → ℤ)} {ψ : (Fin r' → ℤ) → (Fin r'' → ℤ)}
    (hφ : Freiman2Hom261 A φ) (hψ : Freiman2Hom261 (A.image φ) ψ) :
    Freiman2Hom261 A (ψ ∘ φ) := by
  intro x hx y hy u hu v hv h
  have himg : ∀ w ∈ A, φ w ∈ A.image φ := fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩
  have h1 : φ x + φ y = φ u + φ v :=
    hψ (φ x) (himg x hx) (φ y) (himg y hy) (φ u) (himg u hu) (φ v) (himg v hv) h
  exact hφ x hx y hy u hu v hv h1

/-- **KM §6 observation after Def 6.3**: passing to a Freiman
$2$-image does not increase the number of solutions of $x+y=2z$:
$\#\{(x,y,z)\in\phi(A)^3 : x+y=2z\}\le\#\{(x,y,z)\in A^3:x+y=2z\}$.
Proof: every triple in the image lifts (choose preimages) to a
triple in $A$, by the homomorphism property at $(x,y,z,z)$. -/
theorem midCount_image_le261 {r r' : ℕ} {A : Finset (Fin r → ℤ)}
    {φ : (Fin r → ℤ) → (Fin r' → ℤ)} (hφ : Freiman2Hom261 A φ) :
    midCount261 (A.image φ) ≤ midCount261 A := by
  unfold midCount261 midTripleSet261
  have hsub : (((A.image φ) ×ˢ (A.image φ) ×ˢ (A.image φ)).filter
        (fun t => t.1 + t.2.1 = t.2.2 + t.2.2))
      ⊆ (((A ×ˢ A ×ˢ A).filter
        (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).image
        (fun t => (φ t.1, φ t.2.1, φ t.2.2))) := by
    intro t ht
    obtain ⟨x, y, z⟩ := t
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    obtain ⟨⟨hx, hy, hz⟩, hsum⟩ := ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨(a, b, c), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    refine ⟨⟨ha, hb, hc⟩, hφ a ha b hb c hc c hc hsum⟩
  calc (((A.image φ) ×ˢ (A.image φ) ×ˢ (A.image φ)).filter
          (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card
      ≤ (((A ×ˢ A ×ˢ A).filter
          (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).image
          (fun t => (φ t.1, φ t.2.1, φ t.2.2))).card :=
        Finset.card_le_card hsub
    _ ≤ ((A ×ˢ A ×ˢ A).filter
          (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card :=
        Finset.card_image_le

/-! ## §3. KM Definition 6.3: good increments and spread configurations

Paper (verbatim in report): fix constants $c,K\in\N$; $A\subseteq P
=\prod_i[N_i]\subseteq\Z^r$ of density $\ge2^{-d}$ ($d\ge1$);
$A'\subseteq A$, $\phi:A'\to P'=\prod_i[N_i']\subseteq\Z^{r'}$ an
injection. $(A',\phi)$ is a $(1+\eps)$-good increment if
(1) $\phi$ is a Freiman $2$-homomorphism,
(2) $|A'|/|P'|\ge(1+\eps)|A|/|P|$,
(3) $r'\le r+Kd^c$, (4) $\lg|A'|\ge\lg|A|-Kd^c-Kr^c$.
$A$ is $(1+\eps)$-spread (relative to $P$) if it has no good
increment. Here $\phi$ is extended to a total function
$\Z^r\to\Z^{r'}$ (only its values on $A'$ enter), and (3) is stated
over $\R$ since $d$ is real. -/

/-- **KM Definition 6.3 (good increment)**: $(A',\phi)$ is a
$(1+\eps)$-good increment of the configuration $A\subseteq\prod_i[N_i]$
with parameters $(c,K,\eps)$ and density parameter $d$, in the
paper's four conditions. -/
def IsGoodIncrement261 {r r' : ℕ} (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
    (Ns' : Fin r' → ℕ) (A' : Finset (Fin r → ℤ))
    (φ : (Fin r → ℤ) → (Fin r' → ℤ)) (ε : ℝ) (K c : ℕ) (d : ℝ) : Prop :=
  A' ⊆ A
    ∧ (∀ a ∈ A', φ a ∈ box261 Ns')
    ∧ Freiman2Hom261 A' φ
    ∧ (1 + ε) * density261 A (box261 Ns)
        ≤ (A'.card : ℝ) / ((box261 Ns').card : ℝ)
    ∧ (r' : ℝ) ≤ (r : ℝ) + (K : ℝ) * d ^ c
    ∧ Real.logb 2 (A.card : ℝ) - ((K : ℝ) * d ^ c + (K : ℝ) * (r : ℝ) ^ c)
        ≤ Real.logb 2 (A'.card : ℝ)

/-- **KM Definition 6.3 (spread)**: $A\subseteq P$ is
$(1+\eps)$-spread relative to $P$ (parameters $c,K$, density
parameter $d$) if it has no $(1+\eps)$-good increment. -/
def IsSpread261 {r : ℕ} (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
    (ε : ℝ) (K c : ℕ) (d : ℝ) : Prop :=
  ∀ {r' : ℕ} (Ns' : Fin r' → ℕ) (A' : Finset (Fin r → ℤ))
    (φ : (Fin r → ℤ) → (Fin r' → ℤ)),
    ¬ IsGoodIncrement261 Ns A Ns' A' φ ε K c d

/-- A good increment does not increase the midpoint-triple count
(paper after Def 6.3, combining restriction monotonicity with
`midCount_image_le261`). -/
theorem goodIncrement_midCount_le261 {r r' : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r → ℤ)}
    {φ : (Fin r → ℤ) → (Fin r' → ℤ)} {ε : ℝ} {K c : ℕ} {d : ℝ}
    (h : IsGoodIncrement261 Ns A Ns' A' φ ε K c d) :
    midCount261 (A'.image φ) ≤ midCount261 A :=
  le_trans (midCount_image_le261 h.2.2.1) (midCount261_mono h.1)

/-! ## §4. Quantitative core of Prop 6.4 (greedy iteration bounds)

Paper Prop 6.4 proof: iterate good increments; the density at step
$i$ is $\ge(1+\eps)^i2^{-d}$, hence the algorithm stops within
$n\le d/\eps$ steps; $r_n\le1+nK(d^c+1)$ and
$\lg|A_n|\ge\lg|A|-n\cdot O(d^c+r^c)$. The chain/spread existence
itself is not formalized here (see report); the three iteration
bounds and the step bound are. -/

/-- Density multiplies by $\ge(1+\eps)$ at each greedy step. -/
theorem density_iter261 {μ : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (h : ∀ i, (1 + ε) * μ i ≤ μ (i + 1)) (n : ℕ) :
    (1 + ε) ^ n * μ 0 ≤ μ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (1 + ε) ^ (n + 1) * μ 0 = (1 + ε) * ((1 + ε) ^ n * μ 0) := by ring
      _ ≤ (1 + ε) * μ n := mul_le_mul_of_nonneg_left ih hε
      _ ≤ μ (n + 1) := h n

/-- Dimension grows by $\le Kd^c$ per greedy step (condition (3)). -/
theorem dim_iter261 {rseq : ℕ → ℕ} {K c : ℕ} {d : ℝ}
    (h : ∀ i, (rseq (i + 1) : ℝ) ≤ (rseq i : ℝ) + (K : ℝ) * d ^ c) (n : ℕ) :
    (rseq n : ℝ) ≤ (rseq 0 : ℝ) + (n : ℝ) * ((K : ℝ) * d ^ c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := h n
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hstep, ih]

/-- $\log_2$-size drops by $\le L$ per greedy step (condition (4)
with the uniform per-step loss $L=Kd^c+Kr^c$ bounded along the
iteration, as in Prop 6.4). -/
theorem logsize_iter261 {s : ℕ → ℝ} {L : ℝ}
    (h : ∀ i, s i - L ≤ s (i + 1)) (n : ℕ) :
    s 0 - (n : ℝ) * L ≤ s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := h n
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hstep, ih]

/-- **Step bound** (Prop 6.4: the greedy algorithm stops quickly):
if $\mu_0\ge2^{-d}$ and $\mu_0(1+\eps)^n\le1$ (densities are $\le1$),
then $n\ln(1+\eps)\le d\ln2$. The paper's $n\le d/\eps$ follows
since $\ln(1+\eps)\ge\eps\ln2/2$ for $0<\eps\le1$ (not needed here). -/
theorem log_steps_bound261 {ε d a : ℝ} {n : ℕ} (hε : 0 < ε)
    (ha : (2 : ℝ) ^ (-d) ≤ a) (hle : a * (1 + ε) ^ n ≤ 1) :
    (n : ℝ) * Real.log (1 + ε) ≤ d * Real.log 2 := by
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ d :=
    Real.rpow_pos_of_pos (by norm_num) d
  have hkey : ((2 : ℝ) ^ d) * ((2 : ℝ) ^ (-d)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hle2 : (1 + ε) ^ n ≤ (2 : ℝ) ^ d := by
    have h1 : ((2 : ℝ) ^ (-d)) * (1 + ε) ^ n ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right ha (pow_nonneg h1ε.le n)) hle
    calc (1 + ε) ^ n = ((2 : ℝ) ^ d) * (((2 : ℝ) ^ (-d)) * (1 + ε) ^ n) := by
            rw [← mul_assoc, hkey, one_mul]
      _ ≤ ((2 : ℝ) ^ d) * 1 :=
          mul_le_mul_of_nonneg_left h1 h2pow.le
      _ = (2 : ℝ) ^ d := mul_one _
  have hlog := Real.log_le_log (pow_pos h1ε n) hle2
  rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  exact hlog

end Erdos787Analytic.Sub281Km6

#print axioms Erdos787Analytic.Sub281Km6.card_box261
#print axioms Erdos787Analytic.Sub281Km6.density261_le_one
#print axioms Erdos787Analytic.Sub281Km6.exists_localDensity_ge261
#print axioms Erdos787Analytic.Sub281Km6.midCount261_mono
#print axioms Erdos787Analytic.Sub281Km6.Freiman2Hom261.injOn261
#print axioms Erdos787Analytic.Sub281Km6.Freiman2Hom261.comp261
#print axioms Erdos787Analytic.Sub281Km6.midCount_image_le261
#print axioms Erdos787Analytic.Sub281Km6.goodIncrement_midCount_le261
#print axioms Erdos787Analytic.Sub281Km6.density_iter261
#print axioms Erdos787Analytic.Sub281Km6.dim_iter261
#print axioms Erdos787Analytic.Sub281Km6.logsize_iter261
#print axioms Erdos787Analytic.Sub281Km6.log_steps_bound261
