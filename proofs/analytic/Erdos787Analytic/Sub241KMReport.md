# Sub241 — Kelley–Meka (arXiv:2302.05537) formalization assessment

Scratch only: `C:\Temp\opencode\sub241_kmformal.lean` (724 lines, compiles, no `sorry`)
+ this report. No edits to `proofs/`, `verify_all.py`, `README`. Paper text fetched
via arXiv HTML v6 (`https://arxiv.org/html/2302.05537v6`, §§2,4,5,6,7,8,C,D read in full).

**Verification.** `lake env lean C:\Temp\opencode\sub241_kmformal.lean` from
`proofs\analytic` succeeds (first-try oleans for Sub229/Sub230/Sub196/BernsteinChang all
present). `#print axioms` for every theorem below: only `propext, Classical.choice,
Quot.sound` — no `sorryAx`.

---

## 1. KM lemma chain for Thm 1.2 / 6.1 (supersaturation)

Paper form (Thm 1.2 = Thm 6.1): `A ⊆ [N]`, `|A| ≥ 2^{-d}N` ⇒
`#{(x,y,z) ∈ A³ : x+y=2z} ≥ 2^{-O(d¹²)}·N²`. No numeric constant anywhere (Sub229).
Downstream form used here (`KMInput241 C`, §3 of skeleton):
`|T|²·exp(−C·(log(2M/|T|))¹²) ≤ midRepInt T` for `T ⊆ [0,M] ⊆ ℤ`.

### §2 framing (finite-field model, motivates §§4–5)
- **Prop 2.15** (density-increment ⇒ spread): greedy iteration; density ×`(1+ε)` per step,
  ≤ `d/ε` steps, codim ≤ `r·d/ε`. For `𝔽_q^n` only.
- **Thm 2.8** = Thm 4.6 + 4.10 below; **Thm 2.11** two-sided bounds from self-regularity
  (Prop 2.12 decoupling = Lem 5.2, Prop 2.13 spectral positivity = Cor 5.5,
  Prop 2.14 odd moments = Prop 5.7).

### §4 sifting (general finite abelian `G`; density/counting forms)
1. **Prop 4.1** weighted pigeonhole: (i) `∃j, g_j ≤ ηh_j`, `η=Σg/Σh`;
   (ii) with `h_j ≥ μ(h)/2` and factor 2; (iii) threshold version `Σ_{h_i≥H}h_i ≥ τΣh ⇒ g_j ≤ (η/τ)h_j, h_j ≥ H`.
   Proof: contradiction + summation. *Elementary.*
2. **Lem 4.2** sifting (counting): `A'(s)=A∩(A+s₁)∩…∩(A+s_{k-1})`, `s∈G^{k-1}`:
   `(1/|A'|²)Σ_{a,b∈A'}f(a−b) ≤ 2·(Σ_x R_A⁻(x)^k f(x))/(Σ_x R_A⁻(x)^k)`,
   `|A'| ≥ ½·(Σ_x R_A⁻(x)^k)/|A|^k`.
   Identities: `Σ_s g(s)=Σ_x R⁻(x)^k f(x)` (expand `R⁻(a−b)=Σ_t 1_{A+t}(a)1_{A+t}(b)`),
   `Σ_s|A'(s)|=|A|^k`, median: `Σ_{|A'|≤M}|A'|² ≤ M|A|^k`, then Prop 4.1(iii).
   Remark 4.3: `R_A⁻(x)^k ≡ Σ_s R_{A'(s)}⁻(x)`.
3. **Lem 4.4** density form; **Cor 4.5** sift robust witness:
   `‖A⋆A‖_k ≥ 1+ε`, `S={A⋆A ≤ 1+ε/2}` ⇒ `A'⊆A`, `⟨A'⋆A',1_S⟩ ≤ ε̄/16`,
   `|A'|/|G| ≥ 2^{−O(dk)}ε^{O(d/ε)}` (small ε) — via `k' = k + O(log(1/ε)/ε)` and
   `(1+ε/λ)(1−ε̄/4λ) ≥ 1+ε/2λ`.
4. **Thm 4.6** (regularity from self-convolution): `|A|≥2^{−d}|G|`, `‖A⋆A‖_k ≥ 1+ε` ⇒
   `‖A‖_{⊥,r} ≥ 1+ε/4`, `r = O(d⁴k⁴)` (ε≥½) / `O(d⁴k⁴/ε² + d⁴log(1/ε)⁴/ε⁶)` (ε<½);
   plus `max_{dim W≤r}‖P_W A−1‖₂² ≥ ε/4`. Proof: Cor 4.5 + **Sanders invariance Lem C.3**
   (codim `O(d⁴k⁴/ε̄²)`) ⇒ `⟨V*A'⋆A', A⋆A⟩ ≥ 1+ε/4` ⇒ translate to `A`.
5. **Lem 4.7 / 4.9** sifting general convolutions `A⋆B` (same proof, Prop 4.1(iv), joint median);
   **Thm 4.10**: `‖A‖_{*,k} ≥ 1+ε` ⇒ `‖A‖_{⊥,r} ≥ 1+ε/8`, `r=O(dk⁷)` (ε≥1) etc.
   Proof: Hölder to `‖A⋆B‖_p ≥ 1+ε/2` (`p≈4log(e)k/ε̄`), sift, Sanders.
6. **Lem 4.11** local sifting: `B'=B∩⋂(A−s_j)`, `C'=C∩⋂(s_j−A)`:
   `(1/|B'||C'|)ΣΣ f(b+c) ≤ 2·(Σ_x R_{B,C}(x)R_A⁻(x)^k f(x))/(Σ_x R_{B,C}R_A⁻^k)`,
   `|B'||C'| ≥ ½·(Σ…)/|G|^k` (Prop 4.1(ii)).
   **Cor 4.13** local robust witness: `‖A⋆A‖_{k,B*C} ≥ 1+2ε` ⇒
   `⟨B'*C',f⟩ ≤ 2·((1+ε)/(1+2ε))^{k'} ≤ 2·2^{−εk'/2}`, `|B'||C'|/(|B||C|) ≥ ½·2^{−2dk'}`.
   *This is the form §8 actually consumes.*

### §5 spectral positivity / k-norms (general `G`)
- **Prop 5.1** `‖f‖_k^k = Σ_{α₁+…+α_k=0} ∏f̂(α_i)` (even `k`, Fourier expansion).
- **Lem 5.2** decoupling: `‖A*B−1‖_k ≤ ‖A⋆A−1‖_k^{1/2}‖B⋆B−1‖_k^{1/2}`
  (Prop 5.1 + AM–GM per tuple; degenerate `‖f⋆f‖_k=0` case via `Σ|f̂|⁴`).
- **Def 5.3 / Prop 5.4** spectrally positive `f≽0` (`f̂(α)≥0` real ∀α):
  closed under multiplication (Fourier convolution) and centering `f−D*f`
  (`|D̂|≤1`, symmetric `D`); in particular `f−E[f] ≽ 0`.
- **Cor 5.5** positive correlation `E[∏f_i] ≥ ∏E[f_i]` (two-function case + centering).
- **Cor 5.6** odd central moments of spectrally positive density `≥ 0`.
- **Prop 5.7 (= D.1)** odd moments + `‖X−1‖_{k₀} ≥ ε` ⇒ `‖X‖_{k'} ≥ 4^{−1/k'}(1+ε) ≥ 1+ε/2`
  for `k' ≥ 2k₀/ε` (App D: binomial expansion, prune `k<k'` terms by odd-moment sign).
- **Lem 5.8** local decoupling (weighted `‖·‖_{k,D}`, `D` spectrally positive density,
  translates `T_θD`; AM–GM with parameter `η`, optimize);
  **Lem 5.9** local lower-from-upper (`‖A⋆A−1‖_{k,D} ≥ ε ⇒ ‖A⋆A‖_{k',D} ≥ 1+ε/2`,
  `k'≤O(k/ε)`, via `D·((A⋆A)−1)^k` spectrally positive + Prop 5.7).
- **Thm 2.11** assembly: (1+ε,⌈k/ε⌉)-self-regular `A,B` ⇒ `‖A*B−1‖_k ≤ 2ε`
  ⇒ `⟨A*B,C⟩ = 1±O(ε)` for `|C| ≥ 2^{−k}|G|` (Hölder).

### §6 configurations / good increments (the integers algorithm)
- **Def 6.3** `(1+ε)`-good increment: Freiman-2-hom `φ:A'→P'=∏[N_i']⊆ℤ^{r'}`,
  density `×(1+ε)`, `r' ≤ r+Kd^c`, `log|A'| ≥ log|A| − Kd^c − Kr^c`.
  No good increment ⇒ `(1+ε)`-**spread**.
- **Prop 6.4** spread configuration exists: greedy, `n ≤ d/ε` steps,
  `r ≤ O(d^{c+1})`, `lg|A'| ≥ lg N − O(d^{c²+c+1})`.
- **Lem 6.5** spread ⇒ `≥ r^{−O(r)}·μ·|A|²` solutions `x+y=2z`.
- **Lem 6.6** dichotomy (the workhorse): either `≥ r^{−O(r)}μ|A|²` solutions, or a
  `(1+2^{−10})`-good increment with `r' ≤ r+O(d⁸)`,
  `|A'| ≥ r^{−O(r)}2^{−O(d²r)}2^{−O(d^{10})}|A|`.
  Thm 1.2 assembly: `n≤O(d)` increments, `r_n ≤ O(d⁹)`, `r_n lg r_n ≤ O(d^{10})`,
  total log-loss `O(d^{12})` ⇒ `2^{−O(d^{12})}N²`. **Exponent 12 = O(d) steps × O(d^{10}) per-step losses.**
- **Lem 6.7** (`ℤ_N` structure-vs-pseudorandom, special case of Lem 8.4):
  `‖A*A−1‖_k ≥ Ω(1)` ⇒ proper GAP `P`, rank `O(k⁴d⁴)`, size `≥2^{−O(k⁵d⁵)}N`, `⟨P,A⟩ ≥ 1+Ω(1)`.

### §7 preliminaries for integers
- **Def 7.1** GAP `P={a+Σc_i x_i}` (proper iff `|P|=∏N_i`); **Def 7.2** Bohr `Bohr(Γ,ρ)`;
  **Ex 7.3** centered interval in `ℤ_N` = rank-1 Bohr, `ρ/2π ≤ m/N ≤ ρ/4`.
- **Prop 7.4** Bohr sizes: `|B| ≥ (ρ/2π)^r|G|`, `|B₂| ≤ 6^r|B|`, `|B_δ| ≥ (δ/2)^r|B|`.
- **Def 7.5** regular (`1±12rδ` for `δ≤1/12r`); **Prop 7.6** regular dilate `δ∈[½,1]`
  (Bourgain covering argument).
- **Prop 7.7** large proper progression in Bohr set in cyclic `G`:
  rank `r`, `|P| ≥ (ρ/2πr)^r·N` (TV06 Prop 4.23; multiples/pigeonhole argument).
- **Prop 7.8** (Schoen) smoothing approximate subgroups: `S ⊇ A−B` ⇒
  `(π_S * ν)(x) = 1/|S|` for `x∈A`, any distribution `ν` on `B`
  (counting pairs; convexity in `ν`). **Cor 7.9** one-sided approximation
  `⟨π_S*ν,f⟩ ≥ (1+δ)^{−1}⟨π_A,f⟩` if `|S|≤(1+δ)|A|`.
  **Cor 7.10** smoothing regular Bohr: `⟨B_{1+δ}*B_δ,f⟩ ≥ (1−12δr)⟨B,f⟩`.
- **Def 7.11** Freiman `t`-homomorphism; **Ex 7.12** labelling proper GAP (all orders);
  **Ex 7.13** interval `[a,a+m]`, `m<N/t`, embeds as `t`-hom into `ℤ_N`;
  **Obs 7.14** pullback of interval = interval or two edge intervals;
  **Prop 7.15** safe interval on upper portion `U=[δN,N]`;
  **Def 7.16** `t`-safe set `B` w.r.t. `φ` (every translate restricts to `t`-hom);
  **Prop 7.17** safe product box in `∏ℤ_{N_i}` (coordinatewise Prop 7.15).

### §8 proof of Lem 6.5/6.6 (three claims)
- **Lem 8.4** local structure-vs-pseudorandom in cyclic `G`:
  regular Bohr `B=Bohr(Γ,ρ)` rank `r`, `‖A⋆A‖_{k,B⋆B} ≥ 1+ε₀` ⇒ proper `P ⊆ B+θ`,
  rank `r' ≤ r+O(k⁴d⁴)`,
  size `≥ ρ^{r'}r^{−O(r)}2^{−O(dkr)}2^{−O(d⁵k⁵)}N`,
  `|A∩P|/|P| ≥ (1+ε₀/8)|A|/|G|`.
  Proof: regular dilate `B_δ` (Cor 7.10 ⇒ translate `C=−B+θ` with
  `⟨B_δ*C,(A⋆A)^k⟩^{1/k} ≥ 1+ε₀/2`); **Cor 4.13** sift `X⊆C, Y⊆B_δ` (rel. density `2^{−O(kd)}`)
  with `⟨X*Y,f⟩ ≤ ε/8`, `f=1{A⋆A ≤ 1+ε}`; **Lem 8.5** ⇒ Bohr `B'⊆B_η` almost-invariant for `X*Y`;
  **Prop 7.7** progression `P⊆B'`; translate `P''` gives increment `1+ε₀/8`.
- **Lem 8.5** Schoen–Sisask translation invariance (special case SS16 Thm 5.4):
  regular `B`, `|Y+B|≤2^d|Y|`, `|X+Y+B|≤2^s|X|` ⇒ Bohr `B'⊆B`,
  `|((X*Y)⋆f)(b)−((X*Y)⋆f)(0)| ≤ ε ∀b∈B'`,
  rank `≤ r+O(ds³/ε²+ds·log(1/ε)²/ε²)`, radius `≥ ρε·2^{−s/2}/(r²r')`.
- **Def 8.8** `δ`-nice configuration `A⊆∏[N_i]`: (1) `N_i` distinct odd primes;
  (2) `A ⊆ U=∏[2δN_i,N_i]`; (3) middle-slice weighted density
  `E_{b,b'}1_A(v+b−b') ≥ μ/2` (`v,m` as in paper);
  (4) `max_{z∈A}R_A(2z) ≤ (μ/4)|A|`. (Defs 8.6/8.7: upper portion / middle slice per coordinate;
  key point: `x,y∈U, z∈M ⇒ (x+y=2z mod N ⇔ x+y=2z)`.)
- **Prop 8.9** embedding nice: `G=∏ℤ_{N_i}` cyclic (distinct primes);
  `∃` even `k≤O(d)`, regular Bohr `B`, rank `r`, radius `Ω(δ)`, 2-safe, with
  `‖φ(A)⋆φ(A)‖_{k,B⋆B} ≥ 1+¼`.
  Proof: Lem 5.8/5.9 reduce to `‖φA*φA−1‖_{k,D} ≥ ½` for `D=T_{−2φ(v)}(B⋆B)`;
  for `z∈A∩M`, `R_{φA}(2φz)=R_A(2z) ≤ |A|²/4|G|` (mod-primes injectivity above),
  so `(φA*φA)(2φz) ≤ ¼`; nice (3) gives mass `≥½2^{−d}` of such points under `D`;
  choose `k` with `2^{(d+1)/k} ≤ 3/2`. `B={2φ(b):b∈C_m}` is Bohr(Γ,ρ) (Ex 7.3 per coordinate,
  characters `x↦e^{2πiα_i x_i/N_i}`, `α_i≡2^{−1}`), regular directly, 2-safe by Prop 7.17.
- **Prop 8.10** obtaining nice: either `≥r^{−O(r)}μ|A|²` solutions, or subset `A'`
  Freiman-iso (all orders) to `δ`-nice (`μ'≥(1−5ε)μ`, `r'≤r`, `|A'|≥r^{−O(r)}|A|`)
  or density-incremented non-nice (`μ'≥(1+ε/2)μ`).
  Proof: choose distinct odd primes `p_i∈[δN_i/2,δN_i]` (PNT/Bertrand strength;
  small coordinates fixed one at a time, loss `r^{−O(1)}` each, no density loss);
  prune (4) by Markov (`R_A(2x) ≤ (4/ε)E[R_A(2z)]`, keeps `(1−ε/4)|A|`);
  random subcube translation `a`: Prop 7.8/Cor 7.9 gives both `Eμ₁″,Eμ₂″ ≥ (1−δr)μ'`,
  `μ_i″≤(1+ε)μ'` else done; Markov on `(1+ε)−μ_i″/μ'` ⇒ simultaneous `(1−4ε)μ'` lower bounds.
- Assembly (proof of Lem 6.6): Prop 8.10 (`ε=2^{−9}`) → Prop 8.9 → Lem 8.4 gives
  increment `(1+1/32)(1−5·2^{−9}) ≥ 1+1/50`, rank `+O(d⁸)`, loss as in Lem 6.6;
  2-safety makes `φ₂` a 2-hom on the restricted set; final labelling Ex 7.12.

### Appendix C (Sanders invariance, for §§4–5 finite-field)
- **Lem C.1** Croot–Sisask: `|A|≥2^{−d}|A+A'|`, even `k`, `‖f‖_k≤1` ⇒
  `S⊆A'`, `|S|≥2^{−O(kd/ε²)}|A'|`, `‖T_{p−p'}A*f−A*f‖_k ≤ ε ∀p,p'∈S`
  (random sketch `s(a)=ℓ^{−1}ΣT_{a_i}f`, **Prop C.2** vector Khintchine
  `E‖v‖_k^k ≤ (k/ℓ)^{k/2}M` by no-unique-entry tuple count, bipartite pigeonhole).
- **Lem C.3** Sanders invariance: `|A|≥2^{−d}|G|`, `|B|≥2^{−k}|G|`, `f:G→[0,1]`,
  `ε≥2^{−d}` ⇒ subspace `V`, codim `O(kd³/ε²)`, `|⟨V*A*B,f⟩−⟨A*B,f⟩|≤ε`
  (C.1 ⇒ large `S`; `W=Span(Spec_{1/2}(S))` small by Chang; `V=W⊥`;
  `t`-fold convolution `X=(S⋆S)^{*t}` kills `α∉W` by `2^{−2t}`, Parseval bound `2^{d−2t}`).
- **Lem C.4** Chang over `𝔽_q`: linearly independent `L⊆Spec_ε(A)`, `|A|≥2^{−d}|G|` ⇒ `|L|≤4d/ε²`
  (auxiliary trig polynomial, independence of `e_{α_i}(x)`, Khintchine).

**Dependency DAG (integers):**
Thm 6.1 ← Lem 6.6 ← {Prop 8.10 ← (primes, Markov, Prop 7.8/Cor 7.9),
Prop 8.9 ← (Lem 5.8, Lem 5.9 ← Prop 5.7/D.1, Prop 7.17 ← Prop 7.15 ← Ex 7.13/Obs 7.14,
Ex 7.3, Def 8.8), Lem 8.4 ← (Cor 7.10 ← Prop 7.6/Def 7.5, Cor 4.13 ← Lem 4.11 ← Prop 4.1,
Lem 8.5, Prop 7.7)} + Def 6.3/Prop 6.4 (greedy). Finite-field branch replaces
{Lem 8.4, 8.5, 8.9, 8.10, §7} by {Thm 4.6/4.10 ← Cor 4.5/Lem 4.7 ← Lem 4.2/4.11,
Lem C.3 ← Lem C.1 + Lem C.4; Thm 2.11 ← Lem 5.2 + Cor 5.5/5.6 + Prop 5.7}.

---

## 2. Mapping to tree lemmas (`proofs\analytic\Erdos787Analytic`)

| KM item | Tree status (verified by grep/read) |
|---|---|
| Prop 7.4 Bohr sizes | **Done**: `BohrSets.pow_card_mul_le_card_bohrSet` `(\rho/10)^d\|G\|≤\|B\|` (10 vs `2\pi`); `BohrCovering.card_bohrSet_two_mul_le` `\|B_{2\rho}\|\le10^d\|B_\rho\|` (10 vs KM 6); `add_mem_bohrSet`, `neg_mem_bohrSet`. Lower dilate `(δ/2)^r` form: implicit via size bound at `δρ`. |
| Def 7.5 regular / Prop 7.6 regularize | **Done**: `BohrSets.IsRegularBohr` (100d constants vs KM 12r); `BohrRegular.exists_isRegularBohr_dilate` (full Bourgain covering proof: minimal covers, Bloom `exists_disjoint_subfamily_total_ge_half`, telescope `prod_le_ratio_of_disjoint`). `BohrCovering.exists_bohrSet_ratio_max`, `card_bohrSet_dilate_le_of_ratio_max` also present. |
| Prop 7.7 progression in Bohr (cyclic) | **Missing.** No GAP-in-Bohr theorem in tree (grep: only `pairEnergy38_ge_of_progression*` about a fixed progression). Needs proper-GAP infrastructure in `ℤ_N`. |
| Prop 7.8 / Cor 7.9 / 7.10 smoothing | **Partial analogues**: `BohrSets.norm_avg_char_sub_one_le`; tree `init160` double-count `Σ_z\|T₀∩(z+B₀)\|=\|T₀\|\|B₀\|$ (same counting). Cor 7.10 form not isolated; used inline in Sanders/trichotomy machinery. |
| Def 7.11 Freiman hom / Ex 7.12–7.17 safe sets | **Partial**: `IsAddFreimanIso` (Sub13, used for `ℤ→ZMod N` embeddings, e.g. Sub209/Sub230) covers definition use downstream, but no `ℤ^r`-box configurations, no labelling map, no safe-set theory. For ZMod-`p` route (§3 below) not needed. |
| Lem C.4 Chang | **Done, stronger**: `BernsteinChang.sum_norm_sq_fourierCoeff_le_two_mul_log`, `card_mul_sq_le_two_mul_log_of_dissociated`, `exists_dissociated_span_largeSpectrum_card_le` (dissociated span, any finite abelian `G`; Bernstein exponential proof). Restated in KM shape as `chang_km241` in skeleton §6. |
| Lem C.1 Croot–Sisask / Lem C.3 Sanders invariance | **Done in Bohr form** (different proof route): `FourierSmoothing.norm_sub_translate_conv_iter_le_split`, `norm_avg_sub_translate_conv_iter_le` (smoothing estimate, Beker A.5 eq. (19) lineage — *not* KM's `L^k`-sketch Croot–Sisask; grep `almostPeriodic/Croot/Sisask` = no hits except Schoen–Sisask mentions); combined in `SandersAssembly.exists_dissociated_bohr_closeness_clean` / `exists_closeness_of_setup` (clean relative Chang–Sanders: dissociated `Δ` in `Spec_δ(X)`, `\|Δ\|δ²≤2log(2\|B\|/\|X\|)+2log2`, sub-Bohr closeness `‖γt−1‖≤ν`). `RelativeChang.card_mul_sq_le_relative` is the weak version (extra `d·log(10/ρ)`); `RelativeCloseness` header notes clean SS 5.3 removal separate there, but `SandersAssembly` clean theorem is proved unconditionally. `Swarm09RelativeChang` packages the *weak* bound + explicit absorption hypothesis `d·log(10/ρ)≤L_T` (conditional interface only). |
| Lem 8.5 Schoen–Sisask invariance | **Essentially done** as above (`SandersAssembly` clean closeness + `RelativeCloseness.norm_sub_one_le_of_rep` telescoping for maximal dissociated `σ`). KM's exact `X*Y` formulation differs; tree form is what Sub160 iteration consumes. |
| §5 spectral positivity, decoupling, odd moments | **Missing as KM statements.** Tree has Parseval/Fourier (`FiniteFourier`, `FourierConvolution`, `BohrSets.sum_norm_mul_norm_fourier_le` = Beker eq. (19)) and `Sub127L2kEnergy.exists_density_ge_increment127` (one-step Parseval density increment in `MidpointCount`), but no spectral-positivity closure (Prop 5.4/Cor 5.5), no decoupling Lem 5.2/5.8, no odd-moments Prop 5.7. These are genuinely new but self-contained (§4 below). |
| §4 sifting (Lem 4.2/4.7/4.11, Cor 4.5/4.13) | **Missing in tree; partially done in skeleton**: Prop 4.1(i),(iii) proved (`weighted_pigeonhole241/ge241`); `k=2` counting identities proved (`count_sift241`, `sum_card_siftSet241`, `sum_sq_siftSet241`, weighted `sum_sift_weighted241`). General `k`, Lem 4.7/4.11 variants, Cor 4.5/4.13, and Thm 4.6/4.10 assembly not done. |
| Prop 2.15 spread / Def 6.3 good increments / Prop 6.4 | **Tree analogue**: `Sub160AlignedIteration.init160` + `Sub168Iteration162.iteration162` is the ZMod-`p` density-increment iteration (Bohr containers, not `𝔽_q^n` subspaces nor `ℤ^r` boxes). No abstract `ℤ^r` configuration framework. |
| Thm 4.6/4.10 (finite-field regularity) | Not needed downstream in subspace form; tree uses Bohr-form analogues (`init160`: `Γ₀` maximal dissociated in `Spec_{1/2}(T₀)`, `\|Γ₀\|≤8ℓ`, translate `z₀+B₀` with `β_init≥α₀`, floor `\|T_init\|≥\|T₀\|exp(−1000(ℓ+1)²)`). |
| Lem 8.4 / 6.7 local increment in `ℤ_N` | **Tree analogue**: `Sub161HstepDischarge.hstep161_discharge` + trichotomy (`Sub159AlignedTrichotomy`, `Sub186Alt1Init`) feed `iteration162`. KM's proof via Cor 4.13 + Lem 8.5 + Prop 7.7 is *not* the tree route; tree route is Fourier/Parseval one-step increments (`MidpointCount` §13xx–17xx, `exists_density_ge_increment127`). |
| Def 8.8 nice / Prop 8.9 / 8.10 | **Missing, and not needed for ZMod-`p` route.** No `ℤ^r` prime-box configurations in tree. The `mod`-primes trick (representations unchanged) is replaced downstream by prime-modulus embedding at diffset scale (Sub209: prime `P≍DP`, `T=X'''.image g`, `α≤½`). |
| Thm 1.2/6.1 supersaturation | **Not proved.** Tree proves the ZMod-`p` iteration conclusion (below) and hp1 modulo `InitFirstOrWeak196`; KM form enters only as hypothesis `KMInput230` (Sub230) / `KMInput241` (skeleton). |

### Tree iteration machinery vs KM loss (the key comparison)
- `Sub168Iteration162.iteration162` (odd prime `p`, `α₀=|T₀|/p≤½`, init package from `init160`):
  `|T₀|²·exp(−E162 ℓ)/8 ≤ P40(T₀)` **∨** `|T₀|·exp(−E162 ℓ) ≤ P40(T₀)`,
  `ℓ=ℓ160(T₀)=log(2/α₀)`, `E162=E161=4·Loss161+ℓ+5`, `Loss161=2100000(ℓ+1)⁴`
  (Sub168 header). I.e. **loss `exp(O(ℓ⁴))` in ZMod `p` for arbitrary `T₀`** (init160 supplies
  `Γ₀,z₀` for *any* `T₀`), *provided* the second-branch terminal case is discharged.
- `Sub196InitCases.hp1_prime169_from_first_or_weak196`: hp1
  `|T|²/(8exp(363kf)) ≤ P40(T)` from `InitFirstOrWeak196` + `2^88≤kf` + density floor
  `α≥1/(34(Mdbl kf)⁴)`. Proof: diagonal case free; first disjunct closed by
  `hp1_first_363k_166` + `budget162`; weak disjunct closed by Alt1 budget
  (`2000(ℓ+1)²+ℓ+log(Dalt/8) ≤ 363kf`, `log Dalt ≤ 75ℓ²` from `|Γ₀|≤8ℓ`).
- **The gap** is exactly `InitFirstOrWeak196` (`Sub196:1571`): at the init pair,
  second disjunct (weak bound at `T_init`, loss `Dalt(Γ₀.card)`) is needed when
  `iteration162` takes its second branch. **Threshold case is proved**
  (`firstOrWeak196_of_threshold`, via Sub186 `init160_threshold_weak186`: `4≤α_init·|M₀|` ⇒ Alt1 ⇒ weak).
  **Subthreshold case `α_init·|M₀|<4` is the open input** — Sub242's target.
  Everything else in hp1 (diagonal, first-form, threshold-weak, budgets) is tree-proved.
- `Sub209Hp1Prod.hp1_prod209` packages hp1 at produced tuples through prime modulus `P`
  (density `1/(34(Mdbl kf)⁴)` at `P`, `α≤½` by `P>4·DP`), assuming only `InitFirstOrWeak196`.
  `Sub230KMHp1.hp1_prod209_km` is the parallel KM route at modulus `N` (density
  `1/(544(Dd kf)⁴)`), assuming `KMInput230` + budget `C(1000log kf+3000)¹²+3≤363kf`.

---

## 3. Lean skeleton (`sub241_kmformal.lean`, 724 lines, compiles, no sorry)

Imports tree oleans: `Sub230KMHp1`, `Sub229KMExtract`, `Sub196InitCases`,
`BernsteinChang`, `BohrSets` (all present; no `lake build`).

1. **`KMInput241 C`** (§1): `∀ M T⊆Icc 0 M, 0<|T| ⇒ |T|²exp(−C(log(2M/|T|))¹²) ≤ midRepInt T`.
   `kmInput241_iff_230 : KMInput241 C ↔ KMInput230 C := Iff.rfl`.
2. **`kf0_241 C := ⌈((C·16000¹²+3)/363)¹³⌉₊ ⊔ 2`** (explicit; Sub229's `kf0_229` with
   `16000=13·1000+3000` for Sub230's log bound `1000·log kf+3000`) and **`budget241`**:
   `kf≥kf0_241 C`, `0≤L≤1000·log kf+3000` ⇒ `C·L¹²+log 8 ≤363·kf`
   (Sub229 `budget229` argument: `u=kf^{1/13}`, `log kf≤13u`, `L≤16000u`).
3. **`hp1_km241`** (derived, proved from `KMInput241`): `T⊆ZMod N`,
   `1/(544(Dd kf)⁴)≤|T|/N`, `kf≥kf0_241 C` ⇒ `|T|²/(8exp(363kf))≤midRepSum44 T`.
   Steps: density conversion `density544_to_34` (`544·Dd⁴=34·Mdbl⁴`, `Mdbl=2Dd` rfl);
   Sub230 `log_two_mul_div_le230` (`0≤log(2N/|T|)≤1000log kf+3000`);
   budget241; KM at reps (`M=N`, Sub230 `card_reps230/reps_subset_Icc230`);
   transfer `midRepInt_reps_le_midRepSum44`; exp comparison via `log 8` budget.
   **`hp1_prod209_km241`**: same at `T=X''.image f` from `ProducedTuple209`
   (`2≤kf` via Sub215 `hk88_of_threshold215`, density via Sub230 `density34_min230`).
4. **Sub242 bridge** (§4): `hp1_prod209_of_km_or_init241` —
   hp1 at produced tuples from `(KMInput241 C ∧ kf≥kf0_241 C) ∨ InitFirstOrWeak196`;
   `hp1_prod209_of_init241` — right disjunct alone (Sub209 `hP1prod209`), no KM.
5. **Genuine KM sub-lemmas proved**:
   - **Prop 4.1(i),(iii)** `weighted_pigeonhole241`, `weighted_pigeonhole_ge241`
     (Finset form; (iii) by restriction + ratio comparison). *This is the selection
     engine of every KM sifting lemma.*
   - **Sifting `k=2` identities** (§7): `count_sift241` (`#{s:a,b∈A'(s)}=R_A⁻(a−b)`,
     bijection `s↦(a−s,b−s)`), `sum_card_siftSet241` (`Σ_s|A'(s)|=|A|²`),
     `sum_sq_siftSet241` (`Σ_s|A'(s)|²=Σ_x R_A⁻(x)²`), and weighted
     `sum_sift_weighted241` (`Σ_sΣ_{a,b∈A'(s)}f(a−b)=Σ_x R_A⁻(x)²f(x)`, KM Rem 4.3 at `k=2`).
     Remaining for full Lem 4.2 at `k=2`: median bound + Prop 4.1(iii) combination
     (routine given these: `Σ_{|A'|≤M}|A'|²≤M|A|²` from identity I, large-set mass `≥½` from identity II).
     General `k≥3`: tuple-indexed analogue (same proof pattern, `Fintype.pi` bookkeeping).
   - **Chang in KM shape** `chang_km241`: dissociated `Δ⊆Spec_{1/2}(A)` spanning the
     spectrum, `|Δ|≤8·log(2/α)`, from BernsteinChang (KM Lem C.4 analogue, dissociated form).

Not proved (by design): `KMInput241` itself, general-`k` sifting, §5 spectral package,
Lem 8.4/8.5/8.9/8.10, Prop 7.7, good-increment framework.

---

## 4. Verdict

### 4.1 Full `KMInput230` formalization: feasible in principle, not in this project shape
Honest size estimates for the missing KM pieces as pure Lean translation:
- **§5 spectral package** (Prop 5.4 closure, Cor 5.5/5.6, Prop 5.7/D.1, Lem 5.2 decoupling,
  Lem 5.8/5.9 local): *medium-hard, self-contained.* Tree Fourier (`fourierCoeff`,
  convolution theorems) covers Prop 5.1/5.4-multiplication; odd-moments is a finite-average
  real inequality (KM's probability language must be rewritten as `Finset` averages — no
  prob infrastructure needed). Estimate **600–1200 lines**. This is the most tractable
  genuinely-new KM block, and Lem 5.8/5.9 are exactly what Prop 8.9 consumes.
- **§4 general-`k` sifting + Cor 4.5/4.13 + Thm 4.6/4.10 assembly**: identities generalize
  from §7 (`k=2` done; `k` tuple version = same double-count with `Finset.piFinset`),
  median via Prop 4.1(iii) (done). Thm 4.6/4.10 *as stated* need `𝔽_q^n` subspace
  Sanders invariance (Lem C.3) — tree has Bohr-form invariance instead, which suffices
  for the *local* Lem 8.4 route but not the literal finite-field statements.
  Estimate **800–1500 lines** for sifting family; Thm 4.6/4.10 literal forms: + subspace infra.
- **§7 Prop 7.7 (proper GAP in Bohr set, cyclic)**: *hard.* Needs GAP definition,
  properness, and Chang's multiples argument in `ℤ_N`; tree has none of this.
  Estimate **500–1000 lines** standalone.
- **§6 good-increment framework** (`ℤ^r` box configurations, Freiman labelling maps,
  greedy Prop 6.4): new infrastructure (tree `IsAddFreimanIso` is `ℤ→ZMod N` only).
  Estimate **500–1000 lines** before any analysis.
- **§8 nice configurations**: *genuinely hard.* Prop 8.10 needs distinct primes in
  coordinate intervals (Mathlib Bertrand-type results + uniformity over `r` coordinates +
  small-coordinate fixing), random-translation averaging over `ℤ^r` cubes (Prop 7.8 counting
  is elementary but must be redone in `ℤ^r`), Markov pruning; Prop 8.9 needs
  `∏ℤ_{p_i}` cyclic CRT identification, per-coordinate Bohr=interval (tree `argBin`
  machinery helps), regularity of the cube-Bohr set, 2-safety (Prop 7.17), and Lem 5.8/5.9.
  Estimate **1500–3000 lines**, high friction.
- **Lem 8.5** in KM's exact `X*Y` form: *medium* if done via tree `SandersAssembly`
  closeness (already proved in Bohr form); literal SS16 Thm 5.4 translation would duplicate it.

**Total: roughly 4k–7k new lines** for a faithful `KMInput230` proof, with §8 + Prop 7.7 +
`ℤ^r` framework the hard core and §5+§4 the routine-to-medium parts. That is a multi-week
human-scale project, not a subagent skeleton. **Not recommended as the path to hp1.**

### 4.2 The shortcut is mathematically sufficient — and is already 95% in tree
Downstream needs only: density `α ≥ 1/(544(Dd kf)⁴)` (so `log(2/α) = O(log kf)`),
modulus `M=N` (for KM route) — indeed **any** loss `exp(−O((log(2/α))^A))` with *fixed* `A`
works, since `(log kf)^A ≪ 363·kf` eventually for every fixed `A,C` (Sub230
`exists_kf0_km230` proof works verbatim for any fixed exponent; skeleton `budget241`
only needs its constant adjusted: `13·coef + const`). KM's `A=12` specificity is irrelevant downstream.

Tree iteration162 already gives, in ZMod `p` with `α≤½`, loss `exp(O(ℓ⁴))`, `ℓ=log(2/α)`
— *stronger* than needed (`exp(O((log kf)⁴)) ≪ exp(363kf)`). Via `init160(T)` (maximal
dissociated `Γ₀⊆Spec_{1/2}(T)`, span property, `|Γ₀|≤8ℓ`) this applies to **arbitrary**
`T⊆ZMod p` (Sub154/Sub160), i.e. exactly the `hp1_prime169_from_first_or_weak196` shape.
At produced tuples the prime-modulus transfer (Sub209) even supplies `α≤½` by construction.
So a Bloom–Sisask/Varnavides-type weaker supersaturation via tree machinery is not just
sufficient in principle — **it is the existing Sub196/Sub209 route**, with one named gap:

> **`InitFirstOrWeak196`, second disjunct, subthreshold case** (`α_init·|M₀| < 4` at the
> init160 trace): iteration162's second branch needs the weak bound
> `|T_init|²·β_init/Dalt(|Γ₀|) ≤ P40(T_init)` when Alt1 threshold fails.
> Threshold case (`4≤α_init|M₀|`) is proved (Sub186/Sub196). Diagonal and first-form
> cases are proved. This single sub-case is the *only* missing input for hp1 via tree.

### 4.3 Dependency: if Sub242 discharges `InitFirstOrWeak196`, KM is unnecessary *for hp1*
Skeleton §4 proves the bridge formally:
`hp1_prod209_of_km_or_init241` (hp1 from KM-route **∨** init-route) and
`hp1_prod209_of_init241` (hp1 from `InitFirstOrWeak196` alone, = Sub209 `hP1prod209`).
Consequences, stated precisely:
- **hp1 interface (`hp1_prod209`, hence `pair(S)` level-0 via `pair(S) ≥ P40(S) = midRepSum44(S)`
  in the Sub214/Sub215 downstream identification): KMInput230/241 becomes unnecessary.**
  Sub242's output plugs in directly; no KM constant, no `kf0(C)`, no `(log)^12` budget needed there.
- **Caveat (audit needed, not proved here):** later assemblies (Sub233 `KMInput233`,
  Sub234/235/237/238 clique/fibre) consume `KMInput230` *directly*, not only through
  `hp1_prod209`. If each such use factors through the level-0 bound
  `|S|²/(8exp(363kf)) ≤ midRepSum44(S)` (the hp1 shape), it can be refactored to take
  hp1 (from Sub242 route) as its input — mechanical, Sub2xx-style. If any use needs the
  KM bound at densities/scales hp1 doesn't cover, that use must be re-examined.
  This audit is **not** done here; do not claim project-wide KM-elimination from Sub242 alone.
- Conversely, the KM route (skeleton §3) remains a valid *conditional* alternative for hp1
  if Sub242's subthreshold case proves resistant: `KMInput241` + explicit `kf0_241(C)` gives
  hp1 at modulus `N` with no `α≤½` restriction and no prime-modulus transfer.

### 4.4 Recommendation
1. **Prioritize Sub242** (subthreshold `InitFirstOrWeak196`): it closes hp1 with zero new
   infrastructure, and is a single named gap vs KM's 4k–7k lines.
2. Audit Sub233–238 KM consumers for hp1-factorization (above caveat) before deleting KM hypotheses.
3. If KM formalization is ever pursued, do it in order §5 (spectral) → §4 general-`k` sifting
   (skeleton §5/§7 are the seed) → Prop 7.7 → §8; expect §8 nice-configurations to dominate cost.
   The ZMod-`p` local form (Lem 8.4 analogue) is the only KM statement downstream actually needs —
   and tree iteration162 is already a proof of its conclusion modulo the Sub196 gap.

---

## 5. Files
- Skeleton: `C:\Temp\opencode\sub241_kmformal.lean` (724 lines; `KMInput241`, `kf0_241`,
  `budget241`, `hp1_km241`, `hp1_prod209_km241`, `hp1_prod209_of_km_or_init241`,
  `hp1_prod209_of_init241`, `weighted_pigeonhole241/ge241`, `count_sift241`,
  `sum_card_siftSet241`, `sum_sq_siftSet241`, `sum_sift_weighted241`, `chang_km241`).
- Paper text extraction (scratch): `C:\Temp\opencode\sub241\2302.05537.html`,
  `km.txt` (tag-stripped arXiv HTML v6, math alttext preserved).
- No `proofs/` files modified.
