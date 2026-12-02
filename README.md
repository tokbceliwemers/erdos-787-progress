# Erdős Problem #787: Formalization, Finite Thresholds, & Asymptotic Progress

Self-contained verification and publication archive for partial results on **Erdős Problem #787** (maximum guaranteed size $g(n)$ of a sum-avoiding subset inside any $n$-element set of integers/reals).

## Summary of Established Results

1. **Exact Finite Thresholds ($k \le 6$):**
   - $n_{\max}(1) = 3$, $n_{\max}(2) = 7$, $n_{\max}(3) = 13$, $n_{\max}(4) = 21$: machine-checked in Pure Lean 4 (`Init`-only, zero `sorry`) in [ThresholdsStandalone.lean](proofs/ThresholdsStandalone.lean) and [Threshold45Standalone.lean](proofs/Threshold45Standalone.lean).
   - $n_{\max}(5) = 31$ ($m_+ = 16$ UNSAT across `1,379` tasks, `0` float fallbacks, with exact Farkas certificates & `cd195` DRAT logs) and $n_{\max}(6) = 43$ ($m_+ = 22$ UNSAT across all `21` branches, `4,010` tasks, `fp_fallbacks=0`, `1,645,192` distinct exact integer Farkas certificates of up to `21` terms including `57,001` longer than `8` terms saved in [data/k6_farkas_certs.jsonl.gz](data/k6_farkas_certs.jsonl.gz)): verified over $\mathbb{R}$ via Pure C++ [k6_pos_solver.cpp](code/k6_pos_solver.cpp) (`100% __int128 verified`) and strict-exact [solve_k6_pos.py](code/solve_k6_pos.py) + cross-platform [gordan_dll.cpp](code/gordan_dll.cpp).
2. **Breakdown of $k^2 + k + 1$ at $k = 7$ & Exact $g(n)$ on $[1, 59]$:**
   - Inductive doubling from $A_{43}$ ([InfiniteFamilyStandalone.lean](proofs/InfiniteFamilyStandalone.lean): `infinite_family_n_max_ge`) proves $n_{\max}(k) \ge k^2 + 3k - 11$ for all $k \ge 6$, showing that $k^2 + k + 1$ fails starting at $k = 7$ ($n_{\max}(7) \ge 59 > 57$, `k7_beats_projective_bound`).
   - Exact $g(n)$ is settled for all $n \in [1, 59]$, including $g(n) = 7$ on $[44, 59]$.
   - Witnesses `A3..A100` are machine-checked in [WitnessesStandalone.lean](proofs/WitnessesStandalone.lean) and [NewWitnessesStandalone.lean](proofs/NewWitnessesStandalone.lean), and dual-exact witnesses are extended in C++ to $n \in [100, 143]$ ([verified_100_143.txt](data/verified_100_143.txt): $\alpha \le 10$ on $[98, 119]$, $\alpha \le 11$ on $[120, 143]$).
3. **Checkerboard $D_d$ Lean 4 Formalization & Asymptotic Corridor (`1/68` vs. `1/44` Sketch):**
   - **Verified Lower/Upper Framework:** Beker's $1/68$ route is published in IMRN 2026 ([article](https://academic.oup.com/imrn/article/2026/20/rnag235/8943541); [arXiv version](https://arxiv.org/abs/2501.10203)). Ruzsa's construction gives the upper curve with constant $\sqrt{8\log 2}$. [AsymptoticClosureStandalone.lean](proofs/AsymptoticClosureStandalone.lean) formally proves the single-sphere orthant lower bound $\alpha(G_S) \ge |S|/2^d$ (`single_sphere_orthant_lower_bound`), full checkerboard $D_d$ multi-scale 2-adic construction & carry-free radix map (`dd_same_coset_drop`, `ddVecs_sum_avoiding_bound`, `ddIntSet_props`), explicit super-quadratic crossover at $D_5, L = 37$ (`dd_beats_quadratic_explicit`: $k = 1185, |A| \ge 1{,}438{,}294 > 1{,}407{,}769$), and quasipolynomial scaling (`ruzsa_quasipolynomial_nat`) reproducing Ruzsa's construction constant $\sqrt{8 \log 2}$.
   - **Latest preprint claim:** Yao Zhi's September 2026 preprint ([arXiv:2610.03750](https://arxiv.org/abs/2610.03750)) claims every $c<1/36$. The repository's audit is partial and does not independently establish the full theorem.
   - **Potential new Roth input:** Raghavan's 2026 preprint ([arXiv:2603.27045](https://arxiv.org/abs/2603.27045)) proves a $3$-AP-free density bound $\exp(-\Omega((\log N)^{1/6}/\log\log N))$. Beker's v2 explicitly cites this as a possible improvement to his configuration bound, but no exponent transfer to Erdős–Moser is established here.
     The exact obstruction to direct substitution is recorded in [raghavan_configuration_bridge.md](paper/raghavan_configuration_bridge.md): $k$-configuration-freeness does not imply 3-AP-freeness, and ordinary Ramsey theory applied to the midpoint graph is too weak.
   - **Restricted upper-construction obstruction:** [nonbinary_scale_obstruction.md](paper/nonbinary_scale_obstruction.md) proves that the direct $q$-ary centered-ball analogue ($q>2$) has a large independent residue class; the same-residue contraction mechanism is specific to modulus $2$. This does not rule out other non-dyadic constructions.
   - **One-layer graph-template obstruction:** if a rationally independent positive base is augmented only by the pair-sum witnesses of an abstract graph $H$, then the witness layer is independent. Thus $M(A)\le k$ forces both $|E(H)|\le k$ and $\alpha(H)\le k$, giving $|A|\le3k$ by Turan. This rules out the simplest graph-template counterexamples, not multi-layer or dependent constructions ([proof](paper/sparse_palette_local_obstruction.md); exact coefficient-vector audit over 33,867 graphs through 6 vertices in [verify_one_layer_graph_encoding.py](code/verify_one_layer_graph_encoding.py)).
   - **Tower-family upper obstructions:** [luna_unrestricted_lattice_tower.md](paper/luna_unrestricted_lattice_tower.md) first proves $\log n=O(\log^2(2k))$ for common-center separated towers. The new [common-slab extension](paper/luna_changing_overlap_bodies.md) proves the same bound for arbitrary changing centered convex bodies and full lattices whenever $c_1>2R$, including overlapping slabs $2R<c_1\le3R$; its fixed truncated-ray argument does not require a common outer body. Both dimension-free steps use BSG plus the unconditional weak PFR theorem over $\mathbb Z$. The [variable-lattice ball analysis](paper/luna_variable_ball_tower.md) gives a separate axis-count proof for anisotropic centered-ball schedules, and [lp_ball_tower_obstruction.md](paper/lp_ball_tower_obstruction.md) computes the leading constant for the canonical exponentially deep 2-adic $\ell_p$ tower. These are restricted-family results, not bounds for arbitrary hosts.
   - **Internal candidate (unverified):** [conditioned_moment_configuration_bound.md](paper/conditioned_moment_configuration_bound.md) claims $g(n)\gg (\log n)^{14/13}/(\log\log n)^{22/13}$ from a two-moment graph-counting lemma and local density increments. The branch and parameter audits are conditional on imported local backends; this claim is not included among established bounds. The constant-aware logarithm absorption, cumulative per-step rank/width ledger, and constant-aware rounding conversion are machine-checked separately in [ConditionedLowerBoundArithmetic.lean](proofs/ConditionedLowerBoundArithmetic.lean); that file does not formalize the analytic hypotheses or prove the claimed bound. The pinned Mathlib module [GraphCount.lean](proofs/analytic/Erdos787Analytic/GraphCount.lean) checks finite deterministic sink/count bookkeeping, moment identities and inequalities, and finite $U(2,p)$/$U(4,p)$ interpolation under explicit hypotheses; it does not prove the full graph-moment trichotomy, its graph specialization, the density-increment transfer, or the $1/13$ theorem. Verified model subcases cover complete multipartite graphons, edge-specific matching constraints, and near-complete arbitrary indicators. When D fails, a triangular edge-defect budget (formulae (16)–(17) there) implies the count branch; with a $k$-dependent D threshold $c/k^2$, it reaches edge defect $1/k+\lambda/k^2$ for every fixed $\lambda<1$. More generally, for every fixed $d\ge2$ and $\mu<1$, the refinement with D threshold $c/k^d$ reaches edge defect $\sum_{q=1}^{d-1}k^{-q}+\mu k^{-d}$, with count $\gg_{d,\mu,c}e^{-k}k^{3/2-d}$. This follows the balanced Turán expansion through any fixed order. Taking $d=\lfloor\delta k/\log k\rfloor$ for any fixed $0<\delta<\log4-1$ gives a D/count result within an $\exp(- (\delta+o(1))k)$ edge-density window of the balanced Turán threshold, at the cost of a D threshold on the same exponential scale; $\delta$ approaches $\log4-1$ from below. These results do not establish the general graph-count lemma.
   - **Analytic `1/68 -> 1/44` Lower-Bound Sketch (Unverified):** [asymptotic_closure_synthesis.md](paper/asymptotic_closure_synthesis.md) proves **Lemma 2.2** (Asymmetric Bipartite Tuple Peeling) cleanly and traces a candidate `1/68 -> 1/44` improvement inside Beker (2025) as an **unverified analytic sketch**; see also Yao Zhi (`arXiv:2610.03750`, September 2026, unrefereed), who independently states $c < 1/36$ along Beker's route.

**Shell-profile results and stress test:** The dyadic-shell reduction proves the quasipolynomial host bound when $\max A/\min A \le k^D$ for fixed $D$, and a triangle-count refinement improves its lower-order term for very large shells ([`paper/magnitude_shell_profile.md`](paper/magnitude_shell_profile.md)). A further audit shows that the tempting stronger criterion of only $O(\log k)$ consecutive dense shells is impossible even for Ruzsa's known construction: it has $\Theta(4^d)$ such shells with $k\le2^{3d}$ ([`paper/ruzsa_dense_shell_obstruction.md`](paper/ruzsa_dense_shell_obstruction.md); arithmetic check: [`code/verify_ruzsa_dense_shell_obstruction.py`](code/verify_ruzsa_dense_shell_obstruction.py)). A successful shell proof must use more than run length alone.

**Cross-layer shell estimate:** A random-color-class argument proves the arbitrary-profile inequality $M(A)\ge\frac18\sum_{i<\ell}m_i/\mu_{i+1}$, where $\ell$ is the last occupied dyadic shell and $\mu_i=\max_{j\ge i}m_j$; empty intermediate shells are allowed. The top occupied shell is internally independent, and cross-conflicts with it cost at most m_ell/4 in the sampling argument; the proof also gives a stronger bottom-shell coefficient and a full one-parameter family of bounds. Using the last occupied shell rather than $\lfloor\log_2(\max A/\min A)\rfloor$ handles the exact-power-of-two boundary case. The result recovers the ratio-sum bound on nonincreasing runs and proves the quasipolynomial target when a maximum shell starts a fast-drop monotone tail to the last occupied shell. A slower ratio-$8$ abstract profile with top mass $1$ still passes the optimized one-parameter bound and the adaptive-palette bound with only mass-based palette caps with $\log n=\Theta(k)$, so the global bound remains open; see [`paper/magnitude_shell_profile.md`](paper/magnitude_shell_profile.md), [`paper/shell_profile_relaxation_barrier.md`](paper/shell_profile_relaxation_barrier.md), and [`code/verify_shell_profile_relaxation_barrier.py`](code/verify_shell_profile_relaxation_barrier.py). The finite verifier checks the mass bounds on all 8,178 positive integer hosts in [1,12], and the adaptive witness-palette and realized cross-edge bounds on all 7,584 tested hosts with at least two occupied shells; exact checks cover 37,920 parameter cases each for the common-parameter edge bounds, 484,320 layer-dependent vectors, and 116,736 actual-palette vectors, and the exact mixed-energy inequality on 27,404 shell pairs plus the pair-local edge/reflection bounds on 28,928 shell pairs. These are consistency checks, not part of the proof.

**Caro--Wei shell refinement:** Random color-class sampling combined with Caro--Wei gives a reciprocal cross-degree lower bound for $M(A)$ (formula (CW) in [`paper/magnitude_shell_profile.md`](paper/magnitude_shell_profile.md)). After Cauchy--Schwarz it strengthens the normalized edge-mass condition to $k\ge S_T^2/(S_T+2W_T)$, improving the Turán consequence for $S_T>2k$. The full degree-profile bound improves the all-shell endpoint-deletion bound on 3,330 of 7,584 tested multi-shell integer hosts through [1,12]; exact checks cover 350,208 rational thinning vectors. It still does not control the critical intermediate palette mass $S\asymp(\log k)^2$.

**Cross-layer 4-cycle energy transfer:** For two layers with a dense bipartite conflict graph, every ordered 4-cycle gives an additive quadruple in the cross-witness palette, and each witness quadruple has at most the smaller layer size preimages. Thus, when both layers have size $m$ and edge density $\delta\ge2/\sqrt m$, their witness palette has energy at least $\delta^4m^3/8$ ([`paper/cross_layer_four_cycle_energy.md`](paper/cross_layer_four_cycle_energy.md)). The exact audit checks 52,670 finite host/layer instances through [1,8], plus dense realizable cases. This handles the dense part of the compatibility dichotomy only; sparse matching palettes remain the obstruction, so the asymptotic problem remains open.

**Cross-layer reflection rigidity:** Complete one-center matchings on any graph of independent layers yield an independent set of size at least $t\lfloor m/2\rfloor-R$, where $R$ counts other cross-layer conflicts; the exact proof handles bipartite components by complementary template halves. A stronger approximate spanning-forest lemma needs near-perfect one-center matchings only along a forest and loses at most $(m/2)\sum_i h_i+R$. Define $N=\lfloor t\lfloor m/2\rfloor-(m/2)\sum_i h_i\rfloor$; the sampling bound applies when $N\ge1$. If $M(A)=k$ and $N>k$, Turan forces $q\ge N/k-1$ residual witness colors. If the residual witnesses lie in a sum-avoiding region of size $w$, then $N\le k(w+1)$; thus the top dyadic shell alone cannot absorb more than $k(k+1)$ selected vertices. Also $E_+(B)\ge E^2/q$: if $N\ge2k$ and $q\le C N/k$, the low-palette branch has energy at least $N^3/(16Ck)$ and yields a polynomial-BSG source subset, though ambient conflicts remain. If the residual graph has $q$ witness colors and at most $R$ edges, edge-sensitive triangle sampling gives $M(A)\ge c uN\log(2+2uR/N)/(1+2uR/N)$ for $u=\min(1,\sqrt{N/[96(1+q^3)]})$ ([`paper/cross_layer_matching_rigidity.md`](paper/cross_layer_matching_rigidity.md)). It isolates the remaining challenge as extracting such a forest from arbitrary partial witness palettes while controlling accumulated error and the residual palette.

**Sparse cross-layer matching capacity:** For independent cores $I_i,I_j$ in two shells, $M(A)\le k$ forces a cross matching of size at least $(|I_i|+|I_j|-k)_+$. The map from matching edges $(x,y)$ to $(y,x+y)$ injects into upper endpoints times the upper witness region, yielding $\sum_{i<j}(p_i+p_j-k)_+\le p_j(m_j+m_{j+1})$. Turán on each prefix gives the cumulative bound $N_j(N_j-k)/(2k)\le\sum_{\ell=1}^j p_\ell(m_\ell+m_{\ell+1})$ ([paper/layer_matching_capacity.md](paper/layer_matching_capacity.md)). The verifier checks all 255 hosts in [1,8], 5,360 core families, 12,180 pair cases, and 13,970 prefix cases. These constrain shells with repeated local independent cores above $k/2$, but leave the critical smaller-core regime open.

**Budget-aware separator-tree refinement:** At a decomposition node with separator $S_v$ and local independence budget $k_v$, count only the witness values actually realized by conflicts among maximum independent cores of the components. If their minimum palette size is $q_v$, the recursive path factor improves from $\rho(|S_v|)+|S_v|$ to $\rho(q_v)+|S_v|/k_v$, where $\rho(t)=\max(1,\lfloor(t+3)/2\rfloor)$. This gives a sharper conditional criterion for $|A|\le\exp(O((\log k)^2))$, but does not establish a universal bound on those path products. The exact finite audit checks every maximum-core choice and separator for all positive hosts in [1,8] ([paper/weighted_separator_tree_criterion.md](paper/weighted_separator_tree_criterion.md), [code/verify_budget_aware_separator_tree.py](code/verify_budget_aware_separator_tree.py)).

A further separator refinement tracks the number `e_v` of conflicts among each chosen core union, not just its witness palette `q_v`. Vertex deletion and Caro--Wei give the improved factor `theta_v = min(rho(q_v), 1+e_v/k_v, (1+sqrt(1+8e_v/k_v))/2)`, minimizing over maximum-core choices; the path loss becomes `theta_v+|S_v|/k_v`. The audit checks the corresponding exact integer inequalities in 8,112 core-family cases. This helps for sparse core-conflict graphs, but the dense case remains unresolved.

A triangle refinement applies the tagged-witness triangle theorem to the core conflict graph: its maximum degree is at most `q_v`, and its ordered triangles inject into triples of separator witnesses. Inverting the one-block theorem gives `K <= C k_v q_v/log(2+min(q_v,sqrt(k_v)))` for `q_v >= 1`, to be combined by a minimum with the palette and edge-count caps; `q_v=0` gives `K<=k_v`. This improves growing-palette cuts, but leaves repeated constant-palette cuts unresolved. The finite audit checks the degree and triangle-count premises, not the general analytic theorem.

For a single midpoint graph on `n` real labels with independence number at most `3`, the edge-sum coloring lemma gives `chi <= floor((m+3)/2)` when `m` midpoint values are active, hence `m >= 2n/3-3` ([full argument](paper/luna_constant_local_contraction.md)). This is a local palette bound only; it does not close the recursive separator path-product estimate.

For a cut with exactly one realized witness, the core conflict graph is a matching. If its core union has size K and the local budget is k_v, then K-2e <= 2k_v-K; consequently |B symmetric-difference (c-B)| <= 4k_v-2K. Thus near-maximal factor-two cuts force the union of component cores to be almost invariant under reflection about c/2, reducing this constant-palette branch to approximate-reflection rigidity. The audit checks this exact implication in 1,861 cases.
A separate reflection-period lemma shows that if one common core union is
reused at multiple such cuts, at most `1+8d` distinct centers can occur
with defect at most `d<=K/8`
([paper/reflection_center_rigidity.md](paper/reflection_center_rigidity.md));
finding this coherence along a path remains open. Its exact audit checks 255 sets, 2,837 candidate centers, and 419 error thresholds.

**Open Status:** Both the asymptotic dichotomy between polylogarithmic lower bounds and $\exp((\sqrt{8\log 2} + o(1))\sqrt{\log n})$ and exact upper bounds for $n_{\max}(k)$ at $k \ge 7$ remain open.

A finite mixed-radix obstruction to parity-based merging is also machine-checked: in the three-layer $K=1, L=4$ tower, the host contains $8$ and $10$ but not their sum $18$, despite a short kernel vector matching their parity difference ([MixedRadixParityCounterexampleStandalone.lean](proofs/MixedRadixParityCounterexampleStandalone.lean)).

## Visual Overview

### Visual Explainer Guides (`code/generate_educational_figures.py`)

![Primer: Sum-Avoidance and Doubling Breakdown](figures/primer_sum_avoiding_and_doubling.png)
*Why $M(A_7)=2$ via pair-sum collisions, how `CS43` partitions $A_{43}$ into 6 cliques forcing $M(A_{43})=6$, and how doubling + `oddBlock` ($K_{16}$) breaks $k^2+k+1=57$ at $k=7$ ($n=59$).*

![Ruzsa Multi-Scale Checkerboard D_d Explainer](figures/ruzsa_multiscale_checkerboard_explainer.png)
*Why a single sphere fails ($M(S) \ge |S|/2^d$ across orthants), how multi-scale checkerboard $D_d$ halves coset overhead via norm-drop $\Delta=2$, and verified crossovers ($D_5$ at $L=37$ in Lean, tight $D_d$, and $E_8$).*

![Post-Audit Asymptotic Landscape](figures/asymptotic_landscape_audit.png)
*Post-audit asymptotic map contrasting Beker's unconditional IMRN 2026 lower bound ($1/68$), unverified/conditional exponent candidates ($1/44$, $1/36$, $1/13$), Green's $(\ln n)^2$ Cayley/$k$-configuration wall, and Ruzsa's $\exp(\sqrt{8\ln 2 \cdot \ln n})$ construction.*

![Structural Barriers Guide](figures/structural_barriers_guide.png)
*Four verified obstructions blocking closure: `SepRuzsa(2,8)` relation-quotient & cone-ray calibration, $L=17$ separator routing & $4^d$ dense-shell runs, the Lean $K=1, L=4$ mixed-radix parity counterexample (`18 ∉ host`), and dense 4-cycle energy vs. sparse reflection matchings.*

![Empirical Frontier and Verification Architecture](figures/verification_and_horizon_map.png)
*Certified bounds and conflict-graph edge density across $n = 1 \dots 143$, alongside the 6-stage verification pipeline.*

### Comprehensive 3x3 Technical Atlas

![Erdős Problem #787 Visual Atlas](figures/erdos_787_all_figures.png)

*Unified 3x3 atlas summarizing conflict topologies, exact $g(n)$ thresholds ($k \le 6$), the $k \ge 7$ breakdown of $k^2+k+1$, verified witnesses ($n \le 143$), $D_d$/$E_8$ crossovers, and the earlier asymptotic summary (see the post-audit asymptotic landscape figure above for unverified `1/44` vs. unconditional `1/68` distinction).*

---

## Reproducible Verification

Run the full Lean 4 + C++ + Python/SAT verification suite from the repository root (`Lean 4.27`–`4.36+`, `g++` C++17, Python 3 with `numpy`, `scipy`, `python-sat`):

```bash
python verify_all.py
```

This runs six verification stages:
1. Compiles all 11 standalone Pure Lean 4 modules plus the pinned Mathlib-backed conditioned graph-count module (Lean 4.36.0), then audits registered theorem axioms.
2. Compiles and runs `verify_witnesses_143.cpp` across all `n = 1..143` witnesses, plus a negative tamper-rejection test.
3. Builds cross-platform `gordan_dll.cpp` (Windows `.dll` / Linux `.so`), runs `solve_k6_pos.py selftest` (strict exact integer Farkas checking, zero float fallback, exporting all certificates regardless of term count + `cd195` DRAT logs + tampered-certificate negative test), compiles/runs `k6_pos_solver.cpp selftest`, and independently verifies all `1,645,192` exact `k = 6` Farkas certificates in [data/k6_farkas_certs.jsonl.gz](data/k6_farkas_certs.jsonl.gz).
4. Compiles and runs all 5 lattice/template C++ executables with runtime bound assertions (`EXACT alpha <= k_bound`, `E_8` DP == theta formula).
5. Verifies algebraic doubling identities (`F_0..F_5`) and jump discriminants.
6. Runs `code/verify_ruzsa_calibration.py` to check finite Ruzsa relation-quotient and separator-tree calibration barriers.

Run selected checks when iterating. No selectors still means the full suite; `--lean-file` accepts a module path relative to `proofs/` and checks only that module:

```bash
python verify_all.py --lean-file ConditionedLowerBoundArithmetic.lean
python verify_all.py --lean-file analytic/Erdos787Analytic/GraphCount.lean
python verify_all.py --lean-file ThresholdsStandalone.lean --lean-file WitnessesStandalone.lean
python verify_all.py --stage witnesses --stage algebra
python verify_all.py --stage lean  # all Lean modules
```

Repeat `--stage` to combine stages. A `--lean-file` selector implies the Lean stage; if `--stage lean` is also present, the file selector narrows it to those modules. Stages and selected Lean modules can be combined.

To reproduce the full `k = 6` (`m_+ = 22`) certificate dump from scratch:

```bash
g++ -O3 -std=c++17 -fopenmp code/k6_pos_solver.cpp -o k6_pos_solver
./k6_pos_solver all --export-certs k6_all_certs.jsonl
python code/solve_k6_pos.py --verify-certs k6_all_certs.jsonl
```

Or with optional per-subcase PySAT `cd195` DRAT proof logging:

```bash
python code/solve_k6_pos.py all_waves --save-certs tmp/k6_farkas_certs.jsonl.gz --drat-dir tmp/k6_drat
```

## Directory Layout

- [paper/erdos_787_monograph.md](paper/erdos_787_monograph.md): Post-audit technical monograph.
- [paper/asymptotic_closure_synthesis.md](paper/asymptotic_closure_synthesis.md): Asymmetric peeling lemma (proof), `1/44` analytic sketch, Yao Zhi (`arXiv:2610.03750`) context, $D_d$/$E_8$/$\Lambda_{24}$ lattice results, and barrier analysis.
- [problems/](problems/): Full specification of the open asymptotic problem ([asymptotic_problem.md](problems/asymptotic_problem.md)).
- [proofs/](proofs/): 11 zero-`sorry` Pure Lean 4 standalone modules plus the Mathlib-backed analytic project at [proofs/analytic/](proofs/analytic/) (pinned to Lean/Mathlib 4.36.0).
- [data/](data/): Dual-verified exact witnesses for $n = 1..143$, complete `k = 6` exact integer Farkas certificate archive ([k6_farkas_certs.jsonl.gz](data/k6_farkas_certs.jsonl.gz), `1,645,192` certs), and [n100_bound_table.md](data/n100_bound_table.md).
- [code/](code/): Strict-exact SAT+Farkas solvers (`solve_k6_pos.py`, `gordan_dll.cpp`, `k6_pos_solver.cpp`), witness verifier, lattice executables, figure generator (`generate_educational_figures.py`), and 20 Python calibration/barrier verifiers.
- [figures/](figures/): 5 illustrated conceptual guides ([primer_sum_avoiding_and_doubling.png](figures/primer_sum_avoiding_and_doubling.png), [ruzsa_multiscale_checkerboard_explainer.png](figures/ruzsa_multiscale_checkerboard_explainer.png), [asymptotic_landscape_audit.png](figures/asymptotic_landscape_audit.png), [structural_barriers_guide.png](figures/structural_barriers_guide.png), [verification_and_horizon_map.png](figures/verification_and_horizon_map.png)), plus the 9 original publication figures and unified 3x3 visual atlas [figures/erdos_787_all_figures.png](figures/erdos_787_all_figures.png).

**Refined residual palette bound:** Applying the one-block triangle theorem to a forest-selected set $B$ shows that, if $N=|B|\ge4k^2$, its residual witness palette has $q\ge cN\log(2k)/k$. Thus a palette within a constant factor of this minimum forces $E_+(B)\ge N^3/(16Ck\log(2k))$ and a polynomial-BSG structured source subset; a palette larger by a polynomial factor either still yields such a subset or exports more colors to upper layers. The subset remains ambient-conflicted, so the global step is open ([paper/cross_layer_matching_rigidity.md](paper/cross_layer_matching_rigidity.md)).

**Ruzsa calibration barriers:** Finite relation-quotient and separator-tree calibration barriers are documented in [paper/ruzsa_relation_quotient_calibration.md](paper/ruzsa_relation_quotient_calibration.md) and [paper/ruzsa_separator_tree_calibration.md](paper/ruzsa_separator_tree_calibration.md), formalized in [proofs/RelationCalibrationStandalone.lean](proofs/RelationCalibrationStandalone.lean), and checked numerically by [code/verify_ruzsa_calibration.py](code/verify_ruzsa_calibration.py).
