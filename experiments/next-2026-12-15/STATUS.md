# Next-round status — Erdős #787, 15 December 2026 (Rounds 1–2)

Two rounds of parallel research (10 + 5 tracks) on top of the overnight
capacity program. Frozen 1/13 releases untouched; nothing published.
New Lean result: general-p Chang Theorem A formalized (`round2-chang-formalize/`).
Everything else is paper proofs / labelled numerics. **No unrestricted bound
improved; the main problem (asymptotic order of g) remains open.**

## Strongest new results

1. **Theorem A (general-p Chang), proved on paper and in Lean.**
   For arbitrary probability p on ℤ_M, every dissociated σ satisfies
   Σ_{γ∈σ}|p̂(γ)|² ≤ 2·log(MP₂), hence dimension ≤ C_Ch·ρ^{-2}log(2+MP₂)
   with **C_Ch = 2** (Track 1; Bernstein + Jensen + L² Cauchy transfer).
   Atom-mixture counterexample kills |S_τ| control but not the dissociated
   bound (worst ratio 1/(2ln 2) ≈ 0.72). Formalized zero-sorry in
   `round2-chang-formalize/ChangGeneral.lean` (standard axioms only);
   integration into the canonical tree is the remaining step.
2. **Low-D retention closed modulo W1–W3 + Theorem A** (Track 4):
   D_low ≤ D₀ + dense-hull hypothesis ⇒ W(F_t) ≥ 5N/16 > N/(8A²) at t_R,
   c₀=5/8 unchanged; losses Λ = L^d·Σ(2^dA)^k with d ≤ 128D₀²Δ.
   Dense-hull hypothesis does not follow from cheap steps (AP counterexample) —
   explicit hypothesis, weakened to Δ=o(λ/log λ).
3. **Lemma M refuted** (overnight Phase 1, confirmed Track 3 post-mortem);
   successor **ML3-min** isolated: retention for D_low>D₀ chains.
   Track 3's M′_cap dichotomy: proved for pure families; conditional
   theorem ML2+M′_cap+W1–W3 ⇒ T=O(log log N) for [N]-prefixes.
4. **New Cap-PR residue lemma** (R2-C): |X| ≤ Σ_ρ 2·min(N/(2s)+1, A(Y_ρ+1))
   excludes periodic/AP families reaching the gap regime, unconditionally.
5. **H_gap impossibility** (Track 2): block+homogeneous-backbone chains with
   a long block-free gap obey q_i ≥ 1/(32A), T ≤ 3log₂λ+O(1), T/t_R ≤ 1/4
   (modulo quoted §C lemma). Sidon/mesoscopic/AP routes to D*≈A³ closed
   except top-heavy GAP_d candidate G1′′ (α bound heuristic only).
6. **Transfer barrier** (Track 9): 14/13 is forced by the transfer shape
   given Config threshold exponent 13; all transfer losses constant-level.
   **E=13 intrinsic to frozen architecture** (R2-B): d₀=9216k² forced solely
   by gram-pivot (1/√d sharp); Row reroute via increment569 gives k⁶H⁶ fresh
   (E unchanged, C2/G2k saturate). Named next problem: collective pivot lemma.
7. **Exact computation** (Tracks 7 + R2-E): unrestricted g thresholds
   reproduced to n=64 (3@8, 4@14, 5@22, 6@32, 7@44, 8@60, 9@78, 10@98);
   SYM/POS optima are interval core+shell+endpoint, low-D (1.57–1.92),
   anti-Sidon; POS128 staircase M ≈ 2.87+n/6 (best-found, optimality
   inconclusive — all CEGIS k−1 decisions timeout). No host below g(n);
   chains from extremal hosts no better than intervals.

## What remains open (smallest inputs)

- **ML3-extract′** (= ML4 in whole-set residue form): W≤thr ∧ D_low>D₀ ∧
  metric conditions ⇒ ∃s ≤ n/(4A) with B_s(F,A) < 2n. Equivalent to
  retention modulo low-D theorem. Cap-PR is the first step; combined-class
  strengthening needed (two-AP shape borderline).
- **Intermediate-D\* realizability** outside H_gap: G1′′ top-heavy GAP_d
  (D≈A³, W≈N/A⁵ candidate; α upper bound missing — Sidon union bound gives
  only λ^{5.1} ≫ A), ℓ≪A extractions, G3 D* vs D_unif for arbitrary layers.
- **Collective pivot lemma** with weakened Z-target (collision margin
  tolerates log(1/Z) ~ 2Lk²): the only identified route to E<13.
- **Theorem A integration**: move ChangGeneral.lean into the canonical tree
  as a registered module; then low-D retention becomes Lean-formalizable
  (W1–W3 formalization is the next chunk).
- **Literature corrections E1–E8** (Track 10) pending application to the
  frozen candidate paper by decision of the author (candidate untouched):
  Beker now IMRN 2026(20) rnag235; "+o(1)" sign error in inherited text;
  Sanders log₃ base; Ruzsa precise form ∀c>√(8log2); **no primary source
  states an exp(Θ(√log n)) lower conjecture** — square-root scale is this
  project's hypothesis, not literature.

## Verdicts by track

| Track | Verdict | Key file |
|---|---|---|
| 1 Chang | Bound TRUE, C_Ch=2 (paper) | track1-chang/CHANG.md |
| R2-A Chang formalize | **Lean-proved, zero sorry** | round2-chang-formalize/ChangGeneral.lean |
| 2 Intermediate-D | No refutation; H_gap impossibility (mod RB) | track2-intermediate-D/INTERMEDIATE-D.md |
| R2-D Mesoscopic | G1/G2/G3 closed except G1′′ open | round2-mesoscopic/MESOSCOPIC.md |
| 3 Lemma M successor | M′_cap open; ML3-min ≡ retention | track3-lemmaM-successor/LEMMA-M2.md |
| R2-C ML3 | Cap-PR proved; exact gap ML3-extract′ | round2-ml3/ML3.md |
| 4 Low-D close | Closed modulo W1–W3 + Theorem A | track4-lowD-close/LOWD-CLOSE.md |
| 5 Upper constructions | None earned; barriers T1/T2/T3 proved | track5-upper/UPPER.md |
| R2-B Threshold | E=13 intrinsic; Row k⁶ reroute (E unchanged) | round2-threshold/THRESHOLD.md |
| 6 Conditional implication | Blocked at extraction E3 (EXT false in general) | track6-conditional-implication/IMPLICATION.md |
| 7 Computational | Exact g to n=24 (SYM); POS64 inconclusive | track7-computational/COMPUTATIONAL.md |
| R2-E Larger-n | Exact thresholds to n=64; POS staircase; no sub-g host | round2-computational/COMPUTATIONAL2.md |
| 8 Beker audit | 181 not the loss; s=13 intrinsic; Eq.(3) unformalized bulk | track8-beker-audit/BEKER-AUDIT.md |
| 9 Transfer | 14/13 forced by shape given E=13 | track9-transfer/TRANSFER.md |
| 10 Literature | Primary-verified; E1–E8 corrections; no successor bounds | track10-literature/LITERATURE.md |

## Recommended next directions (ranked)

1. Integrate ChangGeneral into canonical tree (registered module) — unblocks
   formal low-D retention once W1–W3 are formalized.
2. ML3-extract′: combined-residue-class strengthening of Cap-PR.
3. Collective pivot lemma (weakened Z-target) — only identified E<13 route.
4. G1′′ α upper bound or impossibility (multiscale tile proof).
5. Larger-n computation only with new solver ideas (CEGIS at k−1 timed out
   uniformly; POS staircase theory check via Track 5 barriers).

## Round 3 addendum (2026-12-15)

- **R3-A Integration:** ChangGeneral (Theorem A) and W1 (Motzkin-Straus) integrated as Sub570ChangGeneral/Sub571W1, registered, built, selected-verify PASS; main @ a6f236e (pre-addendum).
- **R3-B ML3-extract':** REFUTED as stated (k-AP union family, modulo quoted PNT); ML3 two-AP formula corrected (B_s ~ n+2sA, not 2n+2sA). ML3-min still open; gap = simultaneous multi-modulus capacity / chain history.
- **R3-C Pivot:** blocked at averaged pinned Lemma M (pointwise false, spike rows); PIVOT' exponent k^2/d sharp (spike), d>=2 necessary; conditional E->9 floor. Downstream tolerance proved (m_min unchanged).
- **R3-D G1'':** literal candidate impossible (proved); improved candidate open at Lemma TOP (top-density per dyadic tile); retention not refuted.
- **R3-E POS theory:** staircase M=ceil(t/2)+3 proved for 1-endpoint family; dyadic levels beat it (n=400: 30<70); ****M_pos(n)=O(sqrt(n)) proved**** upper bound, Theta(sqrt(n)) conjectured (lower bound open); rho<2 dyadic refuted (mod-4 obstruction).

Smallest remaining inputs: ML3-extract' successor (simultaneous multi-modulus), averaged pinned Lemma M (pivot), Lemma TOP (G1''), dyadic exact M formula + Omega(sqrt(n)) positive lower bound, W2/W3 formalization. No unrestricted bound improved; main problem remains open.

## Round 4 addendum (2026-12-15)

- **R4-A Multi-modulus:** simultaneous heavy/spread Theorem M proved for AP/mixed-covered targets; ML3-EXTRACT refuting family is one-step unreachable from ANY source. Union-W formula W<=(sum W_i^{1/3})^3 (upper bound; interleaved APs W=Theta(k^2 n)). Remaining gap ML3-mix-extract (tight mixed cover existence); pure AP-cover extraction refuted (mixed family).
- **R4-B Pivot Lemma M:** REFUTED as stated (random-sign/B0 families; M2 for d<k by tensor family; suggested invariant false at |A|=2). Erratum: PIVOT S4.1 EF^{2k}<=2 false. Corrected target M'' (per-insertion ratio) equivalent to PIVOT' step; spike/tensor saturate Lambda=Theta(k^2/d); d>=2 necessary. Conditional on M'': E=2a+9, infimum 9. Unconditional E=13.
- **R4-C W2/W3 formalized:** Sub572W2W3 integrated+registered+selected PASS (zero sorry). W2: W<=A^2(1+sqrt|Y|)^2 <=4A^2|Y| (doubling-injectivity hyp flagged, necessary in general), |X|<=W<=|X+X|. W3 full (quartic expansion perturbation; sum over F+F-F = W). W1-W3 now ALL Lean-checked.
- **R4-D Lemma TOP:** literal TOP FALSE (density cap >1 impossible; proved + CP-SAT). TOP-weak PROVED (central-box alteration, density ~2^{-s}/A, opposite 2-exponent). Repaired TOP-log open exactly at Freiman counting step (mu(C,B)/|Mid(C)|: proved >=(|C|/|Mid(C)|)/(4B), conjectured ~(log|C|)/B). TOP=>budget impossibility invalid as written (coverage+cap). Thm M does NOT imply TOP-log (dyadic laminar escapes coprime transversality); heavy/spread skeleton gives TOP-weak only. Improved G1'' candidate: alpha<=A OPEN.
- **R4-E POS lower:** dyadic exact formula M=c/4+J+2 PROVED (99 cases + clique partition proof); greedy recursion gives M_pos(n)>=log2(n+1) unconditionally; Omega(sqrt(n)) reduced to potential (*) S_i+R_i<=2i^2-2i (tested 301 hosts, max excess 0; stronger forms refuted by explicit hosts). No o(sqrt(n)) family among 392 candidates; Theta(sqrt(n)) conjectural.

Smallest remaining inputs now: ML3-mix-extract (tight mixed cover), averaged pinned ratio M'' (pivot), TOP-log Freiman counting (#U with |Mid(U)|<=KB), potential (*) slack-carryover lemma, W1-W3+Chang already Lean (retention formalization next chunk). No unrestricted bound improved; main problem open.

## Round 5 addendum (2026-12-15)

- **R5-A ML3-mix-extract:** REFUTED statically (k-AP + random interval blocks family, modulo PNT+Bernstein); every loss variant Lambda>1 insufficient, tight form false statically. ML3-min survives only via reachability/stronger capacity. Two-AP B_s corrected to ~n+2sA (factor-2 double-count in ML3).
- **R5-B Pinned ratio M'':** REFUTED for d<k (quotient collision: Row equality + G2k vacuous yet insertion ratio 0; no size hypothesis saves it). Open for d>=k (pointwise proof for B<=1; no violation in searches). Conditional E infimum corrected 9 -> 11 (d>=k restriction); R4 even-d0>=2 claim withdrawn. Unconditional E=13.
- **R5-C TOP-log:** as stated FALSE (singleton B=|C|/2 perfect matching, mu=1). Repaired regime B/|C|->0: necessity open at APH (growing-k quantitative Szemeredi/AP-hitting, not supplied by known forms); sufficiency open at FD (per-GAP large deviation); union-bound Freiman route provably dead (interval-block subsets). Even granting TOP-log-S, G1'' gets alpha ~ A^{3/2} polylog, not <=A.
- **R5-D Potential (*):** REFUTED (explicit Low/High/Difference family, P_i >= i^3/27; no quadratic S_i+R_i potential). Corrected cell potential (**) Sigma c_j <= C(i,2) conjectured, tested 312 hosts, top-band case proved; conditional Omega(sqrt(n)) with constant sqrt(2) matching dyadic. Open at charging step |N_{i+1}| <= q_{i+1}+E_i.
- **R5-E Retention formalized:** Stage 1 (abstract implication) + Stage 3 (Chang span glue, d<=128D0^2 log(2+MP2)) Lean-proved zero-sorry, integrated as Sub573Retention (built+selected PASS, main 737f688). Concrete branch construction (G2a-d: character sqrt roots, arc covers, branch midpoint lemma, maximal independent domination) + Fourier tail/main osc (G1) + Z->ZMod transfer (G3) remain interfaces.

Smallest remaining inputs now: simultaneous multi-modulus reachability form of ML3-min; M''_{d>=k} transfer+resummation (pivot); APH/FD (TOP-log repaired); cell-potential charging step (**) for Omega(sqrt(n)); Stage-2 branch construction (retention formalization). No unrestricted bound improved; main problem open.

## Round 6 addendum (2026-12-15)

- **R6-A ML3 reachability:** pullback invariant (RP) per modulus proved (closed recurrence, iterated min bound); Thm M+ two-mode capacity (crude mode new); MIXEXTRACT family one-step unreachable from EVERY source (crude mode rho_crude->0). Dyadic periodic/Cantor excluded via (RP)+window (density N^-gamma << A^-8). Two-level family F^2lvl satisfies (i)-(v)+(RP) but NO cheap predecessor found (all candidates certified not cheap). Exact gap: ML3-reach-extract = HCap (average-D-degree bound sum_{x in P}deg_D(x) <= |P|N/A^7, currently off by sqrt(A); eps ~ A^{-1/2} >> 1/A). Backward heavy propagation directionally wrong; telescoping over moduli refuted (k-AP countermodel satisfies (RP)+(i)-(v)).
- **R6-B Pinned M'':** M''_{d>=k} REFUTED at d=k (column-cover: Row_d equality, C2/G2k pass, ratio 0; minimal k=d=4, v=9/8). Threshold alpha*=2/(2-ln2)=1.53039... (G2k binds): refutation extends d<=D_k, D_k/k->alpha*. M''_{d>=alpha k} (alpha>alpha*) OPEN at transfer-of-coverage (sum q_i=1 all ANOVA orders; marginals cannot detect). Conditional E infimum 2alpha*+9 ~ 12.06 (was 11); literal a=1/E=11 withdrawn. Unconditional E=13.
- **R6-C TOP-log:** APH FALSE (digit construction: Y0={some base-q digit=0} hits every k-AP at density ~(log M)/(k log k), ratio ~1/log q ->0; no AP-only proof of TOP-log-N). Necessity for arbitrary U open at (NEC); fractional cap 1/B proved. FD-spec bounded-D sufficiency proved modulo quoted Bernstein/Hoffman/Green-Ruzsa (per-GAP spectral LD); naive union bound provably dead (interval blocks); intermediate-D strata (FD-INT) open. Exact mu table filled (OPTIMAL B=2 all N, B=3 N=16,32; brackets B=3 N=64 [47,61], B=4 N=64 [18,50]). G1'' alpha<=A follows at NO phi >= c/B (needs phi<=q0=o(1/A), contradicting Turan) - refutation needs (NEC-corner).
- **R6-D Cell charging:** charging step REFUTED (proved): smallest clean host n=268 greedy k=21, excess +37 at step 20->21; single-layer construction proved excess ~s^2/6, ratio sum c/C(k,2)->4/3; depth-2 ratio ~0.049 t^4 suggests no fixed-degree polynomial potential. (**) (C-cell) (★T) all false as stated. Descending-greedy cell route to Omega(sqrt(n)) DEAD (statement itself open; refuting hosts have large M via other sets).
- **R6-E Retention Stage 2:** G2a-G2d PROVED in Lean (sqrt characters via doublingEquiv.symm, arc/branch covers with 2^d branches, branch midpoint lemma, domination discharge of hrec; main theorem boxCard_recurrence_of_sqrt_branches from odd M + hQ + alphaMid<=A). G1: Fourier tail tauD*<=1/8 PROVED in Sub573 conventions; main oscillation reduced to hrep (Sub572 psiAt identification) + hbase/hsmall (Lambda0 phase delta0<=1/(8D|Lambda0|)) hypotheses. Integrated as Sub574RetentionStage2 (built+selected PASS, main f13137f).

Smallest remaining inputs now: ML3-reach-extract/HCap (average-D-degree, off by sqrt(A)); M''_{d>=alpha k} transfer-of-coverage; (NEC)/(FD-INT) for repaired TOP-log; correct potential beyond cell-counting for Omega(sqrt(n)) (depth-2 t^4 obstruction); retention interfaces G1 (hrep/hbase) + G3 (Z->ZMod transfer) + G5 (hull star). No unrestricted bound improved; AUD-08/ML3-min open.

## Round 7 addendum (2026-12-15)

- **R7-A ML3 reachability:** pullback invariant (RP) proved per-modulus; Thm M+ two-mode capacity (crude mode new via largest-gap); MIXEXTRACT family unreachable from ANY source (crude rho->0); dyadic/Cantor excluded via (RP)+window. ML3-min OPEN at ML3-reach-extract = HCap (average-D-degree bound off by exactly sqrt(A)).
- **R7-B Pinned M'' (d>=alpha k):** REFUTED at d=k (column-cover, ratio 0); threshold alpha*=2/(2-ln2)~1.5304 exact (G2k binds); transfer-of-coverage (TC1+TC2) open, no counterexample at d>=alpha k in exact searches; conditional E infimum ~12.06. B<=1 and uniform-mu_A subcases proved.
- **R7-C TOP-log repaired:** (APH) FALSE (digit construction, density ~(log M)/(k log k)); (NEC) open with exponent beta in [0,1] undetermined (AP+subcube cap beta=1; first-moment cap 1/(2B-1)); (FD-INT) open (container union provably dead beyond bounded D; needed per-GAP rate growing in internal D). G1'' min-hit route DEAD (proved incompatibility Turan vs q0). Exact mu: (64,4) improved [18,50]->[33,50].
- **R7-D Cell potential:** charging step REFUTED (+37 excess, n=268 host); (**) (C-cell) (starT) false; greedy-cell route to Omega(sqrt(n)) dead (statement open). Corrected (star-star-alpha) Sigma c_j <= C(alpha,2) conjectured, tested; BC1+BC2 would give n<=C alpha^2 but BC2 refuted. No o(sqrt(n)) family found.
- **R7-E Retention Stage 2/3 (Lean):** G2a-G2d branch construction PROVED (Sub574 integrated); G1a hrep PROVED exactly (no conversion factor), G1b assembly modulo hcover/hrec-shape/hloss interfaces; G3 Z->ZMod transfer PROVED (sharp 2(hi-lo)<M; alphaMid want M>2R0 flagged); G5 hull (star) analytic chain PROVED (exists_eventually_hstar under Delta=o(lambda/log lambda)). Integrated Sub575RetentionStage3 (built+selected PASS). Remaining interfaces: hcover (arc-index from real lifts), hrec inBranchArc<->inArcC bridge, hloss numeric (star) from G5 instantiation, G4 D_low attainment phrasing.

Smallest remaining inputs now: ML3-reach-extract/HCap average-D bound (sqrt(A) gap); M''_{d>=alpha k} compensated transfer (TC1+TC2); (NEC) arbitrary-U + (FD-INT') per-GAP rate (TOP-log repaired); Sigma c_j <= C(alpha,2) collision charging for maximum independent set (POS); retention interfaces hcover/hrec-bridge/G3-instantiation/G5-hull-hypothesis. No unrestricted bound improved; AUD-08/ML3-min open; main problem unsolved.

## Round 8 addendum (2026-12-15) — reachability

- **Triage POS:** universal Omega(sqrt(n)) for positive hosts REFUTED (Ruzsa layered construction verified line-by-line: M(H_d)<=16d.2^d+1=o(sqrt(n_d)), n_d>=9^d; d=2,3,4 enumerated, d=16 inequalities ratio 0.39). Route retired; width-restricted variants survive with explicit hypotheses. Dyadic O(sqrt(n)) upper bound no longer sharp universally.
- **Track A LG-extract audit:** Thm LG + HCap(F^2lvl) survive verbatim (backbone inside F, |U|/n in [1-16A^{-1/2},1]). HCAP S7 inference FAILS under overcovers (explicit wasteful-cover refutation). Corrected summed local bound PROVED (necessary only): |X-(U union D)| <= sum_G A(1+sum_i T_i(|G|)) = A*Gamma*(1+Ak^2) + A^2(N-|D|)/2 * sum_{i!=j}1/(p_ip_j). Sharp restoring condition |U|<=n. MIXEXTRACT tight split non-vacuous (margin ~A^4); AP-only vacuous as expected.
- **Track B thinned AP:** all claims verified whp with corrections (alpha bound endpoint loss actually 0; D_low route via disjointified components E_unif(F)<=C_E/(k^2 n); RP all moduli via some p_j not dividing m). Static (i)-(v)+(RP)+genuine cheap predecessor X=U (alpha=o(A), ratio 3) simultaneously satisfiable - static test does not preclude F. NOT a chain from [N], NOT ML3-min refutation. S7 display flaw separated (pool form is the real hypothesis).
- **Track C recurrence (MAIN):** AP recurrence b(i,r)<=A[1+b(i+1,r)+(k-r)b(i,r+1)] PROVED (U-partner flaw resolved by inducing on F_i minus U; selected-prime U-midpoints vanish on nontrivial cells; p=2 fails). Exponent corrected: 7/32 (exact B params; 4/19 was rounded), sharp for recurrence; dyadic scaling via 2^t clearing PROVED. General masks: weighted recurrence with w_j(S)=max_tau |{a in R_j: a=tau mod gcd(Q_S,m_j)}| PROVED (odd moduli; arbitrary moduli via doubled cells mod 2m_j at factor-2 cost); laminar dyadic collapse Q_S=2^max. Extraction certificates: MIXEXTRACT exists, F^2lvl AP-only fails but AP+coarse-mask succeeds, reachable hybrid provably none (soundness). ML3-min OPEN at LG-extract (certificate existence from (i)-(v)+(RP)).
- **Track D TC:** TC1+TC2 shortcut REFUTED (cap-invariant Jensen collapse ((1+o(1))/L)^m while true ratio=1; p=6k also violates stated cost condition). Sequential exposure: R>=delta^m . m_m proved; mass>=eta'>0 in uniform/singleton subcases; general exp(-O(m)) equiv open SEQ survival estimate. Exponent audit: E(a)=2a+9 exactly for a<=2 (G2k crossover at a=2); d>=alpha k is coefficient (a=1) so conditional infimum E=11 (R6 12.06 withdrawn as conflation); sole blocker at a=1 is pivot.

Smallest remaining inputs now: LG-extract certificate existence from (i)-(v)+(RP) (Track C extraction theorem); SEQ survival estimate (TC successor); (NEC)/(FD-INT') TOP-log repaired; cell-potential successor beyond (**) (charging dead); retention interfaces hcover/hrec-bridge/G3-instantiation/G5-hull. No unrestricted bound improved; AUD-08/ML3-min open; main problem unsolved.
