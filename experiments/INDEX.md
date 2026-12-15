# Experiments index — Erdős #787 (DRAFT for canonical `experiments/INDEX.md`)

_Draft prepared 2026-12-14; install only after Phase 3 integration approval.
Content follows the canonical layout proposed in `MIGRATION-PLAN.md`:
`experiments/audit/…`, `experiments/construction/…`, `PROOF_STATUS.md` at
repo root, `releases/` pointers only (frozen releases stay siblings).
Evidence paths below are relative to that canonical layout._

**Format:** ID | track | question | verdict | evidence path | next step.
**Verdict vocabulary** (template `EXPERIMENT-TEMPLATE.md`): proved on paper /
Lean checked / conditional / refuted / numerical evidence only / inconclusive
(/ reproduction failed, none recorded). Historical Lean-program entries are
grouped by era; the full per-entry record remains in `PROOF_STATUS.md`
(index of record) — this index points to it, it does not replace it.
**Do not repeat a refuted approach without new evidence** (cite the prior
refutation). _Corrections folded in:_ Cantor is **k=11 with seven varying
coordinates** (pattern-counting bound `α ≥ 128` for the top rule at
`k=11, m=683`; exact α = 71 at `k=7, n=128` and 133 at `k=8, n=256`, uniform
step 0, CP-SAT optimal — construction STATUS §§4.7, 6, not “k=7”); terminal
milestone is **`log N / log²(2K) → ∞` including terminal cost**
`a_{L-1}=|F_{L-1}|` (construction STATUS Verdict + §§1, 5).

## Historical Lean program (grouped from `PROOF_STATUS.md`; pointer, not replacement)

| ID | track | question | verdict | evidence path | next step |
|---|---|---|---|---|---|
| HIST-00 | historical | Interval-host stage (`Sub201FinalG.final_lower_bound201`, host `[1,n]` only, explicit `1/204800`): bound at the interval host? | Lean checked | `PROOF_STATUS.md` §2 (interval host only; does not lower-bound `g(n)=min_A M(A)`) | Historical milestone only; arbitrary-host form is HIST-05. |
| HIST-01 | historical | Foundations → Schrijver/Prop 8.10 chain (dyadic chains, SS51, Ex. 7.3, Prop 8.10 explicit constants): does the local chain close under named interfaces? | conditional | `PROOF_STATUS.md` (entries e.g. “Prop 8.10 proved modulo three named inputs”, “Explicit-constants Prop 8.10 integrated”); selected notes → `experiments/historical/` | Interfaces progressively discharged; see PROOF_STATUS per-entry record. Do not reuse refuted forms (HIST-03). |
| HIST-02 | historical | KM input assembly (`KmInputs269/270`, rank-1 fields, `RelTransfer264`, successive minima): can the Kelley–Meka input be assembled unconditionally? | conditional | `PROOF_STATUS.md` (KM assembly entries; “Minkowski II draft (Henk counting) UNCOMPILED — error sites recorded”, do not integrate until EXIT 0) | Exact Minkowski II formalization was the remaining item at that stage; final endpoint superseded this route (HIST-05). |
| HIST-03 | historical | Statements as stated: `hRank1Needed269`, `L2Sampling265` (Sub299 form), `hB1ss51`, `(iii-V)` — usable verbatim? | refuted | `PROOF_STATUS.md` (“`hRank1Needed269` FALSE as stated”; “`L2Sampling265` as stated in Sub299 is FALSE for small `C0`”; “`hB1ss51` field proved modulo `(Dbl)`/`(Eta)`”; “`(iii-V)` weighted bound modulo `(iii-W270)`”) | **Do not reuse as stated.** Amend/weaken only with new evidence; cite refutation when revisiting. |
| HIST-04 | historical | Sanders/KM completion attempts (one-step/tree reductions, prime supply `log X₀(r)=O(r log r)`): can the endpoint be reached this way? | conditional | `PROOF_STATUS.md` (“Effective prime supply: `log X₀(r)=O(r log r)` explicit”, total loss `D^21`) | Superseded by HIST-05 chain; keep explicit prime-supply constants if revisited. |
| HIST-05 | historical | 1/13 endpoint, Sub569 chain: unconditional arbitrary-host bound `c·(log n)^(14/13)/(loglog n)^(22/13) ≤ g(n)`? | Lean checked | `PROOF_STATUS.md` §Sub569 chain (`RootStep569.endpoint_unconditional569`, 16 modules, full `verify_all.py` PASS); frozen refs → `releases/` pointer to sibling `erdos-787-1-13-release-candidate/{THEOREM.md, source/Audit787.lean, verification/}` (commits e12d871/c3ae0b4, see CURRENT_STATUS R1) | Frozen — never modify. New work starts from AUD/CON tracks, not by reopening this chain. |

## Audit track (2026-12-14, `experiments/audit/`)

| ID | track | question | verdict | evidence path | next step |
|---|---|---|---|---|---|
| AUD-01 | audit | Local bound (1)–(3) (Turán → random neighbourhood → extraction): does `B ≤ 2^23 a^6 (m/d)^4` hold? | proved on paper | `experiments/audit/STATUS.md` §B; `experiments/audit/verify_constants.py` (constant exact, §B) | Restricted-chain only; do not formalize as unrestricted route. |
| AUD-02 | audit | Beker v2 Thm 3.1 + Lemma 4.3 pullback as used in (1)? | proved on paper | `experiments/audit/STATUS.md` §B (“Verified verbatim” from arXiv html v2) | None — verified source input. |
| AUD-03 | audit | Plünnecke difference step `|2R−2R| ≤ B^4 r` from difference bound? | proved on paper | `experiments/audit/STATUS.md` §C (theorem true; draft sketch incomplete); frozen Lean wrapper `card_two_nsmul_sub_two_nsmul_le_of_doubling` (`TuranConflict.lean:361`) read in frozen source | Reuse frozen wrapper; never feed difference bound to sumset lemma (`:8507`). |
| AUD-04 | audit | 43-power bound (4) from frozen Config? | conditional | `experiments/audit/STATUS.md` §C (stands as implication conditional on paper proof of (3); not Lean-proved; constants verified; vacuous at `t≈(log N)^3`) | Only useful with Lemma M resolution; not an unrestricted improvement. |
| AUD-05 | audit | Telescoping (5) record-drop bound? | proved on paper | `experiments/audit/STATUS.md` §D (stands after enlarging `C`, `4hL`→`8hL` + absorbed terms; restricted-chain only) | Restricted-chain only. |
| AUD-06 | audit | `RANDOM-THINNING.md` §§A–D (initial segment `Θ(log log N)`, §C obstruction `α ≥ c/p`)? | proved on paper | `experiments/audit/STATUS.md` §F (stands in full incl. §B union bound and §C obstruction) | Initial segment only — terminal cost unpaid (see CON-10). |
| AUD-07 | audit | Energy/max-multiplicity decay for multistep halving (`ρ_{i+1} ≤ θρ_i`)? | refuted | `experiments/audit/STATUS.md` §H.2 (hybrid block+random counterexample: `ρ` stays `Θ(1)` across a fully cheap halving step) | **Do not repeat** naive energy/maxrep decay. |
| AUD-08 | audit | `O(log log N)` halving steps with `aᵢ ≤ C log³(2N)`, ratios in `[1/4,1/2]`? | inconclusive | `experiments/audit/STATUS.md` §§H.1, H.3 (first-exit lemma proved but `(1)/(2)/(4)` lose by `A^68`/`t^13`; net recurrence weak by `A/4` per level) | Resolve via AUD-09 (Lemma M) or a construction beating `O(log log N)`. |
| AUD-09 | audit | Lemma M (two-step spread-or-block dichotomy), exact statement §H.4? | inconclusive | `experiments/audit/STATUS.md` §H.4 (open; one-step version refuted by AUD-07; full-hull/fixed-trim decay false) | **Next smallest unresolved lemma.** Prove, or exhibit verified family with `T/log log N → ∞` (ratios `[1/4,1/2]`, `aᵢ≤Cλ³`). |

## Construction track (2026-12-14, `experiments/construction/`)

| ID | track | question | verdict | evidence path | next step |
|---|---|---|---|---|---|
| CON-00 | construction | Uniform thinning control on `[N]`: how does `α_lb` scale in `(λ,p)`? | numerical evidence only | `experiments/construction/STATUS.md` §§3, 5 (fit `α_lb ≈ 0.79 λ^1.77 p^−0.57`; predicted `Cλ³` crossing after `O(log log N)` steps; proved §C mechanism quoted, regime `N ≫ λ⁶` never reached) | Baseline for all comparisons; smaller `p`-exponent would evade fit. |
| CON-01 | construction | Popular-top rule: does selecting top multiplicities beat uniform? | refuted | `experiments/construction/STATUS.md` §§4.1, 6 (proved slab obstruction; exact α=168 at `N=500`, CP-SAT optimal; `α_lb=2668` at `N=8000`) | **Do not repeat** top-`m` selection on intervals. |
| CON-02 | construction | Popularity-weighted `rep^γ` (`γ=1,2`): scaling advantage? | inconclusive | `experiments/construction/STATUS.md` §4.2 (worse at step 0: 127/336 vs 42; later steps heuristic-confounded; `N=500` exact 36 vs uniform ∈[31,59], no separation) | Revisit only with exact α at ≥2 `λ` values. |
| CON-03 | construction | Whole-block correlated thinning (blocks `B=8/32/128`)? | refuted | `experiments/construction/STATUS.md` §4.3 (proved gap mechanism `α ≥` largest gap run; monotonically worse with `B`: 86<250<797 at step 0) | **Do not repeat** whole-block selection. |
| CON-04 | construction | Periodic/residue thinning (periods `S`, density 1/3)? | refuted | `experiments/construction/STATUS.md` §4.4 (proved odd-modulus obstruction; `S=63`: `α_lb=825`, `S=125`: 548 at step 0; even `S=16`: 1810 at step 1) | **Do not repeat** periodic/residue thinning. |
| CON-05 | construction | Nested shared thresholds across layers? | numerical evidence only | `experiments/construction/STATUS.md` §4.5 (steps 0–2 track control; step 3 ratio leaves `[1/4,1/2]`, decay accelerates) | No gain shown; revisit only with new mechanism. |
| CON-06 | construction | Stratified (low-discrepancy) sampling (`B=16/64`)? | numerical evidence only | `experiments/construction/STATUS.md` §§4, 4.6 table (indistinguishable from uniform) | None — no effect at tested sizes. |
| CON-07 | construction | Solver-greedy adaptive hitting (target 30/45)? | numerical evidence only | `experiments/construction/STATUS.md` §4.6 (best correlated rule ~1.5–2×, ≤~1 step; false successes exhibited: internal success vs final `α_lb=60`) | Follow-up: CP-SAT exact-α feedback at `N=32000–128000`, ≥2 `λ` values. |
| CON-08 | construction | Structured `F₀` (interval / periodic blocks / clusters / random-density / Cantor)? | refuted | `experiments/construction/STATUS.md` §§4.7, 6 — **corrected:** Cantor `k=11`, seven varying coordinates (fix 4, vary 7; 128-point subcube), top-rule `α ≥ 128` at `m=683` by pattern counting (`rep=2^{w-1}`, `w≥9` + 440 of `w=8`); exact α = 71 at `k=7` (`n=128`) and 133 at `k=8` (`n=256`), uniform step 0, CP-SAT optimal; any-`Y` Turán bound at `k=11` only `α ≥ 17`. Interval best (numerical) | **Do not repeat** Cantor top-rule; interval remains best tested `F₀`. |
| CON-09 | construction | Multi-coordinate product chains (product-`Y`, rotation, global `Y`)? | refuted | `experiments/construction/STATUS.md` §4.8 (proved slice bound `α ≥ n/Kⱼ`; parity: integral pool of `{0,1}^10` empty; global `Y` worsens with `d`: 58→96→172) | Product rotation ruled out as tested; slab-union `Y` designed on paper, not run. |
| CON-10 | construction | **Terminal-cost milestone:** completed family (incl. compulsory `a_{L-1}=|F_{L-1}|`) with `log N / log²(2K) → ∞`, `K=Σaᵢ`? | inconclusive | `experiments/construction/STATUS.md` Verdict + §§1, 5 (not met by any tested family; control ratio from recorded `α_lb` decreases 0.203→0.165, `N=500→128000`; true `K` larger incl. terminal steps, so true ratios smaller) | Construct family beating `log N / log²(2K) → ∞` incl. terminal cost (see CURRENT_STATUS A5.2), or prove Lemma M obstruction (AUD-09). An unfinished last layer is never free. |

All 8 extracted instance certificates re-verified (independent **and**
`Y ⊆` distinct-pair pool) — `experiments/construction/STATUS.md` §7,
`experiments/construction/results/verification.json`. Heuristic α values
underestimate exact α by ~15–35% (failures conservative, successes weak) —
STATUS §§2, 6. Two mid-run implementation bugs (block-boundary shuffle,
product column-sort) were found, fixed, affected runs redone, disclosed in
STATUS §7. **Neither milestone (beating `O(log log N)` steps, or the
terminal-cost milestone CON-10) was met by any tested family.**

## Overnight 2026-12-15 (`experiments/overnight-2026-12-15/`, see its STATUS.md)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| OV-01 | Lemma M refutation | Hybrid blocks+backbone family vs Lemma M (audit §H.4) | **Refuted as formulated** (paper proof; A–F verified, D corrected to hit-prob q) | `overnight-2026-12-15/phase1-lemmaM/REFUTATION.md` | AUD-08 still open; do not reuse Lemma M form |
| OV-02 | Capacity W1–W3 | Weighted energy lemmas (exact constants) | **Proved on paper** (W1 = 1/A exact; W2 as proposed; W3 incl. endpoints; Σψ=W ambient-group correction) | `overnight-2026-12-15/phase2-capacity/CAPACITY.md` | Feed low-D retention (OV-04) |
| OV-03 | Capacity calibration | W on intervals/Sidon/products/towers/hybrid | Numerical + exact brackets; W tracks \|F+F\| ∈[0.618,0.990]; block-concentration refuted | `phase2-capacity/results/` | Intermediate-D* families |
| OV-04 | Fourier/Bohr propagation | Backward recurrence + ψ constancy → retention (R) | Recurrence/tail **proved** (τ=1/(8D) exact); low-D* retention **conditional** on general-measure Chang (quoted, unverified) | `phase4-fourier/FOURIER.md` | Verify Chang bound w/ explicit constants |
| OV-05 | Adversarial constructions | Defeat capacity retention with genuine chains | **Not defeated** by any family (backbone-floor tension T/t_R ≤ 1/4 for hybrid mechanism) | `phase5-constructions/CONSTRUCTIONS.md` | New mechanism breaking density tension |
| OV-06 | Retention (R) itself | W(F_t) > N/(8A²) at t=⌈4log₂(2A)⌉ | **Open in general**; proved low-D* dense case (conditional); untested at t_R by hybrid (h/t_R→0.013) | `overnight-2026-12-15/STATUS.md`, `RETENTION-NOTES.md` | Intermediate-D* realizability (smallest unresolved input) |

## Track 10 literature 2026-12-15 (`experiments/next-2026-12-15/track10-literature/`)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| 2026-12-15-track10-literature-01 | literature | Strongest verified #787 bounds as of Dec 2026; priority of 14/13; citation errors in REVIEW/paper? | proved on paper (bounds verified vs primaries); priority search-limited | `next-2026-12-15/track10-literature/LITERATURE.md` (SHA-256 `05887213…03A`) + `2026-12-15-track10-literature-01.md` | Paper §§1/3/16 adopt LITERATURE §5 wording + §7 corrections E1–E8 (Beker IMRN 2026(20) rnag235 published; $+o(1)$ sign error; Sanders base-3; Zhi v1-only) |

## Next rounds 2026-12-15 (experiments/next-2026-12-15/, see its STATUS.md)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| NX-01 | Chang | General-p dimension bound C_Ch=2? | **True (paper)**; atom mixture kills \|S\| control not dissociated bound | track1-chang/CHANG.md | Formalize (done NX-11) |
| NX-11 | Chang formalize | Theorem A in Lean | **Lean-proved, zero sorry** | round2-chang-formalize/ChangGeneral.lean | Integrate as registered module |
| NX-02 | Intermediate-D | Reach D*~A^3 with W collapse? | H_gap impossibility (mod RB); no refutation of retention | track2-intermediate-D/INTERMEDIATE-D.md | G1'' top-heavy GAP_d |
| NX-03 | Mesoscopic | G1/G2/G3 gaps | Closed except G1'' (alpha heuristic only) | round2-mesoscopic/MESOSCOPIC.md | G1'' alpha upper bound or impossibility |
| NX-04 | Lemma M successor | M'_cap dichotomy | Open; conditional T=O(loglogN) theorem | track3-lemmaM-successor/LEMMA-M2.md | ML3-extract' |
| NX-05 | ML3 | Gap-structure lemma | Cap-PR proved; ML3-min equiv retention; exact gap ML3-extract' | round2-ml3/ML3.md | Combined-class Cap-PR strengthening |
| NX-06 | Low-D close | Retention unconditional? | **Closed modulo W1-W3 + Theorem A** (both paper; Theorem A now Lean) | track4-lowD-close/LOWD-CLOSE.md | Formalize W1-W3 |
| NX-07 | Upper constructions | Beat exp(c sqrt(log n))? | None of 4 achievements; barriers T1/T2/T3 proved | track5-upper/UPPER.md | New collective pivot / non-layered hosts |
| NX-08 | Threshold exponent | E<13 achievable? | **E=13 intrinsic** (frozen arch.); Row k^6 reroute (E unchanged) | round2-threshold/THRESHOLD.md | Collective pivot lemma |
| NX-09 | Conditional implication | (R) -> unrestricted bound? | Blocked at extraction E3 (EXT false in general) | track6-conditional-implication/IMPLICATION.md | Direct chain (not subsequence) retention |
| NX-10 | Computational | Extremal hosts n<=64 | Exact g thresholds reproduced; POS staircase M~2.87+n/6; no sub-g host | track7-computational/, round2-computational/ | Theory for POS staircase; solver for CEGIS k-1 |
| NX-11b | Beker audit | Eq.(4) losses | 181 not the loss; s=13 intrinsic; Eq.(3) unformalized | track8-beker-audit/BEKER-AUDIT.md | - |
| NX-12 | Transfer | Beat 14/13 via transfer? | **Forced** given E=13 (all transfer losses constant-level) | track9-transfer/TRANSFER.md | Upstream E reduction only |
| NX-13 | Literature | Prior bounds + priority | Primary-verified; Beker IMRN published; no sqrt-lower conjecture in lit.; E1-E8 corrections pending | track10-literature/LITERATURE.md | Author decision on paper errata |

## Round 4 2026-12-15 (experiments/next-2026-12-15/round4-*/)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| OV-07 | Multi-modulus | Simultaneous capacity successor to ML3-extract' | Thm M proved (AP/mixed covers); S5 family one-step unreachable; gap ML3-mix-extract | round4-multimodulus/MULTIMODULUS.md | Tight mixed cover existence |
| OV-08 | Pivot Lemma M | Averaged pinned lemma for collective pivot | **Refuted as stated** (random-sign/B0/tensor); corrected M'' open; E-cond 2a+9 inf 9 | round4-pivot-lemmaM/PIVOT-LEMMA-M.md | Prove M'' by |A|-induction or dens-family |
| OV-09 | W2/W3 formalize | Capacity ceiling + certificate in Lean | **Lean-proved zero-sorry** (Sub572W2W3 integrated) | round4-w2w3/FORMALIZE-W2W3.md | Retention formalization chunk |
| OV-10 | Lemma TOP | G1'' top-density | Literal **false**; TOP-weak **proved**; TOP-log open at Freiman counting | round4-top/TOP.md | mu(C,B) counting / AP-hitting dual |
| OV-11 | POS lower | Omega(sqrt(n)) for positive hosts? | Dyadic exact formula proved; reduced to potential (*); no o(sqrt(n)) family | round4-pos-lower/POS-LOWER.md | Prove (*) slack-carryover |

## Round 5 2026-12-15 (experiments/next-2026-12-15/round5-*/)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| OV-12 | ML3-mix-extract | Tight mixed cover exists? | **Refuted statically** (AP+random blocks; ML3 two-AP factor-2 corrected) | round5-mixextract/MIXEXTRACT.md | Reachability form of ML3-min |
| OV-13 | Pinned ratio M'' | Per-insertion ratio bound? | **Refuted d<k** (quotient collision); open d>=k; E-infimum corrected 9->11 | round5-pinned/PINNED.md | Transfer+resummation for d>=k |
| OV-14 | TOP-log | Freiman counting mu(C,B) | As stated **false** (singleton); repaired open at APH/FD; union-bound route dead | round5-toplog/TOPLOG.md | APH growing-k hitting; FD GAP large deviation |
| OV-15 | Potential (*) | S_i+R_i quadratic potential? | **Refuted** (explicit family); corrected (**) cell potential conjectured+tested | round5-potential/POTENTIAL.md | Charging step \|N_{i+1}\|<=q+E |
| OV-16 | Retention formalize | Low-D retention in Lean | **Stage1+3 proved zero-sorry** (Sub573Retention integrated); Stage2 interfaces remain | round5-lowd-formalize/FORMALIZE-RETENTION.md | Branch midpoint construction G2a-d; Fourier G1 |

## Round 6 2026-12-15 (experiments/next-2026-12-15/round6-*/)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| OV-17 | ML3 reachability | ML3-min via chain history? | Pullback invariant (RP) + Thm M+ crude mode proved; MIXEXTRACT unreachable from any source; open at ML3-reach-extract/HCap (off by sqrt(A)) | round6-ml3reach/ML3REACH.md | Average-D-degree bound |
| OV-18 | Pinned M'' d>=k | Transfer+resummation? | **Refuted at d=k** (column-cover); threshold alpha*=2/(2-ln2); E-inf ~12.06 conditional | round6-pinned2/PINNED2.md | M''_{d>=alpha k} coverage transfer |
| OV-19 | TOP-log APH/FD | Repaired TOP-log in R? | APH **false** (digit constr.); FD-spec bounded-D proved modulo quoted; exact mu table filled | round6-toplog2/TOPLOG2.md | (NEC) arbitrary-U; (FD-INT) intermediate D |
| OV-20 | Cell charging | \|N_{i+1}\|<=q+E_i for (**)? | **Refuted** (layered host n=268 excess +37); no finite-alpha polynomial potential | round6-cellcharge/CELLCHARGE.md | New potential beyond cell counts |
| OV-21 | Retention Stage2 | Branch construction in Lean? | **G2a-G2d proved** + G1 tail proved (Sub574 integrated); hrep/hbase/G3/G5 interfaces remain | round6-retention2/FORMALIZE-STAGE2.md | Discharge G1/G3/G5 |

## Round 7 2026-12-15 (experiments/next-2026-12-15/round7-*/)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| OV-22 | ML3 reachability | ML3-min via chain history? | (RP)+ThmM+ proved; MIXEXTRACT unreachable any source; open at ML3-reach-extract/HCap (off sqrt(A)) | round7-ml3reach/ML3REACH.md | Average-D-degree bound |
| OV-23 | Pinned coverage | M''_{d>=alpha k}? | Refuted d=k; threshold alpha* exact; transfer-of-coverage open | round7-pinned2/PINNED2.md (round6) + round5-pinned | TC1+TC2 compensated transfer |
| OV-24 | TOP-log repaired | (NEC)/(FD-INT) in R? | APH false; NEC beta in [0,1] open; FD-INT open; G1'' min-hit DEAD | round7-toplog3/TOPLOG3.md | (APH-log) / (FD-INT') per-GAP rate |
| OV-25 | Cell potential | Correct potential for Omega(sqrt(n))? | Charging refuted; (**alpha) Sigma c<=C(alpha,2) conjectured; BC2 refuted | round7-potential2/POTENTIAL2.md | Collision charging for maximum independent set |
| OV-26 | Retention Stage2/3 | Branch construction + interfaces? | **G2a-G2d + G1a + G3 + G5 proved in Lean** (Sub574/Sub575 integrated); hcover/hrec-bridge/hloss remain | round7-retention3/FORMALIZE-STAGE3.md | Discharge hcover/hrec-bridge; instantiate G5 |

## Round 8 2026-12-15 (experiments/round8-reachability/)

| ID | Track | Question | Verdict | Evidence | Next step |
|---|---|---|---|---|---|
| OV-27 | POS counterexample | Universal Omega(sqrt(n))? | **Refuted** (Ruzsa layered H_d, M=o(sqrt(n)) subsequence) | pos-counterexample/POS-COUNTEREXAMPLE.md | Width-restricted variants only |
| OV-28 | LG audit | HCAP S7 inference under overcover? | Inference fails; corrected summed bound **proved**; Thm LG survives | lg-extract/LG-AUDIT.md | LG-extract certificate existence |
| OV-29 | Thinned AP | Static (i)-(v)+(RP)+cheap predecessor? | **All hold whp** (corrections: endpoint loss 0, D_low route) - static test insufficient | thinned-ap/THINNED-AP.md | Chain-history reachability (Track C) |
| OV-30 | Recurrence | b(i,r) two-dim recurrence? | **Proved** (AP case, exponent 7/32); general masks weighted form proved; extraction tests pass | recurrence/RECURRENCE.md | LG-extract from (i)-(v)+(RP) |
| OV-31 | TC shortcut | TC1+TC2 Jensen route? | **Refuted** (cap-invariant collapse, ratio=1); SEQ route conditional; E-infimum corrected to 11 | tc-check/TC-CHECK.md | SEQ survival estimate |
