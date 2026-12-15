# Current status — Erdős #787 (DRAFT for Phase 3 integration, not yet installed)

_Draft prepared 2026-12-14. Do not install into the canonical repo until the
Phase 3 integration is approved. Sources read for this draft:
`EXPERIMENT-REGISTRY.md`, `AGENT-INSTRUCTIONS-DRAFT.md` (both in this folder),
`787-asymptotic-next/audit/STATUS.md`,
`787-asymptotic-next/construction/STATUS.md`, `PROOF_STATUS.md` (headings and
the final Sub569 section), and the frozen release
`erdos-787-1-13-release-candidate/{THEOREM.md, source/Audit787.lean}`._

**How to read this document.** Every numbered result/mechanism below is
assigned to **exactly one** of the five categories — Verified mathematics /
Active research / Historical experiments / Failed approaches / Reproducible
generated artifacts. Cross-references by ID (V/A/H/F/R) do not reassign the
item. Evidence labels follow the sources: **Lean checked** = statement/ proof
in frozen Lean source (read verbatim) or a recorded PASS run; **proved on
paper** = complete elementary argument in the cited STATUS file; **conditional**
= stands only under its named hypotheses/scope; **numerical only** = finite
heuristic evidence, not an asymptotic proof; **refuted** = false as stated,
with counterexample/obstruction recorded.

---

## Verified mathematics

### V0. Exact problem statement (frozen release wording)

- **Host bound.** There exists a real constant `c > 0` and `N₀` such that for
  every `n ≥ N₀`: for every `A : Finset ℝ` with `|A| = n` there is `B ⊆ A`
  with `x + y ∉ A` for all **distinct** `x, y ∈ B`, and
  `c·(log n)^(14/13) / (log log n)^(22/13) ≤ |B|`; and the same holds for every
  `A : Finset ℤ` with `|A| = n`. Logarithms are natural
  (`THEOREM.md` §§Main statement; Lean: `Independent787.every_host`,
  `source/Audit787.lean:12`).
- **Distinct-pair convention.** The pair condition is for `x ≠ y` only;
  `2x ∈ A` is allowed (`THEOREM.md` §Conventions).
- **Hosts.** Arbitrary finite sets of reals/integers — “not intervals, not
  subgroups, not prime fields. Odd composite moduli are included at the
  configuration step” (`THEOREM.md` §Conventions).
- **Extremal form.** With `g787 n` / `g787Real n` defined in
  `source/Erdos787Analytic/Sub205Gdef.lean` (:79 / :143) as the minimum over
  all `n`-element hosts of the attained maximum size of a distinct-pair
  sum-free subset, the same proof gives
  `c (log n)^(14/13) (log log n)^(−(22/13)) ≤ g787 n ∧ (same) ≤ g787Real n`.
  `Independent787.same_extremum` (`Audit787.lean:52`) proves `g787Real n`
  equals the supremum of all universally guaranteed sizes
  (`THEOREM.md` §Equivalent extremal form).
- **What is NOT claimed.** No explicit value of `c`; no asymptotic order of
  `g`; no bound of the bare form `(log n)^(1+1/13)` without the `c` and
  `(log log n)` factors; no priority/novelty claim. “The full Erdős #787
  problem (matching upper bound / order of `g`) is **not** solved”
  (`THEOREM.md` §Conventions and non-claims).
- **Prior bounds precede the release.** Sanders (2021, unspecified `c > 0`),
  Beker (arXiv:2501.10203, every fixed `c < 1/68`), and Zhi
  (arXiv:2610.03750, unrefereed claim `c < 1/36`) all precede this release;
  no priority is claimed (`RELEASE_STATUS.md` Phase 4; `THEOREM.md`
  §Conventions: “On prior literature (Sanders 2021; Beker,
  arXiv:2501.10203; Zhi, arXiv:2610.03750) see `docs/REVIEW.md` §10/§12”).

### V1. The frozen 1/13 endpoint — Lean checked (see R1 for release refs)

- **Main theorem.** `Independent787.every_host` (`Audit787.lean:12`), proved
  from `RootStep569.endpoint_unconditional569`
  (`source/Erdos787Analytic/Sub569Step.lean:1877`, via
  `THEOREM.md` §Main statement). `PROOF_STATUS.md` §Sub569 chain records the
  same result: absolute `c > 0` and `N₀` with
  `c·(log n)^(14/13)·(log log n)^(−22/13) ≤ g787 n` and the same for
  `g787Real n`, “unconditionally, for arbitrary hosts, via eventual
  `Sub437Scaled435.Config` at `C = 10^110`, `k ≥ 9216`”.
- **Supporting frozen names.** `RootIter569.config_eventual569`;
  conditional interface discharged by
  `RootStep569.stepHyp569_of_one_step569` from `one_step569`, plus
  `RootNum569.log_alpha0_le` (`PROOF_STATUS.md` §Sub569 chain).
  `Independent787.fixed_config` (`Audit787.lean:75`):
  `fixed_config (k) (9216 ≤ k) : Sub437Scaled435.Config (10^110) k`.
  Intermediate configuration form: for odd `N`, `S ⊆ ZMod N` with
  `|S| ≥ N / (17·(Dd k)^4)`, and `k ≥ 9216` with
  `N ≥ exp(10^110 · k^13 · H^9)` (`H = 1 + log (2k)`), there are `k` distinct
  points of `S` all of whose pairwise midpoints lie in `S`
  (`THEOREM.md` §Intermediate configuration form). The constants `10^110`
  and `9216` belong to this intermediate statement only; they are not the
  final `c` or `N₀`, neither of which is given explicitly.
- **Axioms / modules.** All 16 Sub569 modules registered in `verify_all.py`;
  full `python verify_all.py` recorded as
  “ALL PUBLISH PACKAGE VERIFICATIONS PASSED (EXIT 0), all 16 Sub569 modules
  PASS”, with axiom probes giving `[propext, Classical.choice, Quot.sound]`
  for `endpoint_unconditional569` (`PROOF_STATUS.md` §Sub569 chain).
- **Independent audit trail.** Strict frozen-release verification:
  `leanchecker --from-export` exit 0 on both the archived and the regenerated
  exports (“Lean default kernel accepts the solution”, 87 s / 91 s in the
  final uninterrupted run); Nanoda directly on the regenerated export
  exit 0 (53 s), “Checked 57569 declarations with no errors”; regenerated
  export SHA-256 identical to the audit hash (full hashes/paths/commits in
  R1) (`VERIFICATION.md` §Strict candidate re-runs (b)). Six named axiom sets
  checked exactly `{propext, Classical.choice, Quot.sound}`, no `sorryAx`
  (`VERIFICATION.md` §§One-command verification, step 5). Caveat recorded
  there: “The kernel/Nanoda replay verifies the exported proof terms;
  correspondence to the named problem must still be read in
  `Audit787.lean` / `THEOREM.md`”.

### V2. Restricted-chain theory AUD-01…AUD-06 — proved on paper, restricted scope only

Source: `787-asymptotic-next/audit/STATUS.md` §§B–D, F (executive verdict
table). Scope warning from the audit itself: “the draft is mathematically
sound as a *restricted* local/record-drop theory … It does **not** improve
the unrestricted 1/13 theorem, and (1)/(4) are vacuous at the scale
`a ≈ (log N)^3` needed for §5” (audit STATUS, Bottom line). “No multi-day
formalisation is recommended until Lemma M (§H.4) is resolved.” These items
are **not** Lean-proved in the frozen release, except where noted.

- **AUD-01 (Eq. (1)–(3)).** Local bound (1)–(3) (Turán → random neighbourhood
  → extraction) **stands** as a restricted-chain statement; in particular
  Eq. (3) `B ≤ 2^23 a^6 (m/d)^4` has exact constant (`8/(ρ²β²) = 2^17(2a)^6`),
  checked by `audit/verify_constants.py` [Checked computation] (audit
  STATUS §B). Minor edge case to fix: (1) as printed needs `a ≥ 1`, harmless
  since `a = 0` is impossible when `d > 0`.
- **AUD-02 (Beker pullback).** Beker v2 Theorem 3.1 and Lemma 4.3 as used are
  “**Verified verbatim** from arXiv html v2” (audit STATUS §B).
- **AUD-03 (Plünnecke).** The difference step `|2R−2R| ≤ B^4 r` is a true
  standard theorem; the draft’s minimal-`U` sketch is incomplete in the
  summing step [Sketch/gap]. The exact needed wrapper already exists in
  frozen Lean: `card_two_nsmul_sub_two_nsmul_le_of_doubling`
  (`TuranConflict.lean:361-375`): if `|A−B| ≤ K|A|` in `ℚ≥0` then
  `|2•B−2•B| ≤ K⁴|A|`, via Mathlib Plünnecke at `m=n=2`; at `A=B=R` this is
  exactly `|2R−2R| ≤ B⁴r`. Audit caution: the sumset lemma
  `card_two_nsmul_sub_two_nsmul_le_real` (`TuranConflict.lean:8507`) must
  **not** be fed the difference bound (audit STATUS §C). No new Plünnecke
  proof is needed for a future Lean assembly — but the common-neighbour
  extraction (3) itself is not in the frozen Lean code, so Eq. (4) below
  remains a paper implication, not a Lean theorem.
- **AUD-04 (Eq. (4), 43-power bound).** Stands as a mathematical implication
  conditional on the paper proof of (3); **not** a Lean theorem in the
  frozen release. Constants `2^27 t^178`, `2^30 t^181`, `18 vs 17` check
  [Checked computation] (audit STATUS §C). Vacuous at `t ≈ (log N)^3`:
  `log Φ(t)` is `≈ (log N)^39 ≫ log N`.
- **AUD-05 (Eq. (5), telescoping).** Stands after enlarging `C` / replacing
  `4hL` by `8hL` (draft constant `4` is off by a factor 2 as printed) and
  absorbing `+1` and a `log(2L)` term; restricted-chain only (audit
  STATUS §D). “Neither (5) nor its (4)-variant improves the unconditional
  lower bound.”
- **AUD-06 (RANDOM-THINNING.md).** Stands in full (§§A–C), including the
  unconditional union bound in §B and the §C obstruction `α ≥ c/p` for
  independent thinning (audit STATUS §F). §B is an initial segment only —
  the last layer `n_h ≈ N/√λ` cannot be sent to `∅` within budget.
- **Modelling inputs and terminal cost (also proved on paper, audit §A).**
  Terminal cost `a_{L-1} = n_{L-1}` is compulsory: `G(F_{L-1}, ∅)` has no
  edges, so `α = n_{L-1}`; “an unfinished last layer is never free”. Forward
  input (host → chain) loses `k^3`/`k^4`; reverse input (chain → host) is
  exact (`K≤k^4` forward loss vs guarded realisation with `M=K`). Both
  directions correct, not circular.

---

## Active research

### A1. Lemma M (AUD-09) — open, next smallest unresolved lemma

Exact statement (audit STATUS §H.4, quoted):

> **Lemma M (two-step spread-or-block dichotomy).** There are absolute
> `c>0, θ∈(0,1)` such that for any step with ratios in `[1/4,1/2]` and
> `a_i≤A=Cλ³`, writing `F_{i+1}=B_i∪S_i` where `B_i` is a union of intervals
> (blocks) of the level-`(i+1)` dyadic/integer grid each of length at most
> `A²` grid points and `S_i` is the remainder, one has either
> (i) `|S_i|≥c·n_{i+1}` and `max_z r_{S_i}(z)≤θ^{i}·|S_i|` after re-choosing
> the decomposition at each step with densities decaying geometrically, or
> (ii) `B_i` is concentrated in an interval whose length (in grid points) is
> `≤C·n_{i+1}`, and then `F_i` itself was concentrated in the corresponding
> interval except for `≤CA` points — so (ii) can occur only `O(1)` times
> consecutively before (i) applies with the *original* hull.

Status in the source: “**open**. H.2 refutes the one-step version without
the two-step/block alternative”. A proof “would need a multiscale (trim
parameter growing per step) erosion argument stronger than Dec. 6’s for
arbitrary (not just sparse-tower) sources — plausibly as hard as the
original problem.” A counterexample (verified family with
`T/log log N → ∞`, ratios in `[1/4,1/2]`, `a_i ≤ Cλ³`) would disprove the
`O(log log N)` bound and, if completable, give `g(m)=O((log m)⁴)` on a
subsequence (audit STATUS §H.4). “Small simulations cannot distinguish
these asymptotics (`log log N ≈ 2` at any feasible `N`), so no
computational claim is made.”

### A2. `O(log log N)` halving-step bound — unproved (AUD-08)

Question (audit STATUS §H): with successive drops
`n_i/4 ≤ n_{i+1} ≤ n_i/2` and `a_i ≤ A = Cλ³` (`λ = log(2N)`), is
`T = O_C(log log N)` forced? Random thinning gives
`T ≥ h ≈ (log λ)/(2 log 3) = Ω(log log N)` steps (initial segment), so
`O(log log N)` would be sharp *if* true. Audit verdict: **Not proved.**
First-exit losses `A^68` / `t^13` are too weak (the proof that they are too
weak is item F2 below; the bound itself remains open here). No complete
cheap chain is proved or refuted by the audit (audit STATUS §I).

### A3. Square-root hypothesis — neither proved nor refuted

- The “square-root” target in the audit/construction chain model is the
  hypothetical bound `log(2|F_0|) ≪ log²(2K)` for guarded chains, which via
  the forward input would give `log|A| = O(log²(2k))`, i.e.
  `k ≥ exp(c√(log n))`; combined with Ruzsa’s `g(n) ≤ exp(O(√log n))` this
  would determine `log g = Θ(√log n)`, “not `g` up to constant factors”
  (audit STATUS §A, Scale remarks — including the caveat that Ruzsa’s
  construction is most cleanly a subsequence bound and the draft does not
  supply the interpolation/padding to all `n`).
- Audit §I: “Failure of (H) would **not** prove the square-root
  lower-bound conjecture (slow tapers/irregular chains remain)”.
- Construction track §8: “No impossibility result: a family with
  `α(λ,p)` growing slower in `1/p` … would evade every obstruction here.”
  **Status: neither proved nor refuted by either track.** Completing
  hypothesis (H) on a subsequence would refute the `exp(c√log n)`
  conjecture, not establish an all-`n` upper bound (audit STATUS §G:
  “no monotonicity of `g` assumed”).

### A4. Construction milestones — precise targets, both unmet

Exact forms as stated in construction STATUS:

- **First milestone** (Verdict/TL;DR): “unbounded partial chains, factors
  in [1/4, 1/2], `a_i ≤ C log³(2N)`, length growing faster than
  `log log N`” — equivalently required `length / log log N → ∞`
  (§5: “That is the opposite of the first milestone's required
  `length / log log N → ∞`”).
- **Main (terminal-cost) milestone** (Verdict/TL;DR, quoted):
  “completed family with `log N / log²(2K) → ∞`, `K = Σ a_i` including the
  terminal cost” — where the terminal cost is compulsory,
  `a_{L-1} = |F_{L-1}|` (target empty), and “an unfinished terminal layer
  is never free” (§1). Completed-chain check (§5): recorded
  `Σ α_lb` gives `log N₀ / log²(2Σα_lb)` *decreasing* in `N`
  (0.203 at `N=500` → 0.165 at `N=128000` for the uniform control;
  solver `N=8000`: 0.200), and “True `K` is larger (`α ≥ α_lb`, plus
  terminal steps), so true ratios are smaller and decreasing. No evidence
  of `log N / log²(2K) → ∞`.”
- **Headline verdict:** “**No tested correlated family met either
  milestone.**” (construction STATUS, Verdict). The per-family proved
  obstructions are items F3 below; the control/scaling fit is item H2.

### A5. Recommended next experiments (in priority order from both STATUS files)

1. **Lemma M dichotomy (AUD-09 / A1).** Prove Lemma M, or exhibit a
   verified construction beating `O(log log N)` halving steps. Audit
   recommendation: “The mathematically meaningful next step is Lemma M
   above (or a construction beating `log log N` steps — the separate
   construction track), not more infrastructure.” Do **not** formalize
   AUD-01…05 as an unrestricted route (audit §I).
2. **Construction beating the terminal-cost milestone.** A completed
   family with `log N / log²(2K) → ∞` **including terminal cost**
   `a_{L-1}=|F_{L-1}|` (A4), or equivalently a family whose `α(λ,p)` has a
   genuinely smaller `p`-exponent than the control fit (construction
   STATUS §8). Untested follow-ups named there: solver-greedy with
   exact-α (CP-SAT) feedback at `N=32000–128000` with exact α or
   clique-cover-tight upper bounds at ≥2 values of `λ`; multi-coordinate
   chains with full dyadic pools / rotating expansion and slab-union `Y`
   (designed on paper, not run; §4.8 discussion).
3. **Reuse the frozen Plünnecke wrapper — do not re-prove it.** The
   difference wrapper `card_two_nsmul_sub_two_nsmul_le_of_doubling`
   (`TuranConflict.lean:361`) already exists in frozen Lean (V2/AUD-03);
   any future Lean assembly should cite it rather than reprove Plünnecke.

---

## Historical experiments

Completed dated experiments/runs whose verdict is historical, conditional,
or numerical-only. The full per-entry record of the Lean program remains in
`PROOF_STATUS.md` — this section indexes it; it does not replace it.
Refuted-as-stated statements from that record are **not** listed here; they
are items F1 below, with “do not repeat” warnings.

### H1. Historical Lean program eras (from `PROOF_STATUS.md`, grouped)

- **Foundations → Schrijver/Prop 8.10 chain.** Dyadic chains, SS51, Ex. 7.3,
  Prop 8.10 with explicit constants. Verdict at the time: conditional on
  named interfaces, progressively discharged (registry
  `EXPERIMENT-REGISTRY.md` §Historical; `PROOF_STATUS.md` e.g. “Prop 8.10
  proved modulo three named inputs”, “KM Prop 7.7 induction complete;
  Minkowski step isolated”, “Explicit-constants Prop 8.10 integrated”).
- **KM input assembly.** `KmInputs269/270`, rank-1 fields, `RelTransfer264`,
  successive minima. Verdict: conditional; exact Minkowski II draft
  **uncompiled** at that stage, error sites recorded (“Minkowski II draft
  (Henk counting) UNCOMPILED — error sites recorded”, `PROOF_STATUS.md`;
  “do not integrate until EXIT 0” — see R3 for the artifact note).
- **Sanders/KM completion attempts.** One-step/tree reductions, prime supply
  (`log X₀(r) = O(r log r)` explicit, `exists_primeSupply810_threshold_explicit272`,
  total loss `D^21` per Sub335). Verdict: conditional.
- **Interval-host stage (superseded milestone, not the final theorem).**
  `Sub201FinalG.final_lower_bound201` proved the
  `(log n)^{14/13}/(loglog n)^{22/13}` bound for the single interval host
  `[1,n]` only, with explicit constant `1/204800` (`PROOF_STATUS.md` §2).
  This is recorded here as a historical stage; the arbitrary-host result is
  V1, and a bound at one host gives no lower bound on the minimum over hosts.
- **1/13 endpoint (final).** Cross-reference only: see V1. (Not reassigned
  here.)

### H2. Completed numerical experiments (construction track, 2026-12-14)

- **CON-00 Uniform thinning control on `[N]`** — reproduced.
  Scaling fit over `N₀ ∈ {500,…,128000}`:
  `log α_lb ≈ −0.236 + 1.771·log λ + 0.570·(−log p)`, i.e.
  `α_lb ≈ 0.79 λ^1.77 p^−0.57` (RMS log-residual 0.156); setting
  `α = λ³` gives `p* ~ λ^−2.16`, reached after
  `i* = log_3(1/p*) ≈ 2.16·log_3 λ = O(log log N)` steps. Verdict:
  numerical extrapolation (`λ ≤ 12.45`, never reaching `N ≫ λ⁶`) plus the
  proved RANDOM-THINNING §C mechanism; crossing after `O(log log N)` steps
  predicted, not observed directly (construction STATUS §§3, 5).
- **CON-02 Popularity-weighted `rep^γ`** — worse at step 0
  (`α_lb` 127 for `γ=1`, 336 for `γ=2`, vs 42 uniform at `N₀=8000`); later
  steps inconclusive (heuristic underestimates; at the one exactly solved
  instance `N=500` step 0, weighted α = 36 optimal vs uniform α ∈ [31,59]
  — no separation). Verdict: **inconclusive** (numerical only) (§4.2).
- **CON-05 Nested shared thresholds** — steps 0–2 track the control
  (39, 99, 159 vs 42, 87, 157), but by step 3 the size ratio leaves
  `[1/4,1/2]` (299 → 58): correlation *accelerates* decay once the pool
  stops being full. Numerical only (§4.5).
- **CON-06 Stratified sampling** — indistinguishable from uniform
  (39/40, 89/93, 162/164, 161/160 vs uniform 42, 87, 157, 160 at
  `B=16/64`). Numerical only (§4.6 table, §4 summary table).
- **CON-07 Solver-greedy adaptive hitting** — best correlated rule
  (~1.5–2× improvement in `α_lb` at steps 2–3 on interval sources, 3× at a
  single Cantor step; worth ≤ ~1 extra step at fixed `p` since α grows as
  `p^−0.57`), but exhibits **false successes**: with target 45 at
  `N=8000` the internal search (6 trials/round) declared success while the
  fuller final search found `α_lb = 60` — “Tailored selection inherits the
  searcher's blind spots.” Numerical only (§4.6). Any follow-up must use
  exact α (CP-SAT) feedback at ≥2 values of `λ` (A5.2).

---

## Failed approaches

> **Do not repeat any approach in this section without genuinely new
> evidence; cite the prior refutation when revisiting**
> (`AGENT-INSTRUCTIONS-DRAFT.md` §Avoiding repetition). A timeout is not a
> refutation, and a heuristic `α_lb` is not a proof — but every item below
> is a proved obstruction, an exact finite counterexample, or a statement
> refuted as stated in Lean-checked source. construction STATUS §2
> calibration: heuristic α values underestimate exact α by ~15–35% on
> comparable instances, so all *failures* below (large found independent
> sets) are conservative.

### F1. Historical Lean statements refuted as stated (do not reuse verbatim)

From `PROOF_STATUS.md` (see H1 for era context; full record there):

- **`hRank1Needed269` FALSE as stated** (`Sub327Rank1.lean`): dense
  hole-family `A=[1,4k+1]∖{centre}` (`μ→1`) — many-branch fails and step
  branch impossible by density alone for `k>256`; “`KmInputs269` empty
  until amended”.
- **`L2Sampling265` (Sub299 form) FALSE for small `C0`**
  (`Sub305L2Sampling.lean`): subgroup product counterexample forces
  `2C0 ≥ 1` (`not_l2Sampling265_product_counterexample266`).
- **`hB1ss51` only modulo `(Dbl)`/`(Eta)`** (`Sub318Ss51Forall.lean`):
  verbatim field omits doubling/`|M|≤|L|` hypotheses Sub317 needs — must be
  supplied upstream; `Css269=49152013`, budget fits at `d0≥142`.
- **`(iii-V)` only modulo `(iii-W270)`** (`Sub325Iiiv2.lean`): weighted bound
  `weighted_ge270` in 1/64 form needs the `(iii-β)` hypothesis; exact
  remaining modelling input is the `(iii-W270)` weighted span-Γ bound.
- **Also refuted on record** (`PROOF_STATUS.md` §3): ∀-`Mid167Hyp`,
  ∀-`KHyp176`, ∀-tuple `hP1_171`/`hRep171` (Mdbl² forms),
  `Hp1ForSubsets210`, per-fibre Triple bound, `MonoBudget198` /
  `σ163 ≤ v163` at constant blocks, pure coset inequality
  `F ≥ (Σn)³/(2|Q|)` (Sub228 digit counterexample, ratio `(3/4)^k → 0`).
  “Refutations on record (do not retry)”.

### F2. Audit-track dead ends (AUD-07, AUD-08 obstruction, and §I dead ends)

Source: audit STATUS §§H–I.

- **AUD-07 Energy/max-multiplicity decay — FALSE as stated.** The one-step
  lemma “`α_i ≤ A` + ratio ⇒ `ρ_{i+1} ≤ θρ_i`, `θ<1`” is refuted by an
  explicit **hybrid block+random counterexample** (§H.2): `F=[N]`,
  `B` = `⌊N/6⌋` consecutive middle labels, each other label kept
  independently with prob `q=1/20`; then `Y=B∪R` has
  `|Y| ∈ [N/4,N/2]` whp, `α(F,Y) ≤ C_0λ³` whp (Sidon argument), yet `Y`
  contains the AP block `B` with internal multiplicity `≥|B|/2`, so
  `ρ_next ≥ c > 0` — popularity is renewed for one step, “**no decay**”.
  Do not iterate naive energy/maxrep decay.
- **First-exit + local theory (AUD-08 obstruction).** The first-exit lemma
  itself is proved on paper (§H.1), but feeding its output `|P| ≥ n_i/(4Ab)`
  into (1)/(2)/(4) loses decisively: (2) at `a≈A=Cλ³` bounds
  `d_j/n_j ≤ 6A·exp(−c…)` with exponent `≪1`; (1) RHS `≈ (log N)^204 ≫ log N`;
  (4) needs `log n_j ≳ t^13 ≈ (log N)^39`. “**Obstruction (proved):**
  first-exit + local Beker/frozen-config theory loses by the factor
  `A^68` (resp. `t^13`); it is nontrivial only for `a ≪ (log N)^{1/68}`.
  The missing input is *cross-layer* multiplicity transfer, not layer
  sizes.”
- **Net/gap recurrence too weak by `A/4` per level** (§H.3): pigeonhole gives
  a gap with `|F_0∩J| ≥ ~4^T` while the recurrence allows `(A+1)^{T+1}`.
  “The missing ingredient is a bound on *average* gap occupancy weighted
  by representations, not max occupancy.”
- **Full-hull and fixed-trim core-density decay — false** (§H.4): dense block
  + `≤A/2` geometric outliers refute full-hull decay; a geometric tail with
  `A³` points refutes fixed-trim core-density decay.

### F3. Construction-track proved failures (CON-01, CON-03, CON-04, CON-08, CON-09)

Source: construction STATUS §§4, 6. All eight extracted instance
certificates re-verified independent **and** `Y ⊆` distinct-pair pool (R2).

- **CON-01 Popular-top — proved failure (slab obstruction).** If interval
  `J` contains no point of `Y`, then `X∩J` is independent (gap/slab lemma).
  Top-`m` multiplicities on `[N]` are the central interval, so the slab
  above `max Y` is independent of size `≈(N−m)/2`. Finite confirmation:
  `N=500`, top rule, CP-SAT optimum `α = 168` (slab bound 166);
  `N=8000`, `α_lb = 2668` (§4.1, §6).
- **CON-03 Whole-block correlated — proved mechanism (gap obstruction).**
  Whole value-blocks of length `B` create gaps with no `Y` points, so
  `α ≥` largest gap run length for interval `X`; empirically monotonically
  worse with block size (86 < 250 < 797 at step 0 for `B=8<32<128`, vs 42
  uniform). Small `B` approaches uniform but never beats it (§4.3).
- **CON-04 Periodic/residue — proved failure for odd period.** Residue
  lemma: odd `s`, no `Y`-point `≡ r (mod s)` ⇒ `X_r` independent (2 invertible
  mod `s`). Finite: `S=63`: `α_lb=825` at step 0 (`N=8000`); `S=125`: 548.
  Even periods not exempt empirically (`S=16` gives `α_lb=1810` at step 1)
  (§4.4).
- **CON-08 Structured `F₀` (Cantor) — proved top-rule failure; interval best.**
  Interval is the best starting set tested (step-0 `α_lb=33` at `n₀≈2000`,
  top-frac .278). Cantor base-5 `{0,2}^k` escapes the random-source
  max-multiplicity obstruction by tuning top-frac far above `(2/3)p`
  (~1000× at `k=11`: 0.060 vs ~0.00005), but then fails by subcubes.
  **Corrected exact claim (construction STATUS §4.7, verified against
  §6): `k=11` with seven varying coordinates — not `k=7`.** Quoted
  mechanism: “a midpoint pattern with `w ≥ 1` digits equal to 1 has
  `rep = 2^{w-1}`. For `k=11`, `m=683`, the top-`m` patterns are all
  patterns with `w ≥ 9` (243 of them) plus 440 of the 1320 with `w = 8`.
  A subcube obtained by fixing 4 digits and varying 7 (128 points of `F₀`)
  has all pair-midpoint patterns with `w ≤ 7`, hence disjoint from
  top-`Y`: **α ≥ 128 for top-selection on this `F₀`**, for every
  tie-breaking.” Parameters: `F₀` = Cantor base-5 `{0,2}^11`
  (`n=2048`, §6; step-0 table density .00008, `α_lb=626` uniform,
  top-frac .060, §4.7), top-rule target `m=683`. This is a **top-rule**
  bound only. Separately (§6, Turán consequence): every `Y` of size 683
  on this source has `α ≥ 17` (top-frac `124928/2096128 = 0.0596`,
  `d̄_max=122`) — explicitly “weak as a bound”. **Exact α values (CP-SAT
  OPTIMAL, uniform step 0, §6 table): `k=7`: `n=128`, heuristic lb 66,
  exact α = 71; `k=8`: `n=256`, heuristic lb 124, exact α = 133** — i.e.
  the registry’s “71/128, 133/256” are α at `n=128` (k=7) and `n=256`
  (k=8) respectively, **not** the pattern-counting parameters. (§4.7 text:
  “exact α at `k=7,8` is 71/128 and 133/256, §6”.)
- **CON-09 Multi-coordinate product chains — proved slice/parity failures.**
  Slice lemma: product-`Y` rotating to coordinate `j` needs
  `K_j ≥ n/α`; slices exhibited at step 0–2 (e.g. 50, 169, 343; 119 at
  step 2 of the unbalanced run). Parity: for `{0,1}^d` the integral pool is
  **empty** (distinct points always differ in some coordinate parity),
  verified in code. Global `Y` worsens with dimension (step-0 `α_lb`
  58 → 96 → 172 for `d=2,3,4` at `n≈2400`; `d=6` already 246/729) (§4.8).

---

## Reproducible generated artifacts

Unique evidence and regenerable outputs. A note never replaces unique
evidence; preserve counterexamples/certificates byte-for-byte with SHA-256
(`AGENT-INSTRUCTIONS-DRAFT.md` §Recording experiments).

### R1. Frozen 1/13 release — paths, commits, hashes (never modify)

- **Directories (siblings of the canonical repo; NEVER modify):**
  `C:\Users\skaya\Desktop\math\erdos-787-1-13-release` (original release)
  and `C:\Users\skaya\Desktop\math\erdos-787-1-13-release-candidate`
  (review candidate, “clone of `e12d871`; original release, archives and
  Git history untouched”, `RELEASE_STATUS.md` addendum).
- **Commits:** release `e12d871a1298001191fa54ce5df0784745f73d8f`
  (`e12d871`, “Release materials: clean-reproducibility verification …”);
  candidate HEAD `c3ae0b4de26650b0462940c43d5f2bbbabc8743d` (`c3ae0b4`,
  “Remove accidental __pycache__ from tracking”) — one candidate commit on
  top of `e12d871`. Audit STATUS scope line confirms the same HEADs
  (candidate c3ae0b4, release e12d871).
- **Archive hashes** (`SHA256SUMS.txt`):
  source-review zip
  `72cb90ef4c6cf14da2d2da246d1bad9549ba09bc286f275dfd31316dd09b220c`;
  kernel-replay zip
  `ed530da9b18a41c8a969f9da6350c2d282dc60405adc189ce1668603e2c47c4c`
  (also `VERIFICATION.md` §Archived audit evidence, truncated there).
- **Regenerated export:** `direct-host.ndjson` SHA-256
  `e3dfd15e0b1fa56d28ff9ecbe766682d68da2b96405dbac33ba14e1667f08438`
  (457,818,154 bytes) — identical to the independent audit hash
  (`VERIFICATION.md` §§One-command verification step 6, Strict re-runs (b)).
- **Verifier:** `verification/verify_release.py` + `VERIFICATION_LOG.md` +
  `verification/logs/` (historical logs preserved unchanged; new runs write
  logs outside the tracked release by default). Toolchain pinned:
  `leanprover/lean4:v4.36.0` (`source/lean-toolchain`); Mathlib oleans via
  pinned cache `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (`VERIFICATION.md` §One-command verification, steps 4–8). Verdicts:
  PASS exit 0 / FAIL 1 / PARTIAL 2 / FAIL-REPRODUCIBILITY 3 (`VERIFICATION.md`
  §Verdicts). The final uninterrupted gate run: exit 0, `summary.json`
  overall PASS, 6381 s (52 scripted build attempts, sequential fallback for
  Windows olean contention; nothing deleted).

### R2. Audit + construction reproducibility artifacts

- **Audit:** `audit/verify_constants.py` — all PASS (B-coefficient `2^23`,
  43-power exponents, density margin, (5) loss sum, subset-sampling and
  union exponents) [Checked computation] (audit STATUS §I). Frozen Lean
  statements cited by the audit were **read, not re-run** (“re-running would
  create build artefacts in the frozen tree”) — re-running the frozen
  verifier is R1’s job, not the audit’s.
- **Construction certificates:** 8 standalone failure instances in
  `instances/` (`B_top_N8000` |U|=2668, `B_block128_N8000` (1142, step 1),
  `B_periodic16_N8000` (1810, step 1), `B_periodic63_N8000` (1111, step 1),
  `B_periodic125_N8000` (921, step 1), `C_cantor_k11` (626),
  `C_randdens_N200000p001` (863), `E_cover_top_N2000` (664)), each with exact
  `X`, `Y`, independent set `U`, denominator exponents, threshold crossed;
  all 8 re-verified (`verify_instances.py` → `results/verification.json`):
  `U` independent **and** `Y ⊆` distinct-pair pool (construction STATUS §7).
  Product slice/parity certificates are inside the `P_*` result JSONs
  (`certs` fields, each verified at generation).
- **Construction code/data:** `experiments.py`, `product_experiments.py`,
  `exact_alpha.py` (CP-SAT; needs `pip install ortools`), `exact_z3.py`
  (kept for transparency; timed out, superseded), `run_suite.py`,
  `run_extra.py`, `analysis.py`, `verify_instances.py`; data in
  `results/*.json`, `results/summary_tables.md`, `results/exact_alpha.json`,
  `results/verification.json` (STATUS §7). Exact-α table (§6) includes e.g.
  interval uniform `N=120`: 20 optimal; `N=200`: 24 optimal; interval top
  `N=500`: 168 optimal; weighted `N=500`: 36 optimal; step-1 uniform
  `N=500`: 51 optimal (`n=167`); Cantor `k=7/8`: 71/133 optimal (F3).
- **Disclosed mid-run bugs (provenance, STATUS §7):** (i) block selection
  used shuffled block boundaries incorrectly (first block numbers void —
  affected runs redone); (ii) product code sorted points column-wise once
  (scrambled tuples; corrected by row-wise lexicographic sort, product
  suite re-run). Both fixes are in the saved code; quoted numbers are the
  corrected runs.

### R3. Historical `PROOF_STATUS.md` verification records

`PROOF_STATUS.md` (live tree `C:\Users\skaya\Desktop\temp\PROOF_STATUS.md`)
is the index of record for the Sub-program: per-module selected
`verify_all.py` PASS records, the Sub201 full-run EXIT 0 record (§2), the
“3 exact defeq/cast/rewrite roots” error-site list for the uncompiled
exact Minkowski II draft (§Sub266 entry, H1), and the final Sub569 full-run
record (1978–1979: “full `python verify_all.py` ALL PUBLISH PACKAGE
VERIFICATIONS PASSED (EXIT 0), all 16 Sub569 modules PASS” — see V1).
Scratch Lean verification in that tree used `lake env lean <scratch>` from
`proofs\analytic`, standard axioms only (PROOF_STATUS §0 standing
instruction). These are historical records of runs made at integration
time; R1 is the frozen, independently replayable gate for the endpoint.

---

## Starting a fresh research agent (process instructions — not a result category)

Summary of `AGENT-INSTRUCTIONS-DRAFT.md` (draft for canonical `AGENTS.md`,
install only after Phase 3 approval). On conflict, the draft file wins.

1. **Objective/honesty.** Ultimate objective: solve Erdős #787. The 1/13
   bound is proved and frozen; **never modify** the frozen releases
   (`erdos-787-1-13-release*`), their archives, or the submitted proof.
   No publishing/pushing/sending without explicit human approval.
2. **Verdict discipline.** Always distinguish proved (Lean-checked) /
   proved on paper / conditional (named hypotheses) / numerical evidence /
   inconclusive / refuted. A timeout is not a refutation; a heuristic bound
   is not a proof. Never introduce `sorry`/`admit`/extra axioms; never
   weaken a theorem statement to make verification pass; report exact
   obstructions.
3. **Recording (mandatory).** One note per experiment using
   `experiments/EXPERIMENT-TEMPLATE.md` (stable ID
   `YYYY-MM-DD-track-name-01`) in your track folder
   (`experiments/audit/`, `experiments/construction/`, or a new track
   folder — canonical layout per `MIGRATION-PLAN.md`). Record exact claim +
   quantifiers + hypotheses (arbitrary hosts vs intervals/restricted
   families; partial vs completed chains incl. terminal cost), method,
   reproduce commands with tool versions/seeds/parameters, verdict,
   evidence paths with SHA-256, what failed and why (precise step),
   retention/regeneration notes. Register every experiment in
   `experiments/INDEX.md` (ID | track | question | verdict | evidence path |
   next step), including failed/conditional/refuted approaches. Preserve
   counterexamples, certificates, witnesses byte-for-byte.
4. **Avoiding repetition.** Before starting a direction, consult
   `experiments/INDEX.md` and `PROOF_STATUS.md`. Refuted approaches (F1–F3
   above) must not be repeated without genuinely new evidence; cite the
   prior refutation. Keep named hypotheses explicit in statements — no
   hidden assumptions, no vacuous implications.
5. **Where things live.** Canonical repo (proposed, `MIGRATION-PLAN.md`):
   `erdos-787-progress/` with `PROOF_STATUS.md` at root,
   `experiments/{INDEX.md,audit/,construction/,historical/}`,
   `proofs/analytic/`, `releases/` as pointers only (releases stay
   siblings). Until migration is approved, live sources are:
   `787-asymptotic-next/audit/` and `.../construction/` under
   `C:\Users\skaya\Desktop\temp\`, planning drafts under
   `C:\Users\skaya\Desktop\math\787-organization\`, frozen releases as in
   R1. Private material (review packets, personal indexes) stays outside Git.
   One canonical repository (`erdos-787-progress`); preserve upstream
   attribution (Uyar PR #67851 Apache-2.0, Beker, Sanders, Kelley–Meka, Zhi)
   in every file using inherited material.
6. **Storage hygiene.** Write only in your track folder; do not write into
   other tracks, frozen releases, or repo root without coordination.
   Temporary build outputs (`.lake/build`, oleans, caches) are reproducible:
   after verification they may be proposed for cleanup, but deletion needs
   explicit approval of exact paths. Never blanket-delete `.lake`, caches,
   or Temp directories.
7. **Verification labelling.** Lean work: pinned toolchain from
   `lean-toolchain`; check `#print axioms` (only `propext`,
   `Classical.choice`, `Quot.sound` permitted); record commands, exit codes,
   timings in the experiment note. Label every run accurately (fresh vs
   reused staging, parallel vs sequential fallback, cached vs from-source
   dependencies). Never describe a resumed/reused run as a virgin
   single-shot run (cf. R1 correction in `VERIFICATION.md`).

**Reading order for a fresh agent:** this file → `PROOF_STATUS.md` §0 and
§Sub569 chain → audit STATUS §§H–I (Lemma M, dead ends) → construction
STATUS Verdict + §§5–6 + §8 → `experiments/INDEX.md` (draft:
`INDEX-DRAFT.md` in this folder) → frozen `THEOREM.md`/`Audit787.lean`
before citing any 1/13 statement.

**Overnight update (2026-12-15, experiments/overnight-2026-12-15/STATUS.md):** Lemma M (audit H.4) is **refuted as formulated** by the hybrid blocks+backbone family (Theta(log log N) steps only; AUD-08 remains open). Weighted capacity W1-W3 are proved on paper (W1 constant exactly 1/A; sum-psi = W over the ambient group). Capacity retention (R) is proved conditionally in the low-D* dense-hull case via Fourier/Bohr propagation (tau=1/(8D) tail exact; c0=5/8), contingent on an unverified general-measure Chang dimension bound - now the smallest unresolved input, together with intermediate-D* realizability. No tested construction defeats retention; no unrestricted bound improved. Details: overnight STATUS sections 1-10.

**Next rounds update (2026-12-15, experiments/next-2026-12-15/STATUS.md):** General-p Chang bound **proved (C_Ch=2, paper + Lean formalized zero-sorry in round2-chang-formalize/)**. Low-D retention now closed modulo W1-W3 (paper) + Theorem A. Lemma M successor M'_cap formulated; exact remaining gap ML3-extract' (combined-residue Cap-PR strengthening). Config threshold exponent E=13 proved intrinsic to frozen architecture (collective pivot lemma is the named route to E<13). Transfer shape forces 14/13 given E=13. Computation: exact g thresholds reproduced to n=64, POS staircase M~2.87+n/6, no sub-g host, all CEGIS k-1 decisions timeout. Literature: Beker IMRN 2026 published; square-root lower conjecture is project hypothesis, not literature. No unrestricted bound improved.
