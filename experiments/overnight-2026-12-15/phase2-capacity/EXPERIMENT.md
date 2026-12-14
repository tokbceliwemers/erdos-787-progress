# Erdős #787 experiment record

- **ID / date / investigator / track:** `2026-12-15-overnight-capacity-01` / 2026-12-15 /
  Phase-2 overnight subagent / overnight capacity track
  (`experiments/overnight-2026-12-15/phase2-capacity/` — the only directory written).
- **Exact claim, quantifiers and hypotheses:**
  Definitions exactly as tasked: $E(p)=\sum_s(p*p)(s)^2$ over ordered pairs $x+y=s$,
  $W(F)=1/\min_pE(p)$ over probabilities $p$ supported on finite $F$.
  (1) W1: if $\alpha(G(X,Y))\le A$ then $\sum_xp(x)^2+\sum_{y\in Y}(p*p)(2y)\ge1/A$ for all $p$ on $X$.
  (2) W2: $W(X)\le A^2(1+\sqrt{|Y|})^2\le4A^2|Y|$ ($Y\ne\varnothing$); $|X|\le W(X)\le|X+X|$.
  (3) W3: at a minimiser $p$, $\psi=(p*p*\tilde p)/E(p)$ satisfies $\psi\ge1$ on $F$, $=1$ on
  $\operatorname{supp}p$, $\psi\ge0$, $\sum_{\rm ambient}\psi=W(F)$; plus dual sufficiency
  $\min_F\psi_p\ge c>0\Rightarrow E(q)\ge c^4E(p)$.
  Graph convention: audit midpoint convention (edge distinct $x,x'$ iff $(x+x')/2\in Y$);
  the task's parenthetical "$x+y\in Y$" is inconsistent with its formula — see CAPACITY.md
  Correction C1 (translated form also stated). Ambient: torsion-free (ℝ/ℤ/ℤᵈ) so $y\mapsto2y$
  injective. For calibration/stress: restricted explicit families only (intervals, sparse random,
  blocks, hybrids, Sidon, products, Ruzsa-tower toys, AP unions, geometric, Phase-1 scaled
  analogues) — no arbitrary-host asymptotic claim is made from numerics. Phase-1 stress test
  concerns *prefix* layers $i\le h$ of a partial (non-completed) family; terminal cost unpaid,
  as in Phase-1 REFUTATION.md.
- **Method and reason for testing:** Prove W1–W3 on paper with exact constants (Motzkin–Straus
  by mass transfer; Cauchy–Schwarz + autocorrelation identity; elementary perturbation instead
  of KKT), then calibrate $W$ on families named in the task to see which retain capacity when
  $|F|$ drops (relevant to Phase-3 retention route after Lemma M refutation). Numerics:
  multi-start SLSQP (analytic gradient $4(p*p*\tilde p)$) for candidate minimisers, then exact
  rational rounding ($M=10000$) giving rigorous brackets $[1/E(p_{\rm rat}),\ \min(|F+F|,\cdot/c^4)]$
  via dual sufficiency. Theory identities additionally checked in exact rational arithmetic
  and by brute-force α enumeration. Phase-1 family: toy exact optimisation ($N=1024$) +
  literal-regime candidate scan ($N=8192$, $Nq^2=32$) + backbone energy scaling; loss accounting
  for retention propagation done analytically.
- **Reproduce:** Working directory
  `C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\overnight-2026-12-15\phase2-capacity`.
  Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3 (no other deps). Commands (PowerShell, run separately;
  stress script reads `results/results.json` produced by calibration):
  `python scripts/verify_theory.py` (PASS, all 6 checks);
  `python scripts/run_calibration.py` (39 cases, ~6 s, deterministic seeds 1000+case_index);
  `python scripts/stress_phase1_family.py` (~4 s). All runs fresh in this session; reruns
  reproduced identical headline numbers (runtime fields in JSON vary). No Lean run (per task:
  full verify running in background for another track; light Python only).
- **Verdict:** W1 **proved on paper, constant exactly $1/A$**; W2 **proved on paper as proposed**
  (incl. $\sum p^2\le\sqrt{E(p)}$ with constant 1, and $|X|\le W\le|X+X|$);
  W3 **proved on paper** incl. endpoint/zero-mass cases (sum over ambient group — Correction C2);
  dual sufficiency **proved on paper**. Calibration: **numerical evidence with exact-rational
  brackets** (relative width <0.83% all cases). Phase-1 stress test: plain $(2^dA)$-per-step
  backward propagation **refuted as a retention proof method** (loss accounting, already at
  reachable $h$); retention (R) itself **not refuted** — family too short ($h/t_R\to0.013$)
  to test it at $t_R$; ψ-decay/empty-box hope **contradicted in the literal regime**
  ($\psi=\Theta(1)$ on range, $\sum_F\psi/W\to0$, $D\approx\tfrac32\sqrt\lambda$).
- **Evidence:** `CAPACITY.md` (proofs + interpretation);
  `results/results.json`, `results/calibration.md` (39 cases: sets, float candidates, exact
  $E_{\rm num}$/$c$ strings, brackets, starts);
  `results/verify_theory.json` (exact-rational identities, brute-force W1/MS, gradient, dual chain);
  `results/stress_phase1.json`, `results/stress_phase1.md` (Phase-1 family parts A–C).
  SHA-256 (computed 2026-12-15 after final runs; `EXPERIMENT.md`/`SHA256SUMS.txt` excluded):
  - `CAPACITY.md` — 9e753434c6b8c9c2aef34284889ce3ac62804eaaf90abf9d365c7974c701627c
  - `scripts/capacity.py` — 80c01ce75156af6d4753e780cc6827db8223bb051192306347ffa7e20ef5b3f1
  - `scripts/run_calibration.py` — 8c1e3e1f912f4c3e512bab64228e614468bdc34138f4e4efeea59085232a477c
  - `scripts/verify_theory.py` — 3611a50c60a2df77deba747c349c8b00bff59b8bcbc41ae8581a388b2601c438
  - `scripts/stress_phase1_family.py` — 9c685e05ae729efc15ed6577d46e9eccf6e90dd69ebfd8c2d706b98983f2c6d7
  - `results/results.json` — c4fddfcfab72b6b32a626dda35ad0ecb56ecaf0e5868f7465577e2bcb92caa22
  - `results/calibration.md` — 2df7707340989ec16a983c0f240cbc6684b8065620eb7a9fabf58fe3e4212a27
  - `results/verify_theory.json` — 1a06ddbc47794868e2e71b089e5141d7f78ba9aba8e5e1e9fcbe9f
  - `results/stress_phase1.json` — da2e6e65e56220b6764bd8b6db95e4864ab552600bfe748e187397c922d6740d
  - `results/stress_phase1.md` — 0d63e967d69671076a0e0f2640e466b0894b918830ac6ab4e70ee443c6de946b
  Independent check: exact-rational identities + brute-force α (verify_theory.py) and the
  rational rounding brackets (independent of the float optimiser's convergence claims).
  Assumptions: proofs in CAPACITY.md §§1–3 are self-contained; §6.2 backbone asymptotics are
  labelled estimates (concentration step sketched).
- **What failed, and why:** (i) The task's parenthetical graph convention ("$x+y\in Y$") does not
  match its formula — resolved as Correction C1, constant unaffected. (ii) $\sum_F\psi=W(F)$
  as naively read is false — Correction C2 (ambient sum). (iii) The hypothesis "minimiser
  concentrates on one dense block, $\psi$ indicator-like" is refuted numerically in both toy
  (§6.1) and literal-regime analogue (§6.2): mass spreads (backbone-dominant literally);
  $\psi\approx1$ on $F_h$. (iv) Plain $(2^dA)$-per-step backward propagation cannot prove
  retention — precise step: total log-loss $t\log A$ is $\Theta((\log\lambda)^2)$ already at
  $t=h$, vs $O(\log\lambda)$ slack; RETENTION-NOTES lines 49–55 exponent $(2^dA)^t=A^{C_1+o(1)}$
  is arithmetic error (correct: $A^{\Theta(\log A)}$). (v) Three-block case with equally spaced
  offsets has overlapping sum-blocks ($A{+}C$ vs $B{+}B$) — kept in data, noted in analysis;
  two-block cases use offset 1000 > block sizes (disjoint). No timeouts; no failed runs to hide
  (one PowerShell `&&` syntax error in my rerun command, rerun separately — recorded here for
  completeness, not a result).
- **Retention:** Unique records: `CAPACITY.md`, `EXPERIMENT.md`, the four scripts.
  Deterministic regenerations: all files in `results/` (rerun commands above; JSON runtime
  fields may differ). `scripts/__pycache__` removed; regenerate by running scripts.
  Per task scope ("work only in phase2-capacity"), `experiments/INDEX.md` was **not** edited —
  parent/coordinator to register ID `2026-12-15-overnight-capacity-01` in the index.
- **Next experiment or stopping reason:** STOP for W1–W3 + calibration as tasked.
  Open for Phase 3/4 (not this track): a ψ-weighted propagation with $\exp(O(1))$ loss/step
  and a mechanism to handle empty boxes given $\psi=\Theta(1)$ on range and $D\to\infty$ in
  the backbone regime; or a cheap chain reaching $t_R$ with $W(F_{t_R})=\Theta(n_{t_R})$
  (would refute retention (R)). Lemma M remains refuted as formulated (Phase-1); AUD-08 open.
