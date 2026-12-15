# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-track1-chang-01 /
  2026-12-15 / Track 1 of 5 (next-2026-12-15) / `experiments/next-2026-12-15/track1-chang/`
- **Exact claim, quantifiers and hypotheses:** For Phase 4's low-$D*$
  retention theorem (overnight STATUS §§4–5,8; `phase4-fourier/FOURIER.md`
  §§4–5): let $G=\mathbb Z_M$ ($M$ from Phase 4's transfer lemma),
  $p$ an *arbitrary* probability on $G$ (in application the capacity
  minimizer $p^*$ on $F_t$; no support/min-atom hypothesis),
  $P_2=\sum p^2$, $E=\frac1M\sum|\hat p|^4$, $D=P_2/E$, $\tau=1/(8D)$,
  $\hat p$ unnormalized ($\hat p(0)=1$),
  $S_\tau=\{\gamma:|\hat p(\gamma)|\ge\tau\}$. Claim tested:
  every dissociated $\Lambda\subseteq S_\tau$ satisfies
  $|\Lambda|\le C_{\mathrm{Ch}}\tau^{-2}\log(2+MP_2)$ with absolute
  $C_{\mathrm{Ch}}$, equivalently
  $\sum_{\gamma\in\sigma}|\hat p(\gamma)|^2\le C_{\mathrm{Ch}}\log(2+MP_2)$
  for every dissociated $\sigma$. Also tested: whether the frozen Lean
  tree already contains this for general $p$, and whether the
  atom-mixture $p=a\delta_0+(1-a)q$ refutes it.
- **Method and reason for testing:** Paper proof by adapting Lean's
  Bernstein argument (`BernsteinChang.lean`, uniform subset densities)
  to arbitrary $p$: uniform-average Bernstein bound (already general in
  Lean) + Jensen under $p$ + Cauchy–Schwarz transfer
  $\mathbb E_p\le\sqrt{MP_2}\sqrt{\mathbb E_U}$ at $t=\tfrac12$, giving
  constant 2. Full Lean inventory of Chang-related files (file:theorem,
  scope). Light Python/NumPy numerics on $\mathbb Z_M$ as corroboration,
  including a grid search over the atom-mixture family. No Lean builds
  run (per instructions; a full verify had just finished elsewhere).
- **Reproduce:** working directory
  `experiments/next-2026-12-15/track1-chang/`; Python 3.11.9, NumPy 2.4.6,
  seed 12345 (random subsets). Command: `python scripts/chang_numeric.py`
  (writes `results/results.json`; runtime seconds). Two runs byte-identical
  (`results/run1.txt` = `results/run2.txt`). Lean: read-only inspection of
  `proofs/analytic/Erdos787Analytic/{FiniteFourier,ChangDissociated,BernsteinChang,ChangEntropyIncrement,RelativeChang,RelativeMeasure,SandersAssembly,Swarm08Chang,Swarm09RelativeChang}.lean`; no build, no re-verification claimed.
- **Verdict:** **proved on paper** — bound TRUE as needed with
  $C_{\mathrm{Ch}}=2$ ($d\le128D^2\log(2+MP_2)$ at $\tau=1/(8D)$), for the
  $p$-weighted spectrum of the minimizer. **Not** a Lean theorem for
  general $p$ (Lean has the uniform-on-$A$ case with same constant, and
  the general-coefficient Bernstein factor bound). Atom-mixture pattern
  refutes only the misreadings $|S_\tau|\le\cdots$ / span-rank versions,
  not the dissociated-size bound. Numerics: corroboration only
  (worst observed ratio $S_1/(2\log MP_2)=0.721\le1$; no violations).
- **Evidence:** `CHANG.md` (§1 exact statement + normalization translation,
  §2 complete proof, §3 atom-mixture analysis with exact formulas for
  $q$ uniform, §4 consequence for low-$D$ retention, §5 Lean inventory
  with file:theorem lines, §6 numerics table) SHA-256
  `f2041b8cb4153406024d540cc04f46a1349b18d8dced10609d896a0b3b9734b1`;
  `scripts/chang_numeric.py` SHA-256
  `ab627da9ae344c336b0d08606406496ecf3ce0b5930bdec5fd6840c3e2de670b`;
  `results/results.json` SHA-256
  `5390fc4b387aef22158a20499072a1a00dd9557372a72efc2a3756c2a8963f22`;
  `results/run1.txt`/`run2.txt` SHA-256
  `f3d366df993d1a881554931aa1ab120508e712f3307b00ea1004681062eaa0d9` each.
  Independent check: proof cross-checked against Lean Bernstein proof
  structure (`BernsteinChang.lean:347-557`) and entropy route
  (`ChangEntropyIncrement.lean:454,675-1016`); numerics independently
  recompute $P_2,E,D$ from FFT and greedy-maximal dissociated sets from
  subset-sum distinctness mod $M$.
- **What failed, and why:** (i) Naive spectrum-size reading fails:
  $p=a\delta_0+(1-a)\mathrm{unif}(G)$ has $S_\tau$ = everything
  ($\tau\to a^2/8<a$) while dissociated bound holds — precise step:
  $|S_\tau|$ is not controlled, only dissociated subsets are (Phase 4
  F-c already). (ii) $\log(Mp_{\max})$ Bernstein variant insufficient:
  gives $\log M$ for minimizers ($p_{\max}\le1/D$ only), destroying
  $\log(MP_2)$ control; replaced by $L^2$ Cauchy factor $\sqrt{MP_2}$.
  (iii) Entropy route alone insufficient for all dissociated sets
  (active-indices only; e.g. $\{1,2\}\subset\mathbb Z_M$ dissociated but
  second index inactive) — used Bernstein instead. (iv) Lean inventory:
  no general-$p$ Chang theorem exists; closest are uniform-$A$
  (`BernsteinChang.lean:447,528,542`) and generic pieces
  (`sum_exp_bern_le:349`, `sum_mul_entropy_charValue_le:454`).
- **Retention:** Unique evidence: this note + `CHANG.md` (paper proof).
  Deterministic generated outputs: `results/results.json`, `run1.txt`,
  `run2.txt`, regenerable by the command above (byte-identical across
  runs recorded). Script is the reproducer. No files outside this track
  folder were modified; `experiments/INDEX.md` registration left to the
  coordinator (work restricted to this folder).
- **Next experiment or stopping reason:** STOP for the Chang question:
  bound verified on paper with explicit constant. Optional follow-up
  (not done here): formalize general-$p$ Theorem A in Lean by adding
  weighted analogues of `BernsteinChang.exp_avg_le_avg_exp:371` and
  `bernFun_avg_subset:400` plus the $L^2$-Cauchy step, reusing
  `sum_exp_bern_le:349` — proposed statement in `CHANG.md` §5. Remaining
  overnight gaps (intermediate-$D^*$ realizability, sparse hulls) are
  other tracks' questions.
