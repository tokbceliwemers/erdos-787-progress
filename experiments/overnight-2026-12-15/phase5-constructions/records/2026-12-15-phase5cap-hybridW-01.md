# Erdős #787 experiment record

- **ID / date / investigator / track:** `2026-12-15-phase5cap-hybridW-01` /
  2026-12-15 / Phase-5 adversarial-construction subagent / overnight capacity track.
- **Exact claim, quantifiers and hypotheses:** Phase-1 hybrid family
  (literal: $q=\lambda^{-1/2}$ shared Bernoulli backbone, two concentric
  blocks $\ell_i=N/(2\cdot3^i)$, $i\le h=\lfloor\log\lambda/(4\log3)\rfloor$;
  toy finite scaling $N=20000,q=0.08$): does $W(F_i)$ fall below the retention
  threshold $N/(8A^2)$, $A=C\lambda^3$, at reachable $i$, refuting retention (R)?
  Restricted family (integer grid, partial chain, terminal cost unpaid).
- **Method and reason for testing:** $W$ bracket $[1/E(p),|F+F|]$ exact by FFT
  convolution (uniform / backbone-uniform / optimizer candidates) + float
  $\psi$-dual brackets (Phase 2 §3.3 form); monotonicity $W(F_i)\ge W(R\cap I_i)$.
  Test of coordinator estimate $W\approx1.5\ell_i$.
- **Reproduce:** workdir `phase5-constructions/`; Python 3.11.9, NumPy 2.4.6,
  SciPy 1.16.3; seed 20261215; `python scripts\run_experiments.py hybrid`,
  `python scripts\psi_check.py`. Runtime ~50 s.
- **Verdict:** **retention holds (proved modulo quoted §C-type moment bound,
  whp, literal regime) + numerical evidence (toy). Coordinator
  $W\approx1.5\ell_i$ estimate refuted.** No defeat of (R).
- **Evidence:** `CONSTRUCTIONS.md` §2 (theorem + table: toy
  $W(F_1)\in[32350,32446]$ float-$\psi$, $[18851,37965]$ exact bracket,
  backbone-only $W_{lb}=28413$; $D_{cand}=22.7$);
  `results/results.json` (`HYB_phase1_toy_scaled`), `results/psi_brackets.json`.
  Realization uncovered $0,1,1$; ratios $0.385,0.460,0.590$ (step-2 ratio fails
  at toy $q3^3=2.16$ — crossover mechanism). $\alpha_{lb}=410,114,106$
  (lower bounds only); literal-regime $\alpha\le1400\lambda^3$ quoted from
  Phase 1 `REFUTATION.md` §5.D (not re-proved here).
- **What failed, and why:** the defeat attempt — $W$ does not collapse because
  monotonicity + backbone uniform $p$ give $W(F_i)\ge W(R\cap I_i)\approx\frac32N$;
  blocks-only capacity $\Theta(\ell_i)$ is irrelevant to $\min_pE$.
  Toy step-2 ratio failure is the finite shadow of the $h$ cap (§7 T1).
- **Retention:** this note + `CONSTRUCTIONS.md` are the unique records;
  `results/*.json` are deterministic regenerations (seeded).
- **Next experiment or stopping reason:** STOP for hybrid-as-defeat.
  Hybrid extension past $h$ is capped by T1 (§7): $T\le3\log_2\lambda+O(1)$,
  $T/t_R\to\le1/4$ (necessary conditions); proved-hitting cap is Phase-1 $h$.
