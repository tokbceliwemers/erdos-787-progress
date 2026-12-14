# Erdős #787 experiment record

- **ID / date / investigator / track:** `2026-12-15-phase5cap-collapse-01` /
  2026-12-15 / Phase-5 adversarial-construction subagent / overnight capacity track.
- **Exact claim, quantifiers and hypotheses:** Do the $W$-collapsing families
  INT (central interval), APSTEP (nested AP steps $D=3,9,27$), BLOCKAP
  (periodic mod 48), and RAND (uniform thinning control) give genuine chains
  with $\alpha_i\le A=C\lambda^3$ and $W(F_t)\le N/(8A^2)$ at $t\approx t_R$?
  Restricted families on $[N]$ (integer pool), partial chains.
- **Method and reason for testing:** exact $W$ brackets (uniform/optimizer,
  $|F+F|$); $\alpha$ lower bounds by (i) proved slab/gap and residue-class
  independent sets (verified in code), (ii) heuristic $\alpha_{lb}$ search,
  (iii) CP-SAT exact $\alpha$ at $N=320$. $D_{unif}$/$D_{cand}$ per layer.
- **Reproduce:** workdir `phase5-constructions/`; seed 20261215;
  `python scripts\run_experiments.py int|apstep|blockap|rand|exact`,
  `python scripts\posthoc_D.py`. Python 3.11.9 / NumPy 2.4.6 / SciPy 1.16.3 / OR-Tools.
- **Verdict:** **refuted as defeats (proved lower bounds on $\alpha$).**
  INT/APSTEP: $W=\Theta(n_i)$ collapses but $\alpha_i\ge n_i/3$-scale proved
  (slab $2000,667,223\dots$; residue classes $2000,667,222$; exact
  $\alpha=108,109$ optimal at $N=320$). BLOCKAP: $\alpha_{lb}=812$ step 0,
  $W$ stays $\Theta(N)$. RAND: retention holds ($W_{lb}\approx9000$ at
  $n=667$), $\alpha_{lb}$ climbs $36\to115$; asymptotic cheapness/stopping
  quoted from RANDOM-THINNING §§B–C [proved modulo quoted].
- **Evidence:** `CONSTRUCTIONS.md` §§3–5 tables; `results/results.json`
  (`INT_central_interval`, `APSTEP_nested`, `BLOCKAP_periodic48`,
  `RAND_uniform_control`, `exact_alpha_small`: uniform $\alpha\in[30,52]$
  CP-SAT feasible/bound, AP $109$ optimal, interval $108$ optimal).
  One CP-SAT edge-alignment bug found by sanity check (implausible $\alpha=275$),
  fixed, cross-checked vs brute adjacency — quoted values are post-fix.
- **What failed, and why:** small-sumset targets (interval/AP) collide with
  slab/residue independent sets from any spread source; periodic blocks collide
  with gap sets; random thinning keeps $|F+F|=\Theta(N)$ hence $W=\Theta(N)$
  while $\alpha$ crosses budget at $p\sim\lambda^{-3}$ (§C).
- **Retention:** this note + `CONSTRUCTIONS.md` unique records; JSONs regenerable.
  APSTEP 1-point fill artifacts recorded (sumset/$D_{cand}$ inflation).
- **Next experiment or stopping reason:** STOP for these families as defeats.
  $D$-regimes: INT/AP low-$D$ ($D_{unif}=1.5$) but invalid chains; RAND
  intermediate $D\approx1/p_i=O(A)$ at cap (never Phase-4 gap centre $A^3$).
