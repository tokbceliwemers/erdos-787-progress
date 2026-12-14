# Erdős #787 experiment record

- **ID / date / investigator / track:** `2026-12-15-phase5cap-greedy2d-01` /
  2026-12-15 / Phase-5 adversarial-construction subagent / overnight capacity track.
- **Exact claim, quantifiers and hypotheses:** (a) GREEDY: at $N=900$, choosing
  each layer to minimise $W$ among candidates with $\alpha_{lb}$ within
  $1.3\times$ of uniform — does $W$ collapse faster than uniform choice while
  staying "cheap"? (b) 2D: rotating strips / slab-unions in $[48]^2$
  (carry-free $\mathbb Z^2\to\mathbb Z$ embedding) as one-step targets —
  cheapness and $W$ vs product-random? Restricted toy families, partial chains.
- **Method and reason for testing:** per-candidate exact $W$ brackets
  ($[W_{lb,best},|Y+Y|]$, optimizer float) + $\alpha_{lb}$ greedy search
  (lower bounds only; eligibility is an $\alpha_{lb}$ proxy, explicitly not
  an $\alpha\le A$ proof). 2D: slice-lemma obstruction + verified
  independent-set searches.
- **Reproduce:** workdir `phase5-constructions/`; seed 20261215;
  `python scripts\run_experiments.py greedy`, `...\ twod`,
  `python scripts\posthoc_greedy.py`.
- **Verdict:** **inconclusive as constructions; no defeat (numerical evidence
  only).** GREEDY steps 0–1: hybrid chosen, $W_{ub}$ gains $4$–$7\%$ with
  overlapping brackets (ordering uncertified). Step 2 ($n=100$): AP bracket
  $[233,290]$ disjoint from uniform $[401,460]$ but $\alpha_{lb}/n\approx0.4$
  for all candidates (vacuous eligibility). Large-$W$-reduction candidates
  (interval/AP) have $\alpha_{lb}=300,301$ at step 0. 2D: strip
  $\alpha_{lb}=366$–$393$, slab-union $193$, interval-$x$ $723$ vs
  product-random $55$; $W$ stays $\Theta(N_0)$ except interval-$x$ (low-$D$,
  catastrophic $\alpha_{lb}$).
- **Evidence:** `CONSTRUCTIONS.md` §6 (candidate tables);
  `results/results.json` (`GREEDY_capacity_descent_small`, `TWOD_strips_slabunion`;
  2D sets verified independent except interval-$x$ brute-force cap, labelled).
- **What failed, and why:** minimising $W$ s.t. an $\alpha_{lb}$ proxy inherits
  the proxy's blind spots (CON-07 lesson); strip targets suffer slice/blow-up
  independent sets (CON-09 mechanism, slab-union follow-up tested here for the
  first time at this scale: still $3.5\times$ product-random $\alpha_{lb}$).
- **Retention:** this note + `CONSTRUCTIONS.md` unique records; JSONs regenerable.
- **Next experiment or stopping reason:** STOP for greedy/strip routes as
  tested. Open room (§9): intermediate-$D^*$ constructions with a *proved*
  hitting bound — none found here.
