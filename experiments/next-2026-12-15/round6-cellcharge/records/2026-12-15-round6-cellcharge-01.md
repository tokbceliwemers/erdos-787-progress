# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round6-cellcharge-01 /
  2026-12-15 / R6-D subagent / `experiments/next-2026-12-15/round6-cellcharge/`
  (new track folder; work confined there per tasking — registration in
  `experiments/INDEX.md` is left to the parent coordinator).
- **Exact claim, quantifiers and hypotheses:** For every finite positive host
  $A\subset\{1,\dots\}$, with descending-greedy picks $b_1>\dots>b_k$,
  first-blocker cells $C_i$, $c_i=|C_i|$, $q_{i+1}=\#\{j\le i:b_j\ge2b_{i+1}\}$,
  $E_i=\binom i2-\sum_{j\le i}c_j$, $N_{i+1}=\#\{a\in C_{i+1}:a+b_{i+1}
  \text{ non-pick}\}$: **(OPEN STEP, R5 §5.5)** $|N_{i+1}|\le q_{i+1}+E_i$ for
  all $i$ (sufficient, with $E_i\ge0$, for $(\star\star)$
  $\sum_{j\le i}c_j\le\binom i2$). Tested against arbitrary positive hosts
  (no interval/family restriction in the refuting instances).
- **Method and reason for testing:** Paper analysis of the §5.5 induction
  (blocker bundling, pair injections) to find the exact failure point;
  targeted construction (add a low cluster under a new pick $p$ reusing the
  saturated top-difference targets $D$); scans of 271 pre-existing hosts;
  90 small layered variants; fixed-$n$ swap annealing at $n\le400$;
  depth-1/depth-2 layered families for corrected-potential fits.
- **Reproduce:** workdir
  `experiments/next-2026-12-15/round6-cellcharge/`; Python 3.11, stdlib only.
  Commands (in order): `python scripts\scan_existing.py`,
  `python scripts\quick_test_layered.py`, `python scripts\quick_test_multi.py`,
  `python scripts\inspect_steps.py`, `python scripts\blocker_detail.py`,
  `python scripts\layered_family.py`, `python scripts\small_variants_and_fits.py`,
  `python scripts\anneal_excess.py --seconds 12 --seed 99`,
  `python scripts\test_ascending.py`, `python scripts\verify_instances.py`.
  Seeds are recorded in each instance JSON and in `CELLCHARGE.md` §8.
  Runtimes: scan $\sim$10 s; layered family $\sim$20 s; verifier $\sim$30 s;
  annealing 24 s total. No Lean builds.
- **Verdict:** **refuted** — OPEN STEP, $(\star\star)$, (C-cell) and $(\star T)$
  are false for arbitrary positive hosts. Smallest clean instance in the
  tasked range: $s=20$ layered single-extra-pick host, $n=268$, $k=21$:
  $|N_{21}|=57$, $q_{21}=20$, $E_{20}=0$, excess $+37$, $E_{21}=-37$.
  Infinite single-layer family proved on paper (`CELLCHARGE.md` §4,
  deterministic part fully proved; existence of $S$ with
  $|X|/\binom s2\to1/3$ by a Bernoulli-model moment argument with all
  configuration counts named, §4.2). No finite $\alpha$ in
  $\sum_{j\le i}c_j\le\alpha\binom i2+\beta i+\gamma$ (depth-1-multi fit
  $\alpha(t)\approx t/18$); no fixed-degree polynomial potential suggested
  by depth-2 data (both labelled numerical + probabilistic sketch, not
  load-bearing for the refutation).
- **Evidence:** `CELLCHARGE.md` §§3–5 (proof attempt failure points, §4.1
  deterministic theorem, tables); `results/scan_existing.json` (271 hosts,
  global max excess 0; set-vs-bitmask greedy crosscheck),
  `results/layered_family.json`, `results/small_variants_and_fits.json`
  (90 variants, 73 positive), `results/anneal_excess.json` (dyadic seed:
  7967 iters, best excess 0; layered seed: 10615 iters, 0 accepted, best = seed),
  `results/verify_instances.json` (independent naive verifier, all 8 instances pass),
  `results/ascending_greedy.json`.
  Instances (unique evidence, preserve byte-for-byte):
  `instances/layered_single_s20.json` (also `anneal_best_layered_s20.json`,
  same host), `layered_single_s30.json`, `layered_single_s40.json`,
  `layered_depth1multi_t20.json`, `layered_depth1multi_t30.json`,
  `layered_depth2_t16.json`, `layered_depth2_t20.json`.
  SHA-256 for all files except `SHA256SUMS.txt` itself:
  `SHA256SUMS.txt` in the track folder (generated last, after this record).
- **What failed, and why:** The charging step fails at the multiplicity
  bundling sub-step: targets for the new pick $p$ share blockers ($m_f>1$),
  and the excess $\sum_f(m_f-1)$ cannot be paid by $q_{i+1}$ (only $s$ large
  picks) plus $E_i$ when the previous stage saturates (★★) exactly
  ($E_i=0$, top-difference stage, where the pair injection is a bijection).
  Per-cell bundling also fails verbatim (dyadic $f=18$: $m_f-1=15$ vs
  $|C_f\setminus N_f|=0$). Annealing from dyadic found nothing (excess $\le0$
  in 7967 iterations) because the refuting structure needs a coordinated
  low cluster, not single swaps. The $\Omega(\sqrt n)$ assembly from (★★)
  (constants verified in `CELLCHARGE.md` §7: matching $\sqrt2$ at dyadic
  $n_t=2t^2+4t+1$) is therefore vacuous as a proof route; it is **not** a
  counterexample to $M_{\rm pos}(n)=\Omega(\sqrt n)$ (refuting hosts have
  $M(A)\ge97$ at $n=268$ via ascending greedy).
- **Retention:** Instances above are the unique evidence (smallest:
  $s=20$, $n=268$). All other outputs regenerate deterministically from the
  scripts/seeds. `scripts/greedy_potential_r5_copy.py` and
  `scripts/counterexample_family_r5_copy.py` are byte copies of R5 originals
  kept for provenance (crosscheck use only); new code is
  `scripts/cell_lib.py`, `scripts/layered.py`. Exploratory
  `quick_test_*.py` scripts are retained as run records.
- **Next experiment or stopping reason:** STOP for the greedy-cell route:
  $(\star\star)$/OPEN STEP are refuted, and depth families indicate no
  $i$-only polynomial potential for $\sum c_j$ exists. Suggested next track:
  cell/potential theory for a *different* independent-set rule (e.g.
  ascending or random-order greedy, where the layered hosts have huge
  independent sets), or a direct proof of $\Omega(\sqrt n)$ for $M(A)$ not
  factoring through descending-greedy $k$. Register in
  `experiments/INDEX.md` (ID above, verdict "refuted", evidence
  `round6-cellcharge/CELLCHARGE.md`) — pending parent coordination since this
  track was confined to its own folder.
