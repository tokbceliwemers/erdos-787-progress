# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round2-computational-01 / 2026-12-15 / Round 2 Track R2-E (subagent) / `experiments/next-2026-12-15/round2-computational/`
- **Exact claim, quantifiers and hypotheses:**
  (T1) For universes POS_N=[1..N] (N∈{32,48,64,96,128}), SYM_S=[-S..S]
  (S∈{16,24,32,48,64}), and UNRESTRICTED, and each n=25..64 (n≤|U|), explicit
  hosts A⊆U with |A|=n and exact M(A)=α(G_A) (sum form: edge iff distinct
  x+y∈A) are exhibited; values compared with known g(n) (repo
  `data/verified_1_100.txt`: 5@25–31, 6@32–43, 7@44–59, 8@60–64; minimality is
  that file's claim, not re-proved). Restricted values are best-found upper
  bounds on restricted minima (no optimality claim except finite exactness of
  the named hosts).
  (T2) Structure/D/W/Fourier quantities computed exactly (D_unif, E_num) or
  bracketed (W) for those hosts; interval/random baselines at matched n,U.
  (T3) Completed midpoint chains (construction STATUS §1): F_{i+1}⊆distinct-pair
  midpoints, |F_{i+1}|=ceil(|F_i|/3), K=Σa_i including terminal |F_last|;
  strategies uniform/uniform-best20/topm/greedy-hitting; α_i exact where
  labelled (40/41 chains fully exact; the [1..337] reference chain is
  feasible-lb at early steps and labelled K_lb). No asymptotic claim.
  (T4) Independent re-verification (separate code path, stdlib+OR-Tools only).
- **Method and reason for testing:** scale Track 7's n≤24 exact/structured
  search to n=25..64 with (A) structured sweep (intervals/APs/core+shells+
  endpoint(s)/two-block/verified affine images), (B) screened-exact α
  evaluation (greedy lb + colouring ub; capped B&B; CP-SAT fallback; 0
  unresolved), (C) greedy deletion descent + 1-deletion closure (230
  improvement records), (D) annealing + 1-swap polish (19 cases), (E) CEGIS v3
  decision attempts on 6 remaining gaps (all TIMEOUT — inconclusive).
  Chains per construction §1 with exact α_i; structure per Track 7
  `fourier_metrics` + phase2 `capacity.py` D/W methods.
- **Reproduce:** workdir `experiments/next-2026-12-15/round2-computational/`;
  Python 3.11.9, OR-Tools 9.15.6755, NumPy/SciPy (capacity optimiser).
  Commands (run order matters — stages update bests in place):
  `python scripts\run_search2.py` (sweep; deterministic except crc32-seeded
  greedy screening), `python scripts\descent_closure.py`,
  `python scripts\anneal2.py` (seeds in CASES), `python scripts\cegis_cases.py`
  (seeds/times in CASES), `python scripts\chains2.py`,
  `python scripts\structure2.py` (baseline seed 20261215),
  `python scripts\verify2.py`, `python scripts\analysis2.py`,
  `python scripts\make_tables2.py`.
  Runtimes: sweep ≈325s total across universes; descent+closure 642s;
  anneal 503s; CEGIS 636s; chains ≈40s; structure/verify/analysis minutes.
- **Verdict:** numerical evidence only (finite exact host/chain facts as
  labelled in COMPUTATIONAL2.md; no Lean, no asymptotic proof). Headline:
  no host below known g found; SYM64/SYM48 track g until width binds;
  POS128 follows M≈2.87+n/6 staircase (best-found); extremal hosts are
  low-D_unif (1.57–2.68) few-AP core+shell+endpoint sets; min-M hosts give
  no midpoint-chain advantage over intervals (greedy hitting −15–25% K at
  fixed F₀, exact finite α_i). CEGIS gaps inconclusive (timeouts).
- **Evidence:** `COMPUTATIONAL2.md`; `results/search_results2.json`,
  `results/descent_closure.json`, `results/anneal_results.json`,
  `results/cegis_cases.json`, `results/chains2.json`,
  `results/structure2.json`, `results/tables.md`,
  `results/pattern_analysis.json`, `results/verification2.json`
  (ALL_PASS: 346 hosts CP-SAT OPTIMAL + decision INFEASIBLE, 161/161
  backtracking proofs for n≤40, 41/41 chains PASS);
  `instances/best_<U>_n<NN>.json` (346 hosts with witness B + SHA-256 each);
  `SHA256SUMS.txt` (post-final hashes; regenerate via
  `python scripts\make_hashes2.py`).
  Independent check: `scripts/verify2.py` (no imports from core/alpha_fast).
- **What failed, and why:** (i) CEGIS v1 (Track7-style single-witness clauses)
  stalled at α=8–9 for SYM32 n=25,k=5 in 60s — replaced by v3 (many greedy
  clauses/candidate; solves that case in <1s with hint, still timeouts on the
  6 open gaps at 90–150s each: clause learning too slow at n=60–64).
  (ii) Uncapped Track-7 B&B blew up on sparse sweep candidates (>120s for
  4000 random candidates in benchmark) — replaced by screened-exact
  evaluation. (iii) Annealing found no improvement in 17/19 cases.
  Timeouts are not refutations; no INFEASIBLE was obtained.
- **Retention:** all files in this folder are retained; results JSONs and
  instance files are deterministic generated outputs regenerable by the
  commands above (regeneration changes nothing except wall-time fields).
  `scripts/core.py` and `scripts/capacity.py` are byte-copies of Track 7 /
  overnight phase2 sources (attribution in COMPUTATIONAL2.md §8).
  This note does not replace the evidence files.
- **Next experiment or stopping reason:** stop (budget). Follow-up if
  commissioned: longer/symmetry-exploiting CEGIS on the six §5 decision
  problems (SYM64 n=64 k=9; SYM48 n=64 k=9; SYM48 n=60 k=8 sym;
  POS128 n=25 k=6; SYM32 n=44 k=7; SYM64 n=60 k=7 sym), and per-step-optimal
  Y at the first chain step for n=48–64 (currently only |F|≤21 references).
  INDEX.md registration: not edited (user scope constraint: work only in
  this folder) — proposed row: `2026-12-15-round2-computational-01 |
  round2-computational | extremal search n=25..64 + structure + chains |
  numerical evidence only | round2-computational/COMPUTATIONAL2.md | CEGIS
  gaps §5`.
