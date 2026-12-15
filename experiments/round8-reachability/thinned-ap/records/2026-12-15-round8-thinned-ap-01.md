# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round8-thinned-ap-01 / 2026-12-15 /
  Round 8 Track B subagent / `experiments/round8-reachability/thinned-ap/`
- **Exact claim, quantifiers and hypotheses:** Static one-step predecessor test for the
  deliberately thinned interleaved AP family: $\lambda=\log(2N)$, $A=C_0\lambda^3$
  ($C_0$ fixed), $k=\lceil\lambda/\log\lambda\rceil$, $P=\lceil kA^6\rceil$, distinct
  primes $p_j\in[P,2P]$ [PNT], $U=\bigcup_j\{x\in[1,N]:x\equiv1\ (p_j)\}$, $X:=U$,
  $F$ an independent $1/3$-thinning per distinct integer of the union $U^\bullet$ of
  AP interiors (first/last point of each AP in $[1,N]$ omitted before union).
  Claims: (1) $F\subseteq{\rm Mid}^{\rm dist}(X)$; (2) $|F|/|X|\to1/3$ and
  $N4^{-t_R}\le|F|\le N2^{-t_R}$; (3) $\alpha(X,F)\le O(k\lambda^2)=o(A)$;
  (4) metric (i)–(v) for $F$ [ML3REACH §0 exact form]; (5) pullback (RP)
  $\min_\rho|F\cap\rho|\ge N/[m(2A+1)^{t_R}]-1$ for all $m,\rho$.
  All "whp" = probability $\to1$ over the thinning as $N\to\infty$ through large
  values ($A=C_0\lambda^3$). Restricted family (intervals $[1,N]$, residue-1 prime APs);
  no arbitrary-host claim. Partial (one-step) test only — no chain from $[N]$ claimed.
- **Method and reason for testing:** Test whether the static package
  (i)–(v) $+$ (RP), known from ML3REACH §1.4/HCAP §4.3 to be satisfied by the full AP
  union $U$, also admits a *genuine cheap one-step predecessor* after $1/3$-thinning
  the target (for the full union Thm M forbids predecessors of size $\ge2|U|$).
  Paper proofs per claim (subset-sampling §B of RANDOM-THINNING reproved and adapted
  per-AP; union-$W$ Lemma U1 for $W$; component-wise uniform-energy proof for $D_{\rm low}$;
  CRT + Chernoff union bound for (RP)), with every brief sketch step challenged.
  HCAP §7 LG-extract display rechecked with the full cover $U$ as backbone.
  Feasible-size numerics are mechanism checks only (literal $P=kA^6\gg N$ at toy $N$).
- **Reproduce:** Working directory
  `experiments/round8-reachability/thinned-ap/`; Python 3.11.9, NumPy 2.4.6,
  OR-Tools 9.15.6755; seed 20261215 (`numpy.random.default_rng`).
  `python scripts/toy_family.py` (~2 min; CP-SAT $N=20000$ case time-capped 60 s,
  8 workers, status reported verbatim — feasible bracket may vary slightly
  between runs under parallel nondeterminism);
  `python scripts/analytic_scaling.py` (seconds, log$_{10}$ arithmetic, $C_0=1$).
  Peak disk: JSON outputs only (<1 MB).
- **Verdict:** proved on paper (modulo quoted PNT + standard Chernoff), with corrections:
  window suspicion in the brief refuted ($N/A^6$ is mid-window); (i),(ii) are whp, not
  deterministic, after thinning; $\alpha$ endpoint loss is 0 (no buffer needed) and the
  $O(k\lambda^2)=o(A)$ statement has an astronomically late crossover with proved constants;
  the brief's $E_{\rm unif}(F)\le81E_{\rm unif}(U)$ route is unjustified as stated
  (repaired component proof given); HCAP §7 LG-extract display as literally stated is
  insufficient with an oversized full cover (missing $|F_{\rm AP}|\le n+|D|$ side
  condition) — statement-level flaw, Thm LG/M unaffected.
  **Not** a chain from $[N]$, **not** a refutation of ML3-min. Numerics: numerical
  evidence only (toy), exact $\alpha=37$ OPTIMAL for the tiny toy instance only.
- **Evidence:** Proof record `THINNED-AP.md` §§A–G (unique proof record);
  numerics summary §H; `scripts/toy_family.py`, `scripts/analytic_scaling.py`;
  `results/toy_family.json`, `results/analytic_scaling.json`;
  hashes in `SHA256SUMS.txt` (same folder). Independent check: claim-1 and
  independent-set verifications are asserted in-script (exact integer checks);
  CP-SAT solutions re-verified independent in-script. Assumptions: PNT prime
  intervals in $[P,2P]$; Chernoff for Bernoulli/binomial sums.
- **What failed, and why:** Three brief routes failed as stated and were replaced:
  (a) "$E[r_F^2]=\frac13\frac23r_U+\frac19r_U^2\Rightarrow E_{\rm unif}(F)\le81E_{\rm unif}(U)$"
  — diagonal pairs retained w.p. $1/3\ne1/9$, ordered multiplicities, random $n^4$
  denominator, expectation-to-whp needs Markov loss; repaired in THINNED-AP.md §D.5.
  (b) Window worry "$n\asymp N/A^6$ below window by $A^2$" — misreads (iii):
  window is $[N4^{-t_R},N2^{-t_R}]\asymp[N/A^8,N/A^4]$ (§B).
  (c) HCAP §7 display applied with full cover $U$, $D=\varnothing$: display holds by
  $\asymp A^4$ but pool hypothesis of Thm LG is $0$ for $X=U$; missing oversize
  side-condition identified and quantified (§F). CP-SAT at $N=20000$ did not reach
  OPTIMAL in 60 s (FEASIBLE bracket $[90,101]$ reported) — a timeout, not a refutation;
  the tiny instance is OPTIMAL.
- **Retention:** `THINNED-AP.md` and this record are the unique proof/verdict records;
  scripts are unique sources; `results/*.json` are deterministic generated outputs
  (except CP-SAT feasible bracket, run-dependent) regenerable by the commands above.
  Never substitute this note for the JSON evidence.
- **Next experiment or stopping reason:** ML3-min remains open at repaired
  LG-extract (with $|F_{\rm AP}|\le n+|D|$ side condition) / ML3-reach-extract.
  Suggested next step in THINNED-AP.md §G: extraction statements must carry the
  oversize side-condition; a reachable counterexample would need a cheap chain
  $[N]\rightsquigarrow X\rightsquigarrow F$, of which only the last step is exhibited here.
