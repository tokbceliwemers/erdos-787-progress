# Experiment record — 2026-12-15-round5-pinned-01 (Track R5-B)

- **Claim tested:** Averaged pinned ratio M′′ (PIVOT-LEMMA-M §6):
  $Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H_{A,j_0}\ge e^{-C|A|}$ for all insertions,
  all systems passing Row$_d$/C2$_d$/G2k, as the collective-pivot step
  implying PIVOT′ ($d=k^a$, any $a>0$) and downstream $E=2a+9$.
  Quantifiers: all finite nonempty $X_i$ (no size hypothesis in R4 statement),
  $d\ge2$, $B\ge1$, even $p\ge2$, $((4B)^k)^3\le2^p$.
- **Method:** verbatim Lean definitions (`Sub435Gram435.weighted_pivot`,
  `Sub441GraphInd.pivot_term_abs_le438/two_sided438`); equivalence analysis
  of M′′ variants vs global/sharp PIVOT′; quotient-collision construction
  $F=\mathbf1_{x_1\ne y_1}$ on $[d]\times T$ with exact test verification;
  $B\le1$ union-bound proof for $d\ge k$; product-lemma/ANOVA/Gram-diagonal
  induction attempt with family counterexamples to marginal invariants;
  exact finite-model searches: N2 concentrate-then-kill, N3 hierarchical
  two-coordinate, N4 Potts+kill (partitions/histograms).
- **Reproduce:** Python 3.11.9, stdlib only.
  `python scripts/pinned.py` then `python scripts/search.py`
  (combined output in `results/run_log.txt`, exit 0 both).
  Note: `pinned.py` §§3–5 are the $\rho=1$ / small-$M$ versions;
  `search.py` Searches A–C supersede them (coverage $\rho=mq<1$,
  histogram UG for large $M$). `pinned.py` §§1,2,6 stand as labelled.
- **Verdict:** M′′ **refuted** as stated (quotient family, $d<k$, ratio $0$
  at $|A|=d$, any $|X_i|$; minimal $d=2,k=3$). PIVOT′ literal refuted for
  $d<k$. M′′$_{d\ge k}$ **open** (transfer+resummation step, PINNED §4.4–4.5);
  $B\le1$ subcase proved. Gram-diagonal $\le C/k^2$ refuted; corrected
  $C(1/d^2+1/k)$ consistent, unproved. Conditional: M′′$\Rightarrow(\star)
  \Rightarrow E=2a+9$; infimum $11$ for $a\ge1$ literal-restricted,
  infimum $9$ only under kernel455-form hypothesis (named, unproved).
  Unconditional $E=13$ unchanged.
- **Evidence (SHA-256):**
  - `PINNED.md` `bee4c61e80412b120c3f0e80388126e9000737288aa7560f2e79e6717d303927`
  - `scripts/pinned.py` `6003fdf02648d5b556f0b597d0cb4331e068f79655dc37031309d552af3f19be`
  - `scripts/search.py` `cbcffed285c70667d49a7500cb11002c7663bfbb707386b89380e9182746ad48`
  - `results/run_log.txt` `1374d8372eb3a16b5cc850b0e085ed7cd1a4b83605fc0144015984ed3c41cab6`
  (Hashes computed on final files; this EXPERIMENT.md is not self-hashed.)
- **What failed and why (precise steps):**
  (i) Literal M′′/PIVOT′ at $d<k$: quotient pigeonhole, ratio $0$ (PINNED §3.1).
  (ii) $\sum\mathrm{Var}_{\mu_A}\le Cm/d^2$ (and absolute $O(m)$): false on
  quotient/random-sign/$\mathfrak B0$; marginals cannot detect coverage loss (§4.2).
  (iii) Gram-diagonal $\le C/k^2$: false on spike ($\approx1/d^2$) and
  partition ($\approx1/k$) (§4.3).
  (iv) Ratio-bootstrap transfer uniform$\to\mu_A$: needs $\|d_i\|_2$ for
  doubled graph = M2 itself; growth $e^{O(m^2)}$ vs gains $e^{-O(m^2/d)}$
  does not close for $a<1$ (§4.4).
  (v) Size rescue $|X_i|\ge k/m_{\min}$: quotient $\times T$ refutes (§3.1).
- **Retention/regeneration:** all evidence in this folder only; scripts
  deterministic, no seeds (exact enumeration/log-space sums), no external data.
- **Next step:** M′′$_{d\ge k}$ general-$B$ proof (transfer+resummation) or
  $d\ge k$ counterexample; M′′$_{\rm kernel455}$ for $d<k$ (sum-form input).
  Registration in `experiments/INDEX.md` left to coordinator (scope: this folder only).
