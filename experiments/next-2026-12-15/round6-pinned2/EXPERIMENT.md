# Experiment record — 2026-12-15-round6-pinned2-01 (Track R6-B)

- **Claim tested:** M′′_{d≥k} (per-insertion ratio $E_{\mu_A}H\ge e^{-C|A|}$
  for $d\ge k$, PINNED §2/§6 exact form) via uniform→$\mu_A$ transfer
  ($\|\!d_i\!\|_2$ bounds from Row/C2/G2k moments, hypercontractivity,
  Gram-diagonal) and resummation ($\sum\mathrm{Var}\le Cm/d^2$ weakened to
  $Cm/d+C'm/k$); counterexample search at $d\ge k$.
  Quantifiers: all $k$, $d\ge k$, finite nonempty $X_i$, per-edge
  heterogeneous $F_{ij}\in[0,B]$, even $p$, $((4B)^k)^3\le2^p$.
- **Method:** verbatim Lean tilt definitions (`Sub435Gram435`: `term`,
  `one_pivot`, `tilt` 250–322, `weighted_pivot` 326–360); column-cover
  construction = R5 N2 partition family at Row$_d$ equality
  ($F_{j,k-1}=\varphi_j(y)$, disjoint zero blocks, $v=(1-1/d)/(1-q)$)
  with exact Fraction test verification; scaled-quotient homogeneous
  variant; threshold $D_k$ (monotonicity in $d$ + asymptotics
  $\alpha^*=2/(2-\ln2)$); controlled-moment table from grid monotonicity;
  $\|d_i\|_2$/hypercontractivity counterexamples on truncated family;
  heterogeneous Gram-diagonal counterexample (𝔅/0 × partition, via
  R4 §2.2 existence argument); comparison families (unscaled quotient,
  tensor, spike) at $d\ge k$.
- **Reproduce:** Python 3.11+, stdlib only, deterministic.
  `python scripts/refute.py` (output `results/run_log.txt`, exit 0).
- **Verdict:** M′′_{d≥k} **refuted** (column-cover family: ratio $0$ at
  $d=k$, every $k\ge4$; minimal exact instance $k=d=4$, $v=9/8$,
  $E\varphi^2=27/32$, $E\varphi^8\approx1.7105\le2$; parametric refutation
  for $k\le d\le D_k$, $D_k/k\to\alpha^*=1.53039\ldots$).
  $\|d_i\|_2\le C$ **refuted** at $d=k$ ($\|d\|_2^2=k-1$ on truncated
  family). Corrected Gram-diagonal $C(1/d^2+1/k)$ **refuted**
  (heterogeneous). $\sum\mathrm{Var}$ resummation **insufficient**
  (coverage $\sum q_j=1$ binding, all ANOVA orders). Refined
  M′′_{d≥αk} ($\alpha>\alpha^*$) **open** at transfer-of-coverage.
  Conditional refined downstream: $E=2a+9$ ($a\ge\alpha$), infimum
  $2\alpha^*+9\approx12.06$, `mmin` unchanged; literal $a=1$/$E=11$
  withdrawn. Unconditional $E=13$ unchanged.
- **Evidence (SHA-256):**
  - `PINNED2.md` `b00bd5a96304dbca7142d12d35e4fefb70a6d35d549cae5d88df8e58716cc8ac`
  - `scripts/refute.py` `bb5608e2f609edbf03944dea275ef9bbde14233c37548f5c4c1b13889358c638`
  - `results/run_log.txt` `0eab5174cd680501e7aca21893298a15e4a8ba90c92736d1918cc8eca3bf2aa9`
  (Hashes on final files; this EXPERIMENT.md is not self-hashed.
  PINNED2.md hashes predate only this EXPERIMENT.md creation.)
- **What failed and why (precise steps):**
  (i) Literal M′′$_{d\ge k}$: column-cover partition of $Y$ into $k-1$ zero
  blocks at Row$_d$ equality — G2k slack $(1-1/d)^{2k}\approx e^{-2}$ at
  $d=k$ missed by mean-$1$ normalisations (PINNED2 §2–3).
  (ii) $\|d_i\|_2$ transfer: denominator $E\prod\mathrm{mean}_j=1/(k-1)$ by
  coverage while numerator $O(1)$ (§4.2).
  (iii) Hypercontractivity: degree-1 rare-block indicator, general
  alphabets (§4.3).
  (iv) Gram-diagonal corrected form: 𝔅$^2/(8k)$ scaling (§4.4).
  (v) $\sum\mathrm{Var}\le Cm/d+C'm/k$: holds ($\to1$) on counterexample
  yet ratio $0$; $\sum q_j=1$ coverage is $m$-th order (§5).
- **Retention/regeneration:** all evidence in this folder only; script
  deterministic (exact Fractions + float logs for large grid exponents),
  no external data, no seeds.
- **Next step:** prove/refute refined M′′$_{d\ge\alpha k}$ ($\alpha>\alpha^*$)
  for general kernels (transfer of coverage under $\mu_A$ without
  $\|d_i\|_2$); kernel455 route for $a<\alpha^*$ separate.
  Registration in `experiments/INDEX.md` left to coordinator (scope: this folder only).
