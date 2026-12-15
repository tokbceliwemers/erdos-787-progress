# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round8-tc-01 /
  subagent R8-D / `experiments/next-2026-12-15/round8-tc/`.
- **Exact claim, quantifiers and hypotheses:**
  (T1) For each $k\ge2$: system with $m=k-1$, $d=2k$, $\ell=k$,
  $B=\ell^2$, $p$ least even with $((4B)^k)^3\le2^p$, $X_i=[H]$
  ($i\in A$), $X_{j_0}=[\ell^3]^{A\times[H]}$,
  $F_i(x,y)=g(y_{i,x})$ ($g=1$ w.p. $1/\ell$, $=\ell^2$ w.p.
  $(\ell-1)/\ell^3$, else $0$), internal edges $\equiv1$, finite
  $H$ chosen after $(k,d,p,B)$: passes Row$_d$/C2$_d$/G2k
  (COVERAGE §1), ratio $R=1$, and TC1+TC2 (COVERAGE §4, sharp and
  weak) fail for every caps $T_i\in(0,\infty)$.
  (T2) Sequential scheme: for any ordering/$\delta>0$,
  $R\ge\delta^m{\mathfrak m}_m$, ${\mathfrak m}_m=\prod_i
  E_{\bar Q_{i-1}}[s_i]$; mass $\ge\eta'>0$ for uniform-$\mu_A$ /
  singleton-$A$; general greedy mass $\ge e^{-O(m)}$ ⟺ (SEQ).
  (T3) Ledger exponents for $d_0=k^a$; $d_0=\alpha k$ ($a=1$)
  gives $E=11$ conditional on $M''_\alpha$ ($\alpha>\alpha^*$).
  Arbitrary hosts throughout (no kernel455 restriction).
- **Method and reason for testing:** Verify the brief §D TC
  shortcut counterexample against COVERAGE §1/§4 definitions
  (exact $U_{r,s}$ via row multiplicities); formalise the
  sequential-exposure repair suggested after TC failure;
  audit the $E=2a+9$ / $2\alpha^*+9$ arithmetic in
  THRESHOLD/R6/COVERAGE §5 branch by branch.
- **Reproduce:** working directory
  `experiments/next-2026-12-15/round8-tc/`; command
  `python scripts/tc_check.py` (Python 3.11+, stdlib only,
  deterministic, no seeds). Output `results/run_log.txt`
  (exit 0, all assertions pass). §S1/S5 exact Fractions
  (float logs labelled); §S2–S3 exact enumeration;
  §S4 exact/log2 computations.
- **Verdict:** T1: TC1+TC2 shortcut **refuted** on a passing
  family (all caps); $M''_\alpha$ not refuted ($R=1$).
  T2: sequential inequality + subcases **proved on paper**;
  general (SEQ) **open** (exact obstruction to moment-only
  proof; candidate obstructions fail C2/G2k exactly).
  T3: $E(a)=2a+9$ for $a\le2$ **verified**; infimum
  $2\alpha^*+9\approx12.06$ **withdrawn** (coefficient/exponent
  conflation), corrected conditional $E=11$ at $d_0=\alpha k$.
  Unconditional $E=13$ unchanged.
- **Evidence:** `TC-CHECK.md` (proofs); `scripts/tc_check.py`
  SHA-256 `8F062C0A65C0C7B100EDCA4D1D57FFA90E639542B6F3154B4A478460D2A25810`;
  `results/run_log.txt`
  SHA-256 `765E15AF46630FDF6DF08E51FB32AF83DCC93AE49B6C2E8E8F7A0130142AEB6F`;
  `TC-CHECK.md`
  SHA-256 `55F1971DE48A2549FA73842000DAD446151D198FE350A0C274860F45D8E42BEE`
  (at filing; regenerate by rerunning script and rehashing).
  Independent checks asserted in script: miniature
  $E\prod C_i=1$, $C_i$ independence, brute $U_{2,2}$ vs formula,
  ${\mathfrak m}_m=E_Y\prod s_i$, $E(a)$ table.
- **What failed, and why:** (i) pointwise clamp/log TC — combined
  Jensen cap-invariant (TC-CHECK (1.1)) and $\approx k^{-(k-1)}$;
  (ii) Row/$E[g_i]=1$ ⇒ per-step survival — abstract
  $\pi_\ell^m$ obstruction, realisations fail C2/G2k (§3.4);
  (iii) "$a\ge\alpha$" — coefficient $\alpha$ in $d\ge\alpha k$
  substituted for exponent $a$ in $d_0=k^a$ (§4.2).
- **Retention:** `TC-CHECK.md`, this file, script and log are the
  unique record; log is deterministic generated output,
  regenerable by the command above. No Lean built/modified.
- **Next experiment or stopping reason:** prove (SEQ) for
  conditional means under sequentially tilted measures at
  $d\ge\alpha k$ via a centred row-profile leaf inequality, or
  exhibit a passing family with every ordering losing
  $\exp(-\omega(m))$; success gives weak $M''_\alpha$ and
  downstream $E=11$ (TC-CHECK §4.4).
