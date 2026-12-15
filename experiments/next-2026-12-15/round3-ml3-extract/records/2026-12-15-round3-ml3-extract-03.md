# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round3-ml3-extract-03 / 2026-12-15 / R3-B subagent / `experiments/next-2026-12-15/round3-ml3-extract/`
- **Exact claim, quantifiers and hypotheses:** k prime-AP union F=∪ᵢ{x∈[1,N]:x≡0 mod pᵢ} (script residue 0; proof MD §5 uses residue 1, same counts ±1): (A) fixed density δ=0.01, N=2,000,000, k=2..6, A_cap=δ^{−1/6}≈2.15 toy: min_{2≤s≤n/4A}B_s/(2n)>1 and D_unif≈k². (B) crossover k=4 primes 31,37,41,43, N=30000, A_cap=6: B_s scan. Hybrid: blocks+Bernoulli(q=0.03) backbone, N=20000, seed 20261215, A_cap=10 toy. All A_cap are toy parameters, NOT literal C log(2N)³ (crossover labelled in MD §7).
- **Method and reason for testing:** Exact B_s scans (np.bincount residues); exact-FFT E_unif/D_unif (rounding <1e-11); D_low≥D_unif proved in MD §5.4, so D_unif is a rigorous lower bound on D_low for toy sets. Reason: test §5 scaling mechanisms (product>budget, D_unif~k² self-energy domination when k²δ<1).
- **Reproduce:** `python scripts/kap_counterexample.py` (minutes); `python scripts/hybrid_B.py`. Python 3.11.9, NumPy 2.4.6. Seeds: hybrid 20261215 only.
- **Verdict:** numerical evidence only (Toy scaling). (A) min B_s/(2n)=1.33,1.63,1.77,1.87,1.94 for k=2..6 (argmin p₁, product>budget); D_unif/k²=1.47,1.41,1.32,1.23,1.13. (B) min B_s/(2n)=4.33. Hybrid: min B_s/(2n)=3.94, W_lb/thr_toy=371 (premises fail, SparseCl). Asymptotic refutation itself is paper proof MD §5, not these toys.
- **Evidence:** `results/kap.json`, `results/hybrid.json`, `results/summary.md`. SHA-256: SHA256SUMS.txt.
- **What failed, and why:** Toy W/thr ratios >1 in (A) — labelled crossover: asymptotic proof needs A large with k²δA²≪1 (MD §5.3); at A_cap≈2.15 this fails. No timeouts; timeout is not a refutation and none is claimed from numerics.
- **Retention:** JSON deterministic (hybrid seed fixed); regenerate by commands above.
- **Next experiment or stopping reason:** None here; see record -01 next step (multi-modulus capacity).
