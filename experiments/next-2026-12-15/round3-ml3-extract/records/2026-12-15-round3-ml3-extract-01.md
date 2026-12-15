# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round3-ml3-extract-01 / 2026-12-15 / R3-B subagent / `experiments/next-2026-12-15/round3-ml3-extract/`
- **Exact claim, quantifiers and hypotheses:** ML3-extract′ (ML3.md §4.1): ∃D0,N0 ∀N≥N0 ∀F⊆[1,N] with span≥N−2(A+1)^{t_R}, maxgap≤(A+1)^{t_R}, N4^{−t_R}≤|F|≤N2^{−t_R}, W(F)≤N/(8A²), D_low(F)>D0 (A=C log(2N)³, t_R=⌈4log₂(2A)⌉), ∃s∈[2,n/(4A)] B_s(F,A)<2n, B_s=Σ_ρ2min(N/(2s)+1,A(F_ρ+1)). Chains: static single-set statement; N=|F₀|, n=|F_t|. Combined variant B^comb_s (partition of Z/2s) defined in ML3-EXTRACT.md §4.1.
- **Method and reason for testing:** Paper proof attempt via Cap-PR + metric package; exact two-AP computation; prime-AP union family search for simultaneous W≤thr, D_low→∞, B_s≥2n∀s. Reason: ML3 §4.3 flagged two-AP borderline and exact-α vs class-bound gap; test whether combined classes close EXT.
- **Reproduce:** ML3-EXTRACT.md §§3–6 (paper). Working dir this folder. No Lean. Quoted input: PNT prime intervals π(2X)−π(X)≫k.
- **Verdict:** refuted (EXT and single-modulus combined EXT, family in MD §5: k=⌈A^{2/5}⌉ primes in [X,2X], X≈kA⁶, density≈A⁻⁶; W≪thr, D_low≳k²/C₁→∞, B_s≫2n ∀s≤n/(4A), B^comb_s≥(A/8k)n). ML3-min itself not refuted (reachability open, MD §6.3). Two-AP: proved EXT holds there (MD §3, ML3 factor-2 corrected).
- **Evidence:** ML3-EXTRACT.md §§1–6,8 (unique proof record). Numerics records -02/-03. SHA-256: SHA256SUMS.txt in this folder.
- **What failed, and why:** EXT proof route fails at bounded-complexity extraction: hypotheses allow unbounded k with k²δ≲A⁻² (W), k²≫D0 (D_low), ∏p_i>n/(4A) (product out of budget). Metric Γ-clusters cannot see interleaved AP components (§6.1). Single-modulus combined bound also fails (§5.6, y_min>0 from out-of-support component).
- **Retention:** ML3-EXTRACT.md is the unique record; scripts/results in -02/-03 are supporting numerics. Regenerate via Appendix commands in MD.
- **Next experiment or stopping reason:** Simultaneous multi-modulus last-step capacity for ML3-min (§6.3); do not repeat single-modulus EXT/combined attempts (refuted here, cite this record).
