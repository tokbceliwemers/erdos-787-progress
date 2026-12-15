# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round5-mixextract-02 / 2026-12-15 / R5-A subagent / `experiments/next-2026-12-15/round5-mixextract/`
- **Exact claim, quantifiers and hypotheses:** Loss variant $\star_\Lambda$: ∃ mixed cover with $|U|<2n$ and $\rho:=A(\sum B_i^{\rm mix}+1)(r+1)/(2n-|U|)\le\Lambda$, for arbitrary $F$ satisfying (i)–(v) of record -01. Question: weakest $\Lambda$ sufficient for retention via Theorem M (MULTIMODULUS §3.3) + low-$D$ (Track 4), and whether poly($A$)/log loss beats ${\rm thr}=N/(8A^2)$.
- **Method and reason for testing:** Direct propagation through Theorem M's proof (heavy case $\alpha>A$; spread case Turán $\alpha\ge|P_1|/(\sum B_i^{\rm mix}+1)\ge A/\rho$); sharpness via worst-case predecessor $|X|=2n$ and $|U|=n$ covers; trivial singleton-interval cover $\rho=A(1+1/n)$; §5 argument rerun at loss $\Lambda\le A^{1/2}$.
- **Reproduce:** Paper argument in `MIXEXTRACT.md` §6. No Lean, no computation load-bearing.
- **Verdict:** conditional/insufficient — proved on paper: $\star_\Lambda\Rightarrow\alpha>A/\Lambda$, so every $\Lambda>1$ is insufficient worst-case (poly($A$) loss gives only $\alpha>A^{1-e}$); $\Lambda\gtrsim A$ trivially true (singletons) and vacuous; $\Lambda=A^e$, small fixed $e<3/5$, refuted for the record -01 family. Weakest sufficient form is tight $\star$ ($\Lambda<1$), which is false statically.
- **Evidence:** `MIXEXTRACT.md` §6.1–§6.3. SHA-256 in `../SHA256SUMS.txt`.
- **What failed, and why:** Loss absorption fails because predecessor ratio $2$ is tight and $|U|=n$ covers exist in the worst case; no factor $\ge\Lambda$ of slack is available in Theorem M's one-step statement.
- **Retention:** This note + MIXEXTRACT §6 are the record; no unique computational evidence.
- **Next experiment or stopping reason:** Any sufficient variant must change the route (reachability, multi-step, or stronger capacity), not the loss factor.
