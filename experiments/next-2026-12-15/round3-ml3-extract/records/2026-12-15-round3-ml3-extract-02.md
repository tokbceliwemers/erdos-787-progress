# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round3-ml3-extract-02 / 2026-12-15 / R3-B subagent / `experiments/next-2026-12-15/round3-ml3-extract/`
- **Exact claim, quantifiers and hypotheses:** (i) Two-AP: F=AP_{s1}∪AP_{s2}⊆[1,N], coprime steps, B_{s1s2}(F,A) formula vs ML3 §4.3 claim 2n+2sA. (ii) AP+point toy: X=[0,384), Y=AP₈∪{196}, exact α(G(X,Y)) vs per-class threshold (B₈) and combined threshold (partition of Z/16 by mod-8 groups {1,2,3},{5,6,7},{0,4}). A is a toy α-bound parameter, NOT literal C log(2N)³ at feasible N (labelled Toy).
- **Method and reason for testing:** Exact integer residue counts for B_s; CP-SAT exact α (OPTIMAL labelled); combined bound computed exactly from Y_ρ and D(S). Reason: locate factor-2 slack in two-AP borderline; quantify combined-class gain.
- **Reproduce:** `python scripts/two_ap.py`; `python scripts/combined_small.py` from this folder. Python 3.11.9, NumPy 2.4.6, OR-Tools 9.15.6755. Deterministic (no seeds). CP-SAT 60s limit, 8 workers, status OPTIMAL returned.
- **Verdict:** numerical evidence only (finite cases) + proved formula MD §3.1. Two-AP: B_s=(s₁+s₂−1)(N/s+2)+2(s−s₁−s₂+1)A exact in all 4 cases; B_s/(2n)=0.52–0.58 (asymptotic regime cases), crossover case 26.7 with formula intact. AP+point: α_exact=159 OPTIMAL, per-class threshold 24, combined threshold 142, residues{1,2,3} independent set size144 verified.
- **Evidence:** `results/two_ap.json`, `results/combined_small.json`, `results/summary.md`. SHA-256: SHA256SUMS.txt.
- **What failed, and why:** Nothing failed computationally. ML3 §4.3 "2n" is refuted as arithmetic (double-counted occupied term); see MD §3.1. Crossover case shows <2n fails when 2sA≳n (expected, labelled).
- **Retention:** JSON outputs deterministic regenerable by commands above; scripts are unique evidence of method.
- **Next experiment or stopping reason:** None for two-AP (proved MD §3). Combined bound generalisation refuted for k-AP in record -01 §5.6.
