# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round8-recurrence-01 / 2026-12-15 / R8-C subagent / round8-recurrence
- **Exact claim, quantifiers and hypotheses:** Chain $F_0=[N],\dots,F_t$ integral (then dyadic), $a_i=\alpha(G(F_i,F_{i+1}))\le A$, $F_t\subseteq U=\bigcup_{j=1}^k\{x\equiv1\ (p_j)\}$, $p_j$ distinct odd primes (family B: $k=\lceil A^{2/5}\rceil$, $p_j\in[P_0,2P_0]$, $P_0=\lceil kA^6\rceil$, $A=C\lambda^3$). $b(i,r)=\max$ over $r$-prime cells of $\lvert F_i\setminus U\cap\text{cell}\rvert$. Claim: $b(i,r)\le A[1+b(i+1,r)+(k-r)b(i,r+1)]$; unrolling with $b(t,r)=0$, $b(i,R)\le1$ gives $b(0,0)\le N^{\alpha+o(1)}$, $\alpha<1$, contradicting $b(0,0)=\lvert[N]\setminus U\rvert\sim N$.
- **Method and reason for testing:** Paper proof. Maximal independent set in graph induced on $V=F_i\setminus U\cap\text{cell}$; degree split by midpoint $z\notin U$ (same $S$-cell, $p_j$ odd) vs $z\in U_j$ ($j\in S$ impossible on nontrivial cells; $j\notin S$ lands in one refined cell). Path-expansion unrolling of the DP. Fixed scaling $G_i=2^tF_i$ for dyadic layers.
- **Reproduce:** Working directory `experiments/next-2026-12-15/round8-recurrence/`; proof in `RECURRENCE.md` §1. No Lean run. Quoted: PNT prime intervals only.
- **Verdict:** proved on paper. Recurrence exact as proposed; exponent $\alpha=7/32$ under exact R4/R5 definitions (brief's $4/19$ from rounded $\log k\approx\log\lambda$; DP path lower bound shows $7/32$ is sharp for this unrolling). Dyadic version proved, $R$ increases by $O(1)$ levels.
- **Evidence:** `RECURRENCE.md` §§1.1–1.5. Finite mechanism checks in record 03.
- **What failed, and why:** Naive whole-cell induction fails at $U$-partners ($x'\in U\cap F_i$ not counted by $b$) — resolved by inducing on $V=F_i\setminus U$ only; selected-prime $U$-midpoints vanish since nontrivial cells have $\rho_j\ne1$. Even prime $p=2$ breaks same-cell step (counterexample $1,3\to2$).
- **Retention:** `RECURRENCE.md` §1 is the unique proof record.
- **Next experiment or stopping reason:** General masks/extraction tests (record 02); LG-extract remains open.
