# Why the improved Roth bound does not directly imply a configuration bound

## Setup

Let $A\subseteq[N]$, and define its midpoint graph $H_A$ on vertex set $A$ by
\[
xy\in E(H_A)\quad\Longleftrightarrow\quad x\ne y\text{ and }(x+y)/2\in A.
\]
A $k$-configuration in $A$ is exactly a $K_k$ in $H_A$: its $k$ generators are the clique vertices, and each edge certifies that the corresponding midpoint lies in $A$. Thus the dense-set theorem is a clique-forcing statement for this particular graph.

Raghavan proves that a 3-AP-free subset of $[N]$ has density at most
\[
\rho(N)=\exp\!\left(-\Omega\!\left(\frac{(\log N)^{1/6}}{\log\log N}\right)\right),
\]
with a stronger logarithmic denominator in the theorem statement of the current preprint version. Every independent set of $H_A$ is 3-AP-free, so this yields only
\[
\alpha(H_A)\leq \rho(N)N.
\]
This is an upper bound on the independence number, whereas the absence of a $K_k$ gives no comparably strong lower bound on that number.

## The logical gap is real

The implications are
\[
\text{3-AP-free}\ \Longrightarrow\ \text{$k$-configuration-free},
\]
not conversely. For example, $A=\{0,1,2\}$ contains a 3-term progression, but its midpoint graph has only the edge $\{0,2\}$, and hence no triangle: $A$ is 3-configuration-free. Likewise, an internally 3-AP-free subset need not be independent in $H_A$: $I=\{0,2\}\subset A$ is internally 3-AP-free, but $\{0,2\}$ is an edge of $H_A$ because its midpoint $1$ lies in the ambient $A\setminus I$.

The second example pinpoints the ambient issue: Raghavan's theorem controls progressions whose three terms all lie in the chosen subset, while $H_A$-independence forbids a midpoint anywhere in the host $A$.

## Why ordinary Ramsey theory does not close it

If $A$ has no $k$-configuration, then $\omega(H_A)<k$. Combining this with the Roth bound gives $\alpha(H_A)\leq t$, where $t=\rho(N)N$. The standard Ramsey implication is then only
\[
|A|<R(k,\lfloor t\rfloor+1),\qquad
R(k,\lfloor t\rfloor+1)\leq {k+\lfloor t\rfloor-1\choose k-1}.
\]
For $t=\rho(N)N$ and $3\leq k\ll t$—in particular, the polylogarithmic $k$-range relevant to the Erdős–Moser iteration—this upper estimate has logarithm of order $k\log N$, much larger than $\log N$. It therefore does not contradict $|A|=\alpha N$. The special midpoint origin of $H_A$ must be used beyond generic graph Ramsey theory.

## A precise missing bridge

To insert the Roth theorem directly, one would need an additional extraction or density-increment lemma that turns a dense $k$-configuration-free set into a sufficiently large internally 3-AP-free set—or an analogue of Raghavan's weighted-sifting mechanism that works for the full midpoint-clique system. No such lemma is proved here. Beker explicitly describes Raghavan's result as a possible input for future improvement, rather than deriving a $k$-configuration bound from it.

Consequently, the improved 3-AP estimate is a promising analytic input, but substituting it directly for Beker's $k$-configuration theorem is not justified. This note records a scope check, not a new bound for Erdős Problem #787.

## Sources

- Raghavan, *Improved Bounds for 3-Progressions*, [arXiv:2603.27045](https://arxiv.org/abs/2603.27045).
- Beker, *The Erdős–Moser sum-free set problem via improved bounds for $k$-configurations*, [arXiv:2501.10203v2](https://arxiv.org/html/2501.10203v2), especially the discussion of Raghavan in §1 and Theorem 1.1.
