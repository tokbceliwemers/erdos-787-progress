# Independent local audit of the claimed \(1/36\) improvement

**Status: partial audit; no complete verification or refutation.** This note checks elementary inequalities and exponent bookkeeping in Yao Zhi's preprint [arXiv:2610.03750](https://arxiv.org/abs/2610.03750), using its v1 HTML text, and compares inherited inputs with Adrian Beker's revised [arXiv:2501.10203v2](https://arxiv.org/abs/2501.10203). The fixed-moment graph-trichotomy arithmetic and its Hölder/grid-moment step have now been reconstructed locally. The complete Bohr-set increment argument, all ambient-measure hypotheses, and the final Erdős--Moser transfer have not been independently re-proved.

## 1. Fixed-moment trichotomy: numerical checks

Write \(m=\binom{k}{2}\), \(P=4\lceil C_0m\mathcal L(\alpha_*)\rceil\), \(\theta=(100k)^{-1}\), and \(\eta=(16m)^{-1}\). In the recursive graph argument, the initial transitive \(K_k\) has \(\kappa(K_k)=2m\). If each recursive step replaces the current discrepancy \(\varepsilon_H\) by
\[
\varepsilon' = \frac{\kappa(H)-1}{\kappa(H)}\varepsilon_H,
\]
then telescoping gives \(\varepsilon_H/\kappa(H)\ge (1/2)/(2m)=1/(4m)\). The one-in-neighbour estimate divided by \(3\) is therefore at least \(1/(12m)>\eta\).

For a sink with \(\ell\ge2\) in-neighbours, if no non-centred factor reaches \(1+\theta\), the product of at most \(k-1\) such factors is at most
\[
(1+\theta)^{k-1}<e^{1/100}.
\]
The centred factor is then at least \(1/(12e^{1/100}m)>1/(16m)=\eta\). These constant comparisons are valid for \(k\ge3\). The case \(k=2\) has no graph-count discrepancy and is excluded separately.

The fixed-moment substitution and discrepancy bookkeeping are checked in the following paragraphs.

The common-moment replacement \(p_H\mapsto P\) is supported by a direct check of Beker's preliminary estimate. If \(W=\prod_{e\in E(H')}F_e\), the induction hypothesis gives \(\mathbb E W\leq2\), and each normalized indicator satisfies \(F_e^q=\rho_e^{1-q}F_e\). For \(q_H=p_H/(p_H-1)\), \(p_H=4\lceil |E(H)|\mathcal L(\alpha_*)\rceil\), this yields
\[
\|W\|_{q_H}\leq2\alpha_*^{-|E(H)|/p_H}
\leq2\exp\!\left(\frac{\log(1/\alpha_*)}{4\mathcal L(\alpha_*)}\right)
\leq2e^{1/4}<3.
\]
Since \(P\geq p_H\), \(q_P=P/(P-1)\leq q_H\), and monotonicity on the uniform probability space gives the same bound in \(L^{q_P}\). The following Hölder step can therefore be run at \(P\); the multiple-in-neighbour grid inequality is reconstructed below, and divisibility of \(P\) by four ensures \(P\) is even. The common-moment substitution is thus checked against the displayed hypotheses.

The multiple-in-neighbour grid inequality can be reconstructed directly. Put \(g(x_1,\ldots,x_\ell)=\mathbb E_y[J(x_1,y)\prod_{i=2}^{\ell}F_i(x_i,y)]\), with \(P\) even and the \(F_i\) nonnegative. Expanding \(g^P\) with independent \(y_1,\ldots,y_P\) factors the \(x_i\)-averages:
\[
\mathbb E|g|^P=\mathbb E_{\mathbf y}\left(\mathbb E_{x_1}\prod_{j=1}^P J(x_1,y_j)\right)\prod_{i=2}^{\ell}\left(\mathbb E_{x_i}\prod_{j=1}^P F_i(x_i,y_j)\right).
\]
Cauchy--Schwarz in \(\mathbf y\), followed by Hölder over the \(\ell-1\) non-centred factors, bounds this by
\[
\|J\|_{U(2,P)}^P\prod_{i=2}^{\ell}\|F_i\|_{U(2(\ell-1),P)}^P.
\]
The identities are exactly the grid-norm definitions: the first Cauchy--Schwarz factor is the square root of the \(U(2,P)\) moment, and the Hölder factor for \(F_i\) repeats its \(x_i\)-variable \(2(\ell-1)\) times. Thus the trichotomy's analytic product estimate at the common moment is valid once the preliminary \(L^{q_P}\) bound is supplied.

The discrepancy bookkeeping also checks directly against Beker's recursion. With \(\varepsilon'=(\kappa(H)-1)\varepsilon_H/\kappa(H)\), the deletion child has \(\kappa(H')\leq\kappa(H)-\ell\), and the split child has \(\kappa(H'')\leq\kappa(H)-1\). Thus \(\varepsilon'/\kappa(H_{\rm child})\geq\varepsilon_H/\kappa(H)\). Starting from \(K_k\), this gives \(\varepsilon_H/\kappa(H)\geq1/(4m)\) at every nonterminal node. Edge deletion preserves the labels of surviving functions, and splitting copies the same edge function, so any terminal anomaly pulls back to an original edge. The numerical one-neighbour and multi-neighbour thresholds above then imply the stated trichotomy, provided the analytic estimates in Beker's recursive step are applied as stated.

The auxiliary degree-level extraction also follows from a direct moment split. If \(X=d-\rho\) and \(\mathbb E|X|^P\geq(\eta\rho)^P\), one of \(\mathbb E(X_+)^P,\mathbb E(X_-)^P\) is at least half this amount. Outside the upper carrier \(X\geq\eta\rho/4\), the positive part is at most \(\eta\rho/4\), while everywhere it is at most \(1\); this gives carrier measure at least \((\eta\rho)^P/4\). Outside the lower carrier \(X\leq-\eta\rho/4\), the negative part is at most \(\eta\rho/4\), while everywhere it is at most \(\rho\); this gives carrier measure at least \(\eta^P/4\). These are the two sizes used in the row-degree branch.

For the non-centred grid branch, the extraction input matches FHHK Corollary 2.3: \(\|f_e/\rho_e\|_{U(r,P)}\geq1+\theta\) means the \(K_{r,P}\) count is at least \((1+\theta)^{rP}\rho_e^{rP}\). The corollary supplies a rectangle with product density \(\gg\theta\rho_e^{rP+1}\) and relative edge density at least \((1+\theta/2)\rho_e\). Since each side's density is at least the product density, \(r\leq2(k-1)\), \(P=O(k^2L)\), and \(\log(1/\rho_e)=O(L)\), each side has logarithmic density \(O(k^3L^2)\), as claimed. This checks the numerical extraction and entropy scale, not the later Bohr-set transfer.

## 2. Positive Gram-tail lemma

For \(J(x,y)=f(x,y)/\rho-\mathbb E_y[f(x,y)/\rho]\) and \(K(x,x')=\mathbb E_yJ(x,y)J(x',y)\), the kernel is a Gram kernel. For every positive integer \(q\),
\[
\mathbb E_{x,x'}K(x,x')^q
=\mathbb E_{y_1,\ldots,y_q}\left(\mathbb E_x\prod_{a=1}^qJ(x,y_a)\right)^2\ge0.
\]
For even \(P\), the stated grid moment identity is \(\mathbb E K^P=\|J\|_{U(2,P)}^{2P}\). If \(\|J\|_{U(2,P)}\ge\eta\), split the \(P\)-th moment into positive and negative parts \(A_+=\mathbb E(K_+)^P\), \(A_-=\mathbb E(K_-)^P\). Either \(A_+\ge\eta^{2P}/2\), or \(A_-\ge\eta^{2P}/2\). In the latter case, positivity of the \((P+1)\)-st moment and monotonicity of \(L^p\) norms give
\[
M A_+\ge \mathbb E K_+^{P+1}\ge A_-^{1+1/P},\qquad M=\rho^{-2}.
\]
The hypothesis \(2^P\ge4\rho^{-2}/\eta^2\) is sufficient to conclude \(A_+^{1/P}\ge\eta^2/2\). With \(\tau=\eta^2/4\), the level split
\[
\mathbb E(K_+)^P\le\tau^P+M^P\Pr(K\ge\tau)
\]
then yields \(\Pr(K\ge\tau)\ge(\eta^2\rho^2/4)^P\). The moment-sign, tail, and constant steps check out.

## 3. Projection and normalization constants

In the positive-Gram projection, the covariance identity
\[
K(x,x')=\frac{d_2(x,x')-d(x)d(x')}{\rho^2}
\]
implies that \(K(x_0,x)\ge\tau\) gives \(d_2(x_0,x)\ge d(x_0)d(x)+\tau\rho^2\). With \(d(x_0)\le2\rho\), averaging over \(C\times T\) adds at least \(\tau\rho/2\) to the mean row density. The stated split at \((1-\tau/4)\rho\) and the exceptional fraction \(\tau/8\) then gives the advertised positive-rectangle or low-degree alternative. The threshold arithmetic in the application also checks:
\[
\tau/8=1/(8192m^2)>7\delta>\delta+4\gamma,
\quad \delta=1/(64000m^2),\quad \gamma=2^{-10}\delta.
\]

For the local normalization lemma, put \(a=\delta/4\), \(b=\gamma\). The positive case reduces to
\[
\frac{(1+u)(1-a)}{1+b}-1
=\frac{u-a-ua-b}{1+b}\ge u/4,
\]
and the negative case to
\[
1-\frac{(1-u)(1+a)}{1-b}
=\frac{u+ua-a-b}{1-b}\ge u/2,
\]
under \(u\ge\delta+4\gamma=4(a+b)\), \(u\le1\). Both displayed weakenings are valid.

## 4. Rank, width, and final exponent bookkeeping

Using \(P=O(k^2L)\), \(\eta\asymp k^{-2}\), \(\theta\asymp k^{-1}\), and \(\tau\asymp k^{-4}\), the stated branch costs give:

| Branch | Gain \(g_b\) | New frequencies \(D_b\) | \(D_b/g_b\) |
|---|---:|---:|---:|
| \(U\) | \(k^{-5}\) | \(0\) | \(0\) |
| \(D\) | \(k^{-2}\) | \(O(k^{12}L^4\Lambda^4)\) | \(O(k^{14}L^4\Lambda^4)\) |
| \(C\) | \(k^{-4}\) | \(O(k^{20}L^3\Lambda^5)\) | \(O(k^{24}L^3\Lambda^5)\) |
| \(G\) | \(k^{-1}\) | \(O(k^{19}L^{11})\) | \(O(k^{20}L^{11})\) |

The density-increment budget \(\sum g_b=O(L)\) thus gives at most \(O(k^5L)\) steps and total fresh frequencies
\[
O(k^{24}L^4\Lambda^5+k^{20}L^{12}).
\]
The \(2\)-pullback orbit factor costs another \(O(k^5L)\), yielding terminal rank \(O(k^{29}L^5\Lambda^5+k^{25}L^{13})\). The branchwise width budget gives \(O(k^6L\Lambda+k^4L^3)\). Multiplying rank by width and by the terminal factor \(k\) gives exactly
\[
k^{36}L^6\Lambda^6+k^{34}L^8\Lambda^5+k^{32}L^{14}\Lambda+k^{30}L^{16}.
\]
The other terminal exponential terms are absorbed using \(\Lambda=O(k^5L)\). These exponent sums check.

The sparse \(G\)-branch's input to Beker's asymmetric Proposition 3.4 also matches the stated geometry. In Zhi's local setup, \(A_1=2\widetilde A_j\subseteq B^{(j)}\) because \(\widetilde A_j\subseteq\frac12B^{(j)}\), and \(A_2=T\subseteq A_j\subseteq B^{(j)}\). Regular dilates \(B'=B^{(i)}_{\lambda'}\) and \(B''=(B')_{\lambda''}\), with both factors in \([c/(2\widetilde d),c/\widetilde d]\), give \(B''\subseteq (B')_{c/\widetilde d}\) at the same rank. The extracted rectangle gives \(\mathcal L(\mu_{B^{(j)}}(T))=O(k^3L^2)\), while \(\alpha_1\asymp\alpha\), \(\varepsilon_G\asymp k^{-1}\), and \(p_G=O(k^4L^2)\). Substitution into Proposition 3.4's rank formula
\[
\varepsilon_G^{-2}p_G^2\,
\mathcal L(\varepsilon_G\sqrt{\alpha_1\alpha_2})^2\,
\mathcal L(\alpha_1)\mathcal L(\alpha_2)
\]
gives \(O(k^{19}L^{11})\). Its width formula incurs \(O(k^3L^2+k\Lambda)\) loss, including the nested-scale and polynomial-rank factors, which agrees with the stated \(G\)-branch budget. This verifies the \(G\)-branch's declared Proposition 3.4 hypotheses and parameter substitution; the other local branches are checked next.

The remaining local branches also match the stated backend hypotheses and costs. In the ordinary degree branch, the carrier has logarithmic density \(H_D=O(k^2L\Lambda)\) and defect \(\varepsilon_D\asymp k^{-2}\). Corollary 3.5 requires the carrier-dilate ratio to be at most \(c\varepsilon_D\alpha_0/\widetilde d\); the nested ratio obeys \(\lambda_i/\lambda_j\leq\lambda\asymp(\alpha/d)k^{-5}\), smaller by a factor of order \(k^{-3}\) using \(\widetilde d\leq2d\) and \(\alpha_0\geq\alpha/2\). Its rank formula gives
\[
\varepsilon_D^{-4}\mathcal L(\min(\varepsilon_D,e^{-H_D}))^2
\mathcal L(\varepsilon_D\alpha_0)^2\mathcal L(\alpha_0)^2
=O(k^{12}L^4\Lambda^4),
\]
and width loss \(O(k\mathcal L(\alpha/d)+k\log k)\). The degree-based centred branch uses the same backend and carrier entropy with defect \(\varepsilon_C\asymp k^{-4}\), giving rank \(O(k^{20}L^4\Lambda^4)\), absorbed by the declared \(O(k^{20}L^3\Lambda^5)\) budget, and the same width loss. For the positive centred-rectangle branch, the first endpoint is dense, the second has Bohr-relative density \(\gg k^{-4}\alpha^3\), and the carrier entropy is \(O(k^2L\Lambda)\). Hölder lifting with \(p_C=O(k^6L\Lambda)\) meets Proposition 3.4's moment condition at defect \(\varepsilon_C\asymp k^{-4}\); its rank is \(O(k^{20}L^3\Lambda^5)\) and width loss \(O(k\mathcal L(\alpha/d)+k\log k)\). The pre-graph edge-density case uses Corollary 3.5 at gain \(\asymp k^{-4}\) with rank \(O(k^{16}(\log(2k))^4L^6)\), absorbed by the same \(C\)-budget. Together with the \(G\)-branch computation above and the immediate \(U\)-branch, this checks the displayed rank and width parameters of all four local cost classes, conditional on the cited Bohr-set lemmas and graph trichotomy.

## 5. Finite-group-to-interval wrapper

The two reductions immediately after the finite-group counting theorem can be checked directly.

First, if the theorem gives a proportion at least \(\exp(-C\Phi)\) of tuples \((x_1,\ldots,x_k)\in G^k\) whose pairwise means lie in \(A\), and \(A\) has no non-degenerate \(k\)-configuration, every counted tuple has \(x_i=x_j\) for some \(i<j\). For independent uniform coordinates,
\[
\mathbb P(\exists i<j:x_i=x_j)\leq\binom{k}{2}/|G|.
\]
Comparison gives \(|G|\leq\binom{k}{2}\exp(C\Phi)\); the polynomial factor is absorbed into \(\exp(C'\Phi)\), since \(\Phi\) dominates \(\log k\) for \(k\geq2\) and \(L\geq\log2\).

For \(A\subseteq[N]\), embed into \(G=\mathbb Z/(2N+1)\mathbb Z\). Its density is at least \(\alpha/3\). If \(x_i,x_j,z\in[N]\) satisfy the modular midpoint relation \(x_i+x_j\equiv2z\pmod{2N+1}\), then both sides lie in \([2,2N]\), so their difference has absolute value less than \(2N+1\); the congruence is an integer equality. Thus every non-degenerate configuration in the cyclic image lifts to one in \([N]\), with no wraparound. This verifies the finite-group-to-interval step, subject to the finite-group theorem itself.

For the advertised Erd\H{o}s--Moser consequence, the stated cyclic model density \(\alpha\gg k^{-724}\) gives \(L,\Lambda=O(\log k)\), and hence
\[
\Phi(k,L,\Lambda)=O\!\left(k^{36}(\log k)^{12}\right)=k^{36+o(1)}.
\]
This checks the exponent scale in the input to the Sanders/Beker reduction, but not that reduction line by line.

## 6. What remains unverified

The checks above do not independently establish the theorem. The remaining dependencies are:

1. The regular-Bohr measure lemmas (Beker B.7, B.10, B.11, A.2), Corollary 3.5, Proposition 3.4, and FHHK Corollary 2.3 are imported. Their stated hypotheses and parameter substitutions have been checked here, but the cited results themselves are not reproved.
2. The fixed-moment graph recursion is checked for moment compatibility and threshold bookkeeping, but its full analytic inequalities are still inherited from Beker/FHHK rather than reproved line by line.
3. The rank/width iteration, finite-group wrapper, and exponent transfer are recomputed in §7. That transfer still assumes Beker's structural Proposition 4.2, standard Plünnecke and Freiman embedding results, and Sanders's iteration.

No definite counterexample or algebraic flaw was found in the portions checked. This is evidence for the numerical bookkeeping and compatibility of the proposed \(1/36\) argument, not an independent proof. It does not resolve the full Erdős problem.

## 7. Recomputed global iteration and Erdős--Moser transfer

The weighted iteration and final exponent transfer can be checked directly from the stated local proposition, conditional on its four local alternatives and the cited structural proposition.

At step \(s\), let \(g_s\) be the relative gain and \(D_s,W_s\) the branch's auxiliary-rank and logarithmic-width costs. Since
\[
\log(\alpha_s/\alpha_{s-1})\ge c g_s,
\qquad \alpha_t\le1,
\]
we have \(\sum_s g_s=O(L)\). The minimum gain is \(\gg k^{-5}\), so \(t=O(k^5L)\). From the table in Proposition 2.7,
\[
\max_b D_b/g_b=O(k^{24}L^3\Lambda^5+k^{20}L^{11}),
\qquad
\sum_sD_s=O(k^{24}L^4\Lambda^5+k^{20}L^{12}).
\]
An auxiliary frequency introduced at step \(s\) has at most \(2(t-s)+1\) iterated forward/inverse-doubling images. Thus
\[
d_t=O(k^{29}L^5\Lambda^5+k^{25}L^{13}).
\]
The width costs divided by gains are \(O(k^6\Lambda)\) for \(U\), \(O(k^3\Lambda)\) for \(D\), \(O(k^5\Lambda)\) for \(C\), and \(O(k^4L^2+k^2\Lambda)\) for \(G\). Hence
\[
W_t=O(k^6L\Lambda+k^4L^3).
\]

In the terminal count alternative, the local graph-count factor costs
\(O(k^2\log k\,d_t\mathcal L(\alpha/d_t))\) in the negative logarithm, while the Bohr-volume factor costs \(O(kd_tW_t)\). Since \(\mathcal L(\alpha/d_t)=O(\Lambda)\), the local factor is
\[
O(k^{31}L^5\Lambda^7+k^{27}L^{13}\Lambda^2),
\]
which is absorbed by the dominant terms below using \(\Lambda\le k^5L\). Expanding the Bohr-volume product gives
\[
kd_tW_t=O(k^{36}L^6\Lambda^6+k^{34}L^8\Lambda^5
              +k^{32}L^{14}\Lambda+k^{30}L^{16}),
\]
the exponent in Theorem 1.1. A union bound for repeated generators costs at most \(\binom{k}{2}/|G|\). The cyclic embedding into \(\mathbb Z/(2N+1)\mathbb Z\) is exact: both \(x_i+x_j\) and \(2z\) lie in \([2,2N]\), so a congruence modulo \(2N+1\) is an integer equality.

For the final transfer, assume the cited structural Proposition 4.2:
\[
|X'|\gg k^{-29}|X|,\qquad |X'+X'|\ll k^{181}|X'|,
\qquad 2X'\cap Y=\varnothing.
\]
Plünnecke gives \(|2X'-2X'|\ll k^{724}|X'|\). The cited Freiman embedding gives an odd cyclic group of order \(N\ll k^{724}|X'|\) containing a Freiman-2-isomorphic copy \(X''\subseteq X'\) with \(|X''|\ge|X'|/2\). This copy has density \(\gg k^{-724}\), so \(L,\Lambda=O(\log k)\) and \(\Phi=k^{36+o(1)}\). If \(|X|\ge\exp(k^{36+o(1)})\) with a sufficiently enlarged implicit constant, then \(N\ge|X''|\gg k^{-29}|X|\) exceeds the configuration threshold. The configuration pulls back because the Freiman 2-isomorphism preserves \(x_i+x_j=2z_{ij}\); its pair sums lie in \(2X''\subseteq2X'\), contradicting \(2X'\cap Y=\varnothing\). This recovers the threshold \(\exp(k^{36+o(1)})\), which Sanders's cited iteration converts to every exponent \(c<1/36\).

This closes the arithmetic in Sections 3 and 4 of the preprint, but not its full independent verification: the argument still imports the local Bohr-set increment backends, graph-recursion analytic estimates, and named structural/Freiman/Sanders results. It remains a lower-bound advance, not a determination of the asymptotic order.