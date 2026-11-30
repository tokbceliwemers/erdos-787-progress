# Local-branch glue audit for the conditioned-moment bound

## Verdict and scope

The D, G, edge-mean, and uniformisation interfaces in §2 of paper/conditioned_moment_configuration_bound.md match the hypotheses and quantitative inputs of the nested-box argument, Beker v2 §§3.2–3.4, and the relative-sampling refinement in paper/relative_periods_configuration_bound.md. I found no additional gap in these interfaces. The only edit made alongside this audit is the collision-factor correction in paper/bohr_orbit_compression.md §2: the configuration probability and sufficient sample-size condition now include \(4^{-(k-1)}\) and \(4^{k-1}\), respectively; its logarithm is still \(O(k^2L)\).

This is an interface audit, not a reproof of Beker’s density-increment propositions or of the graph-count lemma checked separately.

## Shared parameters and nested boxes

After the edge-mean test, every edge density \(\beta_e\) is within \(O(k^{-2})\alpha\) of \(\alpha\), hence \(\beta_e\ge\alpha/2\). In the polynomial-density application \(\alpha\gg k^{-724}\), so \(L=\log(2/\alpha)\) and \(H=L+\log(2k)\) are \(O(\log(2k))\). The conditioned moments have
\[
P=O(kL),\qquad P_0=kP=O(k^2L),\qquad
R=O(k\log(2k)),\qquad \theta\asymp k^{-1}.
\]
The initial graph-count density parameter is \(\alpha_*=\min_e\beta_e\ge\alpha/2\), so its \(\log(2/\alpha_*)=O(L)\).

Use the \(k\) retained boxes \(B^{(1)},\ldots,B^{(k)}\) in their original order, with the formal top-width reference \(\lambda_{2k+1}=1\) (not assumed regular) only when measuring absolute radii. For \(i<j\), the smaller-to-larger ratio is at most \(\lambda\). Do **not** assume that the adjacent-ratio recurrence survives after reindexing. If the retained candidates had original indices \(r_1<\cdots<r_k\) in a \(2k\)-scale family, multiplication of the original adjacent bounds gives
\[
 (\lambda/2)^{2k}\leq \lambda_{r_i}/\lambda_{r_j}\leq\lambda\quad(i<j),
 \qquad (\lambda/2)^{2k}\rho\leq\lambda_{r_i}\rho\leq\lambda\rho.
\]
These are enough: the local Corollary 3.5 hypothesis uses the upper bound on the ratio, while lower bounds are only charged through logarithmic width; the terminal argument uses the smallest sample box to remove collisions instead of Beker's product-of-volumes estimate. This replacement matters because Beker's original proof uses the stronger adjacent recurrence to lower-bound a product of all $k$ Bohr volumes. Put \(\lambda\asymp\alpha\gamma/(kd)\), where the uniformisation tolerance \(\gamma\) is a sufficiently small constant times \(k^{-2}\) in this one-sided graph-count variant. Thus \(\lambda\asymp\alpha/(k^3d)\). The physical rank \(d\) is polynomial in \(k\), so \(\log(2d)=O(\log(2k))\).

## Uniformisation and edge means

**Uniformisation.** Take \(2k\) regular nested dilates and, for each, its inverse-double. Each of these \(4k\) tested boxes lies in \(B_\lambda\). Regularity gives for each tested box \(D\)
\[
\mathbb E_{x\in B}\mu_D(A-x)\ge(1-O(d\lambda))\alpha
 \ge(1-\gamma/8)\alpha
\]
after choosing the constant in \(\lambda\) small enough. If any test has density at least \((1+\gamma/8)\alpha\), it gives gain \(\Omega(\gamma)=\Omega(k^{-2})\). Otherwise \(M=(1+\gamma/8)\alpha\) majorizes every tested density. Markov applied to \(M-\mu_D(A-x)\) gives probability at most \(2/9<1/4\) that a given test is below \((1-\gamma)\alpha\). For each scale, the two tests are simultaneously good with probability at least \(1/2\); the expected number of good scales is at least \(k\), so some translate has at least \(k\) good scales. Keep those scales in their original order. Their scale separation and minimum width are bounded using the full \(2k\)-scale family. The update is the inherited frequency set with \(\psi^{-1}\) or \(\psi\), depending on inverse-doubling; no auxiliary frequencies are added. The log-width loss is \(O(kH)\) per step. This is the \(2k\)-scale selection used in the local-box/sink-splitting argument.

The boundary estimate behind the mean makes the scale dependence explicit. For every tested \(D\subseteq B_\lambda\),
\[
\mathbb E_{x\in B}\mu_D(A-x)
=\mathbb E_{y\in D}\frac{|A\cap(B+y)|}{|B|}
\ge \alpha-\frac{|B\setminus(B+y)|}{|B|}
\ge \alpha-100d\lambda.
\]
Indeed, \(B_{1-\lambda}\subseteq B\cap(B+y)\), and regularity bounds \(|B\setminus B_{1-\lambda}|\le100d\lambda|B|\). Thus \(100d\lambda\le\gamma\alpha/8\) suffices; \(\lambda\asymp\alpha\gamma/(kd)\) satisfies this after choosing its absolute constant small enough.

If no tested value exceeds \(M=(1+\gamma/8)\alpha\), Markov gives
\[
\mathbb P_{x\in B}\bigl(\mu_D(A-x)<(1-\gamma)\alpha\bigr)
\le \frac{M-\mathbb E_x\mu_D(A-x)}{M-(1-\gamma)\alpha}
\le \frac{\gamma\alpha/4}{9\gamma\alpha/8}=\frac29.
\]
So the two tests at each scale both pass with probability at least \(5/9\), and over \(2k\) scales the expected number passing is at least \(10k/9>k\). In the other branch the high tested density itself gives relative increment \(\gamma/8\), not merely \(\gamma/O(k)\). An inverse-double test is already a Bohr set: if the current set has frequency set \(\Gamma\), then the tested family has \(\widetilde\Gamma=\Gamma\cup(\Gamma\circ\psi^{-1})\), and its half-image has \(\widetilde\Gamma\circ\psi=\Gamma\cup(\Gamma\circ\psi)\). Thus it adds no auxiliary frequencies and gives the \(\sigma=+1\) instance of the orbit recurrence.

**Edge-mean discrepancy.** If some edge mean \(\beta_{ij}\) differs from \(\alpha\) by at least \(\delta\alpha/4\), where \(\delta\asymp k^{-2}\), then \(W=2\widetilde A_j\) has density \((1+O(\gamma))\alpha\) in \(B^{(j)}\). The discrepancy gives
\[
\left|\langle\mu_W\circ\mu_{A_j},\mu_{A_i}\rangle
-\mu(B^{(j)})^{-1}\right|
 \ge c\delta\,\mu(B^{(j)})^{-1}.
\]
Here \(A_i\subseteq B^{(i)}=B^{(j)}_{\lambda_i/\lambda_j}\). Thus revised Corollary 3.5 applies with \(C=A_i\), \(\varepsilon\asymp\delta\), and \(\lambda'=\lambda_i/\lambda_j\le\lambda\). Its small-scale condition \(\lambda'\le c\varepsilon\alpha/d\) follows from \(\lambda\asymp\alpha/(k^3d)\). The relative-sampling rank formula is
\[
O\!\left(\varepsilon^{-3}
 \mathcal L(\min(\varepsilon,\mu_{B^{(i)}}(A_i)))^2
 \mathcal L(\varepsilon\alpha)^2\mathcal L(\alpha)^2\right)
 =O(k^6H^6),
\]
since all logarithms are \(O(H)\). The gain is \(\Omega(\varepsilon)=\Omega(k^{-2})\). The output increments \(A_j\) or \(W\); inverse-doubling transfers an increment on \(W\) back to \(A\). Width cost is the common \(O(kH)\), plus logarithms of polynomial parameters.

If this branch does not occur, all \(\beta_{ij}\ge(1-\delta/4)\alpha\ge\alpha/2\). Therefore the graph-count moments based on \(\alpha_*=\min\beta_e\) indeed satisfy \(P=O(kL)\), \(P_0=O(k^2L)\).

## D branch

For a D edge, \(Z=D_e-1\) has mean zero, \(\|Z\|_P\ge1/(8k)\), and \(\|Z\|_\infty\le\beta_e^{-1}\). At a threshold \(c/k\), the moment bound implies that one of the positive or negative level sets has relative measure at least
\[
\exp\!\bigl(-O(P\,\mathcal L(\beta_e/k))\bigr)
 =\exp(-O(kLH)).
\]
On that carrier \(S\subseteq A_i\), the row degree has a one-sided relative defect \(\varepsilon\asymp k^{-1}\). Since \(S\subseteq A_i\subseteq B^{(i)}\), Corollary 3.5 applies with \(C=S\), the same \(\lambda'=\lambda_i/\lambda_j\), and \(\varepsilon\asymp k^{-1}\); the Bohr-relative logarithmic density of \(S\) is \(O(kLH)\). The rank formula gives
\[
O\!\left(k^3(kLH)^2H^2L^2\right)
 =O(k^5L^4H^4)\le O(k^5H^8),
\]
the asserted local cost. The gain is \(\Omega(k^{-1})\); the width remains within the common \(O(kH)\) cost. The D test uses \(P=O(kL)\), not \(P_0\).

## G branch

The G alternative is \(\|f\|_{U(R,P_0)}\ge(1+\theta)\beta_e\), with \(P_0=O(k^2L)\). The relative-period common-neighbourhood extraction applies at this same integer moment: \(P_0\theta\gg1\), and it gives \(T\subseteq A_j\) with
\[
\mu_{A_j}(T)\ge\tfrac12\beta_e^R,\qquad
\|d_T\|_{L^{P_0}(A_i)}\ge(1+\theta/2)\beta_e,\qquad
d_T(x)=\mathbb E_{y\in T}f(x,y).
\]
Thus the logarithmic density of \(T\) in \(B^{(j)}\) is
\(h_T=O(RL+L)=O(kH^2)\). Dividing by the density of \(W=2\widetilde A_j\) in \(B^{(j)}\) turns \(d_T\) into the normalized convolution \(\mu_W\circ\mu_T\). The \(O(k^{-2})\) edge-mean and uniformisation errors, extension from \(A_i\) to \(B^{(i)}\), and smoothing loss \(2^{-1/P_0}\) are all \(o(\theta)\), so the \(\Omega(k^{-1})\) anomaly survives. Also \(P_0\ge C\theta^{-1}\mathcal L(\theta)\), as required by Beker Proposition 3.4.

For that proposition, take the common target set \(B=B^{(j)}\): both \(W\) and \(T\) lie in this set, up to the translations allowed there. The two Bohr measures in its moment norm are the regular nested smoothing dilates of \(B^{(i)}\), with the narrower one contained in the required \(c/d\)-dilate of the wider one. Thus the support and nested-box hypotheses are met without assuming \(T\) lies in a smaller target box. The endpoint density logarithms satisfy
\[
\mathcal L(\alpha_1)=O(H),\quad
\mathcal L(\alpha_2)=O(kH^2),\quad
\mathcal L(\theta\sqrt{\alpha_1\alpha_2})=O(kH^2),
\]
where \(\alpha_1\) is the density of \(W\) and \(\alpha_2\) that of \(T\). The relative-sampling Proposition 3.4 rank bound, with moment \(p=P_0=O(k^2H)\), is
\[
O\!\left(\theta^{-1}P_0^2
 \mathcal L(\theta\sqrt{\alpha_1\alpha_2})^2
 \mathcal L(\alpha_1)\mathcal L(\alpha_2)\right)
 =O(k^8H^9).
\]
It gives gain \(\Omega(k^{-1})\). Its extra width cost from \(h_T\) and the relative-shift parameter is \(O(kH^2)\) (besides the common \(O(kH)\)); over \(O(k\log k)\) G steps this is \(O(k^2H^2\log k)\), below the total \(O(k^3(\log k)^2)\) width budget.

## Count input and iteration budget

If no branch fires, the two-moment graph-count lemma gives normalized clique probability at least \(4^{-(k-1)}\). Thus the actual local configuration probability is at least
\[
4^{-(k-1)}\prod_{i<j}\beta_{ij}
 \ge 4^{-(k-1)}((1-\delta/4)\alpha)^{\binom k2}
 =\exp(-O(k^2L)).
\]
The uniformized endpoint densities, each at least \((1-\gamma)\alpha\), only change the same exponent. The corrected collision condition in the orbit-volume note adds a logarithmic cost \(O(k+\log k)\), also absorbed by \(O(k^2L)\).

The total logarithmic density gain is \(O(L)=O(\log k)\). The weakest gain \(\Omega(k^{-2})\) gives at most \(O(k^2\log k)\) steps; D and G each occur at most \(O(k\log k)\) times. Rank totals are D \(O(k^6H^9)\), edge means \(O(k^8H^7)\), G \(O(k^9H^9\log k)=O(k^9(\log k)^{10})\), and C \(O(k^{10}(\log k)^7)\) from the conditioned note’s per-unit-gain bound. Hence \(U=O(k^{10}(\log k)^7)\). The common width cost is \(O(kH)\) per step, giving \(O(k^3(\log k)^2)\) total; G’s extra width is lower order. Their product is \(O(k^{13}(\log k)^9)\), consistent with threshold (5).

## Dependency checklist

- [x] Uniformisation averaging, the \(2k\)-scale good-subsequence selection, coarse retained-scale ratio bounds (without claiming the reindexed adjacent recurrence), and zero auxiliary-frequency cost.
- [x] Edge-mean normalization, carrier \(A_i\subset B^{(i)}\), small-scale condition, revised Corollary 3.5 rank, and gain.
- [x] D moment \(P=O(kL)\), one-sided level-set entropy, nested support, rank, and gain.
- [x] G moment \(P_0=O(k^2L)\), common-neighbourhood extraction, support/translation for Proposition 3.4, endpoint entropies, rank, and gain.
- [x] Count-branch probability and collision factor; both fit \(O(k^2L)\).
- [x] Rank and width accumulation fit threshold (5).

No further independent branch-interface lemma remains unchecked in this scope. The substantive imported inputs are Beker v2 Propositions 3.3–3.4 and Corollary 3.5, plus the relative-sampling refinement in paper/relative_periods_configuration_bound.md §§1–3. This audit checks their hypotheses and parameter interfaces, not a fresh proof of those results.




