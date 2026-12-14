# Audit of the conditioned centred-branch budget

## Verdict and scope

The centred-branch arithmetic leading to (5) checks out **provided the relative shift-sampling refinement in [relative_periods_configuration_bound.md](relative_periods_configuration_bound.md) is used**. I found no C-branch counterexample and no unclosed C-specific inequality. The improvement from the primary Beker v2 bounds is essential: using Beker's published Proposition 3.4/Corollary 3.5 without the relative refinement restores the older \(k^{15}(\log k)^9\) threshold, not (5). This audit checks the C-branch backend inputs and its contribution to (5), conditional on the graph trichotomy and transfer stated in [conditioned_moment_configuration_bound.md](conditioned_moment_configuration_bound.md); it is not a re-proof of those separate inputs.

Assume throughout the local iteration that edge means \(\beta\) are comparable to the current density \(\alpha\), that \(\alpha \ge c k^{-724}\), and put \(L=\log(2/\alpha)\), \(H=L+\log(2k)\). Thus \(L,H=O(\log(2k))\), with \(L\ge\log 2\). The C test is
\[
 \|J\|_{U(2,P)}^2\ge c_*k^{-2},\qquad P\asymp kL,
\]
with \(P\) even.

## Tail and simultaneous local-density bounds

For the row Gram kernel \(K(x,x')=\mathbb E_y J(x,y)J(x',y)\), the even grid-moment identity gives \(\|K\|_P=\|J\|_{U(2,P)}^2\gg k^{-2}\), and \(|K|\le M=\beta^{-2}\). For every odd integer \(q\), expansion gives
\[
 \mathbb E K^q=\mathbb E_{y_1,\ldots,y_q}\left(\mathbb E_x\prod_aJ(x,y_a)\right)^2\ge0.
\]
Consequently either \(\mathbb E(K_+)^P\ge\frac12\mathbb E|K|^P\), or
\[
 M\mathbb E(K_+)^P\ge\mathbb E(K_+)^{P+1}\ge\mathbb E(K_-)^{P+1}
 \ge (\mathbb E(K_-)^P)^{1+1/P}.
\]
In the odd-moment case, taking \(P\)th roots gives
\[
 \|K_+\|_P\ge \|K_-\|_P^{1+1/P}M^{-1/P}
 \gg \|K\|_P\left(\frac{\|K\|_P}{M}\right)^{1/P}.
\]
Here \(M\ll\alpha^{-2}\), \(\|K\|_P\gg k^{-2}\), and \(P\asymp kL\), so \((\|K\|_P/M)^{1/P}\) is bounded below by an absolute positive constant. The other case gives the same lower bound directly. Thus \(\|K_+\|_P\gg k^{-2}\). Choose \(a=c_a k^{-2}\) with \(\|K_+\|_P\ge2a\). The tail lemma then supplies \(\tau=aq\), \(q\ge1\), with
\[
 \mathbb P(K\ge\tau)\ge q^{-2P}.
\]
For completeness, the tail selection follows from layer cake. If every $q\ge1$ failed, then for $t\ge a$ we would have $\mathbb P(K_+>t)\le(t/a)^{-2P}$, while the contribution of $0\le t<a$ to $\mathbb E K_+^P$ is at most $a^P$. Hence
\[
\mathbb E K_+^P=P\int_0^\infty t^{P-1}\mathbb P(K_+>t)\,dt
\le a^P+P a^{2P}\int_a^\infty t^{-P-1}\,dt=2a^P,
\]
contradicting $\|K_+\|_P\ge2a$ for $P\ge2$. Therefore a threshold exists; since $K_+\le M$, its ratio satisfies $q\le M/a$.
Cap the useful anomaly at \(v=\min(\tau,1)\), and set \(q_*=\min(q,a^{-1})\); then \(v=aq_*\ge a\gg k^{-2}\). Also \(q\le M/a\ll\beta^{-2}k^2\), so \(\log(2q)=O(L+\log(2k))=O(H)\).

Here is the projection with the carrier and endpoint densities made explicit. Let \(E=\{(x,x'):K(x,x')\ge\tau\}\) and \(\gamma=\mathbb P(E)\ge q^{-2P}\); put \(v=\min(\tau,1)\). Write \(d(x)=\mathbb E_y f(x,y)=\beta D(x)\) and \(d_2(x,x')=\mathbb E_y f(x,y)f(x',y)\), so
\[
d_2(x,x')=d(x)d(x')+\beta^2K(x,x').
\tag{6}
\]
If at least half the \(E\)-mass has first coordinate in \(X_{\rm hi}=\{x:d(x)>2\beta\}\), then \(\mu_X(X_{\rm hi})\ge\gamma/2\) and the average row degree on this carrier exceeds \(2\beta\). Otherwise at least \(\gamma/2\) of the \(E\)-mass has first coordinate in \(X_{\rm lo}=X\setminus X_{\rm hi}\). By averaging, choose \(x_0\in X_{\rm lo}\) for which
\[
S_0=\{x':K(x_0,x')\ge\tau\},\qquad \mu_X(S_0)\ge\gamma/2.
\]
Set \(T_0=\{y:f(x_0,y)=1\}\subseteq Y\) and \(d_0=\mu_Y(T_0)=d(x_0)\le2\beta\). For each \(x'\in S_0\), (6) gives \(d_2(x_0,x')\ge v\beta^2\); since \(d_2(x_0,x')\le d_0\), this also gives \(d_0\ge v\beta^2\). Finally,
\[
\mathbb E_{x'\in S_0}\mathbb E_{y\in T_0}f(x',y)
=\mathbb E_{x'\in S_0}d(x')+\frac{\beta^2}{d_0}\mathbb E_{x'\in S_0}K(x_0,x').
\tag{7}
\]
If \(|\mathbb E_{S_0}d-\beta|\ge v\beta/4\), the row-degree carrier \(S_0\) already has a relative discrepancy at least \(v/4\). Otherwise (7), \(K(x_0,x')\ge v\), and \(d_0\le2\beta\) show that the edge density on \(S_0\times T_0\) is at least
\[
(1-v/4)\beta+v\beta/2=(1+v/4)\beta.
\]
Thus either branch has a carrier of edge-domain density at least \(\gamma/2\), while the rectangle endpoint obeys \(v\beta^2\le\mu_Y(T_0)\le2\beta\). Returning to Bohr-relative densities costs the factor \(\mu_{B^{(i)}}(A_i),\mu_{B^{(j)}}(A_j)\ge\alpha/2\) only. Hence
\[
h_S=O(P\log(2q)+H)=O(kL\log(2q)+H),\qquad h_T=O(L+\log(1/v))=O(H),
\]
because \(v\ge a\gg k^{-2}\) and \(\beta\asymp\alpha\ge c k^{-724}\). This also shows the carrier and endpoint estimates hold simultaneously; no deletion of external witnesses is used.

## Backend hypotheses and rank, including the gain division

Choose the pre-graph edge tolerance \(\delta\) with \(\delta\ll a\asymp k^{-2}\). The nested scale has ratio \(\lambda\asymp\alpha\delta/(kd)\); hence it is smaller than \(c v\alpha/d\) for all \(v\ge a\). Thus the Corollary 3.5 scale hypothesis is met in the degree cases. The edge-mean check makes the normalized discrepancy survive comparison to the target density. The rectangle case uses the nested-box condition \(B^{(2)}\subseteq B^{(1)}_{c/d}\). Its Hölder lift takes
\[
 p\asymp v^{-1}(h_S+H),
\]
which both overcomes the support loss \(\mu_B(S)^{1/p}\) and satisfies the backend condition \(p\ge C v^{-1}\log(2/v)\), since \(v\ge c k^{-2}\). The regular-dilate/convolution transfer costs at most \(2^{-1/p}\), absorbed by choosing the implicit constant in \(p\) large. The output increments are \(\Omega(v)\).

The relative refinement gives the following rank formulas, with the displayed endpoint densities being precisely those just checked:

* **C degree branch.** Relative Corollary 3.5 has rank
  \[
  O\!\left(v^{-3}\,\mathcal L(\min(v,\gamma))^2
       \mathcal L(v\alpha)^2\mathcal L(\alpha)^2\right)
  =O\!\left(v^{-3}(h_S+H)^2H^2L^2\right),
  \]
  where \(\gamma\) is carrier density and \(\mathcal L(\min(v,\gamma))=O(h_S+H)\). Dividing by the gain \(\Omega(v)\) gives \(O(v^{-4}(h_S+H)^2H^2L^2)\).

* **C rectangle branch.** Relative Proposition 3.4 has rank
  \[
  O\!\left(v^{-1}p^2\mathcal L(v\sqrt{\alpha_1\alpha_2})^2
       \mathcal L(\alpha_1)\mathcal L(\alpha_2)\right).
  \]
  Here \(\alpha_1\) is the dense doubled endpoint, so \(\mathcal L(\alpha_1)=O(L)\); \(\alpha_2\) is the common-neighbour endpoint, so \(\mathcal L(\alpha_2)=O(H)\); and \(\mathcal L(v\sqrt{\alpha_1\alpha_2})=O(H)\). Inserting \(p\asymp v^{-1}(h_S+H)\) gives rank \(O(v^{-3}(h_S+H)^2LH^3)\), hence \(O(v^{-4}(h_S+H)^2LH^3)\) per unit gain.

These are the two C costs stated in the candidate (in opposite order). To check the uniform tail optimization, use \(v=aq_*\), \(a\asymp k^{-2}\):
\[
 v^{-4}(h_S+H)^2
 \ll \frac{k^8}{q_*^4}\left(k^2L^2\log^2(2q)+H^2\right)
 \ll k^{10}L^2.
\]
For the last inequality, if \(q\le a^{-1}\), then \(q_*=q\) and \(\log^2(2q)/q^4=O(1)\). If \(q>a^{-1}\), then \(q_*=a^{-1}\asymp k^2\) and \(\log(2q)=O(H)=O(\log k)\), so the capped term is smaller. Also \(k^8H^2\ll k^{10}L^2\). Multiplication by \(LH^3\) or \(H^2L^2\), using \(L\le H\), proves both per-unit-gain costs are \(O(k^{10}L^3H^3)\).

## Width and threshold accounting

The rectangle backend's extra endpoint-width term is \(O(h_T)=O(H)\); the relative sampling refinement adds only \(O(\log r)\), also within the common width cost. Degree C adds no larger endpoint term. The common width loss per step is \(O(kH)\). With minimum gain \(\Omega(k^{-2})\) and total logarithmic density gain \(O(L)=O(\log k)\), there are \(O(k^2\log k)\) steps and the total width loss is \(W=O(k^3(\log k)^2)\). Other branch-specific width terms remain lower-order: G contributes at most \(O(k^2(\log k)^3)\), and C rectangles at most \(O(k^2(\log k)^2)\).

Summing the C rank-per-gain estimate against total gain \(O(\log k)\) gives \(U_C=O(k^{10}(\log k)^7)\). The stated G total \(O(k^9(\log k)^{10})\) is smaller for large \(k\); the other ranks are smaller as well. Thus \(U=O(k^{10}(\log k)^7)\). The physical rank is at most \((2t+1)U\), with \(t=O(k^2\log k)\), so its logarithm is \(O(\log k)\), consistent with the common width budget. Substituting \(U,W\) into the orbit-volume/collision condition gives
\[
 k^2L+U\bigl(W+t+kH\bigr)=O(k^{13}(\log k)^9),
\]
which verifies the exponent and logarithmic power in (5).

## Dependency caveat

Primary Beker v2 has \(d'\ll\varepsilon^{-2}p^2\mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2\mathcal L(\alpha_1)\mathcal L(\alpha_2)\) in Proposition 3.4 and the corresponding \(\varepsilon^{-4}\) Corollary 3.5. The candidate's one-power improvement uses the separate relative-shift-sampling replacement in [relative_periods_configuration_bound.md](relative_periods_configuration_bound.md) §§2–3. Its stated hypotheses match the nested-box application here; the replacement is not a consequence of Beker alone. If that replacement is not accepted, the C per-unit cost is \(O(v^{-5}(h_S+H)^2LH^3)\) or \(O(v^{-5}(h_S+H)^2H^2L^2)\), yielding \(U_C=O(k^{12}(\log k)^7)\) and the earlier sufficient threshold \(k^{15}(\log k)^9\). This is a dependency distinction, not a counterexample to the conditioned estimate.

