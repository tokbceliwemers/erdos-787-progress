# An internally audited 1/15 lower-bound proof

**Date:** 2026-12-04. This is an internal conventional proof synthesis: the finite graph-count trichotomy is proved in the accompanying audit, and the remaining steps below use the unchanged published Beker and SSV results. No open conditional hypothesis remains in this chain as stated. The chain is not Lean-formalized as a theorem, independently externally reviewed, or a resolution of the unrestricted square-root-order problem.

The claim established by this synthesis is
\[
 g(n)\gg \frac{(\log n)^{16/15}}{(\log\log n)^{8/5}}.
\]
No relative shift-sampling refinement is used.

## 1. The ordinary/half-dilated scale lemma

Let \(G\) be a finite abelian group of odd order; \(\psi(x)=2x\) is an automorphism. Let \(B=\operatorname{Bohr}(\Gamma;\rho)\) be a regular Bohr set, of rank \(d\ge1\) (include the trivial character if needed), and let \(A\subseteq B\) have relative density \(\alpha\). Write
\[
 \Gamma^+=\Gamma\cup(\Gamma\circ\psi^{-1}),\quad d^+=|\Gamma^+|\le2d,\quad
 L=\log(2/\alpha),\quad H=L+\log(2k).
\]
Fix the graph-test constant \(c_*>0\) as in [the trichotomy audit](luna_conditioned_trichotomy_audit_2026-12-04.md), small enough that \((5/2)e^2\sqrt{c_*}\le1/4\). The positive-Gram argument in §3 produces a constant \(c_v>0\), depending only on \(c_*\) and absolute constants, with usable C-branch parameter \(v\ge c_vk^{-2}\). The actual C-carrier/rectangle discrepancy has a further fixed absolute coefficient. Choose \(c_\delta>0\) below \(c_v/1000\), below \(c_*/1000\), and below \(1/1000\) times that full post-Gram discrepancy coefficient; choose \(c_\gamma\le c_\delta/100\). Thus \(\gamma\ll\delta\ll c_*\), and endpoint errors cannot cancel the smallest C discrepancy.
\[
 \delta=c_\delta k^{-2},\qquad \gamma=c_\gamma k^{-2},\qquad
 \lambda=c_\lambda\frac{\alpha\gamma}{kd^+},
 \tag{1}
\]
where \(c_\lambda\) is sufficiently small after all absolute Beker constants are fixed. Thus the endpoint errors \(O((\delta+\gamma)\alpha)\) are much smaller than the smallest C discrepancy; this choice is stronger and more precise than comparing \(\delta\) only to \(c_*\).

By the standard regular-dilate selection (Beker v2, Lemma B.10), choose \(2k\) regular dilates \(D_1,\ldots,D_{2k}\) of \(\operatorname{Bohr}(\Gamma^+;\rho)\), ordered from smallest to largest, with each adjacent width ratio in \([\lambda/2,\lambda]\) and largest width in \([\lambda\rho/2,\lambda\rho]\). Then \(D_j\subseteq B_\lambda\); also \(D_j/2\subseteq B_\lambda\), since for \(\chi\in\Gamma\), \(\chi(z)=(\chi\circ\psi^{-1})(2z)\). Each \(D_j/2\) is regular, because multiplication by 2 is an automorphism.

For either \(D=D_j\) or \(D=D_j/2\), set \(f_D(x)=|A\cap(x+D)|/|D|\), \(x\in B\). For each \(z\in D\), \(B_{1-\lambda}\subseteq B\cap(B+z)\), so regularity gives
\[
 \mathbb E_{x\in B}f_D(x)
 =\mathbb E_{z\in D}\frac{|A\cap(B+z)|}{|B|}
 \ge \alpha-100d^+\lambda\ge(1-\gamma/8)\alpha.
 \tag{2}
\]
The loss is one-sided: \(A\subseteq B\), so only \(B\setminus(B+z)\) is discarded. The last inequality follows from (1) by taking \(c_\lambda\) small.

If some candidate at some translate has density at least \((1+\gamma/8)\alpha\), that candidate is a Bohr density increment of relative size \(\gamma/8\), with no auxiliary frequencies. Otherwise set \(M=(1+\gamma/8)\alpha\); \(M-f_D\ge0\) and its average is at most \(\gamma\alpha/4\). Hence for each individual test,
\[
 \mathbb P_{x\in B}\{f_D(x)<(1-\gamma)\alpha\}
 \le\frac{\gamma\alpha/4}{9\gamma\alpha/8}=\frac29.
 \tag{3}
\]
For each j, both \(D_j,D_j/2\) are good with probability at least \(5/9\). Among \(2k\) indices the expected number of paired-good indices is at least \(10k/9>k\), so one translate \(x\in B\) has at least k paired-good indices. Keep k in their original order, with widths \(\rho_1<\cdots<\rho_k\) and boxes \(B^{(i)}=\operatorname{Bohr}(\Gamma^+;\rho_i)\). For \(A'=A-x\),
\[
 \mu_{B^{(i)}}(A'\cap B^{(i)})=\alpha(1+O(\gamma)),\qquad
 \mu_{B^{(i)}/2}(A'\cap(B^{(i)}/2))=\alpha(1+O(\gamma)).
 \tag{4}
\]
If the retained original indices are \(r_1<\cdots<r_k\), multiplying at most \(2k\) original adjacent ratios yields
\[
 (\lambda/2)^{2k}\le \rho_i/\rho_j\le\lambda\quad(i<j),\qquad
 (\lambda/2)^{2k}\rho\le\rho_i\le\lambda\rho.
 \tag{5}
\]
The lower ratio controls widths; the upper ratio is the local small-scale hypothesis. In particular, no false assertion that retained indices are adjacent is used.

Put \(\widetilde A_i=A'\cap(B^{(i)}/2)\), \(W_i=2\widetilde A_i\subseteq B^{(i)}\), and \(X_i=A'\cap B^{(i)}\). The densities of \(W_i,X_i\) in \(B^{(i)}\) are \(\alpha(1+O(\gamma))\). For \(i<j\), define
\[
 f_{ij}(x,y)=1_{W_j}(x+y),\qquad
 \beta_{ij}=\mathbb E_{x\in X_i,y\in X_j}f_{ij}(x,y).
 \tag{6}
\]
A successful edge has \(x+y\in W_j=2\widetilde A_j\), hence its midpoint \((x+y)/2\in\widetilde A_j\subseteq A'\). Witnesses are not required to lie in either source box.

## 2. Edge discrepancy and the graph-count handoff

Let \(\mu_G\) be normalized Haar measure. For \(W,C,U\subseteq B_0\), set \(\alpha_W=\mu_G(W)/\mu_G(B_0)\) and \(\mu_W=1_W/\mu_G(W)\) (likewise for U,C). With Beker's convolution convention, the exact identity is
\[
 \left\langle\mu_W\circ\mu_U,\mu_C\right\rangle
 =\frac{1}{\alpha_W\mu_G(B_0)}
   \mathbb E_{x\in C,y\in U}1_W(x+y).
 \tag{7}
\]
Indeed, the correlation averages the ambient probability density \(\mu_W=1_W/(\alpha_W\mu_G(B_0))\) over uniform \(x\in C,y\in U\). This is the normalized-Haar identity (equivalently the counting-measure formula after conversion); there is no missing factor of \(\mu_G(U)\).

If \(|\beta_{ij}-\alpha|\ge\delta\alpha\) for some edge, use (7) with \(B_0=B^{(j)}, W=W_j,C=X_i,U=X_j\). By (4), \(\alpha_W=\alpha(1+O(\gamma))\), so (1) gives
\[
 \left|\langle\mu_{W_j}\circ\mu_{X_j},\mu_{X_i}\rangle
          -\mu_G(B^{(j)})^{-1}\right|
 \ge(\delta/4)\mu_G(B^{(j)})^{-1}.
 \tag{8}
\]
This is the edge-mean branch. Otherwise \(\beta_{ij}=\alpha(1+O(\delta))\) and \(\beta_{ij}\ge\alpha/2\).

Apply the heterogeneous finite-domain graph trichotomy proved in [luna_conditioned_trichotomy_audit_2026-12-04.md](luna_conditioned_trichotomy_audit_2026-12-04.md), §§1–5, with \(\alpha_*=\alpha/2\), \(L_*=\log(4/\alpha)\), and
\[
 P=2\lceil50kL_*\rceil,\quad P_0=kP,\quad
 R=2\lceil5k\log(2k)\rceil,\quad\theta=(100k)^{-1}.
 \tag{9}
\]
For \(F_{ij}=f_{ij}/\beta_{ij}\), either
\[
 \mathbb E\prod_{i<j}F_{ij}(x_i,x_j)\ge4^{-(k-1)}
 \tag{10}
\]
or some edge has one of
\[
 \|D_{ij}-1\|_{L^P(X_i)}\ge(8k)^{-1},\quad
 \|F_{ij}\|_{U(R,P_0)}\ge1+\theta,\quad
 \|J_{ij}\|_{U(2,P)}^2\ge c_*k^{-2},
 \tag{11}
\]
where \(D_{ij}(x)=\mathbb E_yF_{ij}(x,y)\) and \(J_{ij}=F_{ij}-D_{ij}\). The cited audit proves the induced-subset upper count from G alone, heterogeneous deletion ratio, Q-weighted bad-row bound, and the full signed two-centred error budget. Its graph induction is a conventional proof, not asserted as Lean-formalized.

For \(i<j\), the nested scale for (7) is \(\lambda'=\rho_i/\rho_j\le\lambda\). Every Corollary 3.5 use below has dense endpoints in \(B^{(j)}\), carrier in \(B^{(i)}=B^{(j)}_{\lambda'}\), and
\[
 \lambda'\le\lambda\le c\varepsilon\alpha/d.
 \tag{12}
\]
For the smallest \(\varepsilon\gg k^{-2}\), (12) follows from \(\lambda=c_\lambda\alpha\gamma/(kd^+)\), \(\gamma=c_\gamma k^{-2}\), \(d^+\le2d\), and small fixed \(c_\lambda,c_\gamma\). It is easier for the \(1/k\) anomalies. Only the original published \(\varepsilon^{-4}\) Corollary 3.5 is used.

## 3. Local anomalies and original Beker backends

Set \(\mathcal L(u)=\log(2/u)\). The unchanged published backends, Beker v2 [Proposition 3.4 and Corollary 3.5](https://arxiv.org/html/2501.10203v2), give
\[
\begin{aligned}
 d_{34}&\ll\varepsilon^{-2}p^2
   \mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2
   \mathcal L(\alpha_1)\mathcal L(\alpha_2),&
 \rho'&\gg\rho\varepsilon\sqrt{\alpha_1\alpha_2}/(d^3d_{34}),\\
 d_{35}&\ll\varepsilon^{-4}
   \mathcal L(\min(\varepsilon,\gamma_C))^2
   \mathcal L(\varepsilon\alpha)^2\mathcal L(\alpha)^2,&
 \rho'&\gg\lambda'\rho\varepsilon\alpha/(d^5d_{35}).
\end{aligned}
 \tag{13}
\]
Prop. 3.4 requires \(p\ge C\varepsilon^{-1}\mathcal L(\varepsilon)\), same-reference endpoints, and two nested regular smoothing boxes with relative width at most \(c/d\). Cor. 3.5 requires (12). All uses meet these unchanged hypotheses.

* **Uniformization:** a high candidate gives gain \(\gg\gamma\gg k^{-2}\), without new frequencies.

* **Edge mean:** (8) and Cor. 3.5 use endpoints \(W_j,X_j\subseteq B^{(j)}\), carrier \(X_i\), \(\varepsilon\asymp\delta\). Raw rank \(O(k^8H^4L^2)\), gain \(\gg k^{-2}\).

* **Degree anomaly D:** \(d(x)=\beta_{ij}D_{ij}(x)\). Since \(D\le1/\beta_{ij}\) and \(\|D-1\|_P\ge1/(8k)\), a sign split at a fixed multiple of \(1/k\) gives a carrier \(S\subseteq X_i\) with row-average discrepancy \(\gg\beta_{ij}/k\) and \(h_S=\log(2/\mu_{B^{(i)}}S)=O(P(L+\log(2k)))=O(kLH)\). Equation (7), edge control, and \(\gamma,\delta\ll1/k\) make the signed normalized correlation discrepancy \(\gg1/k\), for either sign. Cor. 3.5 gives raw rank \(O(k^6L^4H^4)\) and gain \(\gg k^{-1}\). Carrier entropy enters rank but not its width formula.

* **Grid anomaly G:** Use only the elementary common-neighbourhood prefix lemma in [relative_periods_configuration_bound.md](relative_periods_configuration_bound.md), §1; do not use its §§2–3 sampler. For binary \(f\) of mean \(\beta\), \(\|f\|_{U(R,P_0)}\ge(1+\theta)\beta\) and \(P_0\theta\ge2\) give \(T\subseteq X_j\) of relative density at least \(\beta^R/2\), with
  \[
  \|x\mapsto\mathbb E_{y\in T}f(x,y)\|_{L^{P_0}(X_i)}
       \ge(1+\theta/2)\beta.
  \]
  The lemma follows by writing \(Z_r\) for common-neighbourhood density of \(r\) independent rows and \(M_r=\mathbb EZ_r^{P_0}\): some \(r\le R\) has \(M_r\ge((1+\theta)\beta)^{P_0}M_{r-1}\); prefixes with \(Z_{r-1}<\beta^r/2\) contribute at most \(2^{-P_0}\beta^{P_0}M_{r-1}\). Here \(P_0\theta=P/100\ge kL_*>2\). In \(B^{(j)}\), \(\alpha_T\ge\alpha\beta^R/4\) and \(\mathcal L(\alpha_T)=O(kH^2)\). Extending the Lp norm from \(X_i\) to \(B^{(i)}\) costs \(\alpha_i^{1/P_0}=1-O(L/P_0)=1-O(k^{-2})\); normalizing by \(\alpha_{W_j}\) and using edge control costs \(O(\delta+\gamma)=O(k^{-2})\). Beker Lemmas B.11/A.2 move the norm to the required convolution of two nested regular dilates with loss \(2^{-1/P_0}\), also \(1-O(k^{-2})\). Since \(\theta\asymp1/k\), Prop. 3.4 applies with \(p=P_0,\varepsilon\asymp1/k\), endpoints \(W_j,T\subseteq B^{(j)}\). The moment threshold holds because \(P_0\asymp k^2L\gg k\log(2k)\). Raw rank \(O(k^9H^9)\), gain \(\gg k^{-1}\), extra width loss \(O(kH^2)\).

* **Centred Gram anomaly C:** Put
  \[
   K(x,x')=\mathbb E_{y\in X_j}J(x,y)J(x',y),\quad
   M=\beta^{-2},\quad\sigma=\|K\|_{L^P(X_i^2)}=\|J\|_{U(2,P)}^2.
  \]
  Then \(|K|\le M\), and for every odd r,
  \[
   \mathbb E K^r
   =\mathbb E_{y_1,\ldots,y_r}
       \left(\mathbb E_x\prod_{a=1}^rJ(x,y_a)\right)^2\ge0.
  \]
  The odd \((P+1)\)-moment and \(|K|\le M\) imply
  \(\|K_+\|_P\gg\sigma(\sigma/M)^{1/P}\gg k^{-2}\). Indeed
  \(P^{-1}\log(M/\sigma)=O((L+\log k)/(kL))=O(1)\), which is all this step requires. Choose \(a=c_ak^{-2}\) with \(\|K_+\|_P\ge2a\). Layer cake gives \(q\ge1\) with
  \[
   E=\{K\ge aq\},\quad\mu(E)\ge q^{-2P},\quad q\le M/a\ll\alpha^{-2}k^2,
   \qquad v=\min(aq,1)\ge c_vk^{-2}.
  \]
  If at least half the E-mass has first coordinate with \(d(x)>2\beta\), these rows form a high-degree carrier of density at least \(q^{-2P}/2\). Otherwise a low-degree \(x_0\) has a slice \(S=\{x:K(x_0,x)\ge aq\}\) of density at least \(q^{-2P}/2\). For \(T=\{y:f(x_0,y)=1\}\), \(d_0=\mu_{X_j}(T)\le2\beta\), and
  \[
   \mathbb E_y f(x_0,y)f(x,y)=d_0d(x)+\beta^2K(x_0,x).
  \]
  Hence \(d_0\ge v\beta^2\) and
  \[
   \mathbb E_{x\in S,y\in T}f(x,y)
    =\mathbb E_Sd(x)+\frac{\beta^2}{d_0}\mathbb E_SK(x_0,x).
  \]
  Either this yields a signed degree discrepancy \(\gg v\beta\), or a positive rectangle mean at least \((1+cv)\beta\). The carrier entropy is \(h_*=O(kL\log(2q)+H)=O(kLH)\). In the rectangle case \(T\) has density \(cv\alpha^3\le\alpha_T\le C\alpha^2\) in \(B^{(j)}\), so \(\mathcal L(\alpha_T)=O(H)\).
  
  For high-degree or signed-degree carriers, apply (7) and Cor. 3.5 with \(\varepsilon\asymp v\); the choice (1) keeps endpoint errors below this discrepancy. Raw rank \(O(v^{-4}(h_*+H)^2H^2L^2)\), gain \(\gg v\). For the positive rectangle use Hölder on S and Prop. 3.4 with \(p\asymp v^{-1}(h_*+H)\). Its original B.11/A.2 smoothing step loses \(2^{-1/p}\), absorbed because \(p\gg v^{-1}\). The endpoints are \(W_j,T\) with densities \(\asymp\alpha,\alpha_T\); the sparse endpoint contributes \(\mathcal L(\alpha_T)=O(H)\), not \(h_*\), to the published rank/width formula. Raw rank \(O(v^{-4}(h_*+H)^2LH^3)\), gain \(\gg v\). Dividing the original ranks by their gain and using \(v\asymp k^{-2}q\) for \(q\le a^{-1}\), \(\sup_{q\ge1}q^{-5}\log^2(2q)<\infty\), and \(v=1,\log q=O(H)\) for \(q>a^{-1}\), gives
  \[
    d_C/\mathrm{gain}\ll k^{12}L^3H^3.
    \tag{14}
  \]
  This uses only the original \(\varepsilon^{-4}\) Cor. 3.5 and \(\varepsilon^{-2}p^2\) Prop. 3.4 bounds.

The dense endpoint selected by Prop. 3.4 is \(W_j\). Cor. 3.5 selects either \(W_j\) or \(X_j\), both dense. An increment on \(X_j\) transfers directly since \(X_j\subseteq A'\). For an increment on \(W_j=2\widetilde A_j\), pull back by 2:
\[
 (1_{W_j}*\mu_{B'})(2z)=(1_{\widetilde A_j}*\mu_{B'/2})(z).
 \tag{15}
\]
The density gain transfers to \(\widetilde A_j\subseteq A'\), and its frequency list is composed with \(\psi\). Likewise, a uniformization increment on \(D_j/2\) has frequencies \(\Gamma^+\circ\psi=\Gamma\cup(\Gamma\circ\psi)\); on \(D_j\) it has \(\Gamma^+\). Thus both kinds of half-dilate step are accounted for in the frequency recurrence below.

## 4. Iteration, frequency, volume, and collisions

Let \(g_s\in(0,1]\) be the certified relative gain at step s, capped at 1, so \(\alpha_{s+1}\ge(1+g_s)\alpha_s\). Each nonterminal branch has \(g_s\gg k^{-2}\), while G has \(g_s\gg k^{-1}\). Since \(\log(1+g_s)\ge g_s/2\),
\[
 \sum_sg_s=O(L_0),\qquad t=O(k^2L_0),\qquad t_G=O(kL_0).
 \tag{16}
\]
Write \(U=1+\sum_s|\Delta_s|\) for the total source-character budget. Dividing each raw rank by its certified gain and summing the gains gives
\[
 U\ll k^{10}L_0H_0^6+k^7L_0H_0^8
        +k^{12}L_0^4H_0^3+k^{10}L_0H_0^9
   =O(k^{12}(\log(2k))^7),
 \tag{17}
\]
where the terms are edge, D, C, and G; uniformization adds none.

At an ordinary endpoint increment, frequencies are inherited as \(\Gamma_{s-1}\cup(\Gamma_{s-1}\circ\psi^{-1})\cup\Delta_s\). At an increment on \(W_j\) pulled back by 2, they are \(\Gamma_{s-1}\cup(\Gamma_{s-1}\circ\psi)\cup(\Delta_s\circ\psi)\). At uniformization the same recurrence holds with \(\Delta_s=\varnothing\). Therefore
\[
 \Gamma_s\subseteq\Gamma_{s-1}\cup
    (\Gamma_{s-1}\circ\psi^{\varepsilon_s})\cup\Delta_s,\qquad
 \varepsilon_s\in\{-1,1\}.
 \tag{18}
\]
Every physical frequency belongs to an orbit of an initial/auxiliary source character with exponent between \(-t\) and \(t\), so physical rank is at most \((2t+1)U\).

There is no circular width estimate: first (17) bounds U using only \(k,L_0,H_0\); then \(d_s\le(2t+1)U\) implies \(\log(2d_s)=O(\log(2k))\). The scale cost from (1), (5), and the original Beker widths is \(O(kH_0)\) per step. Cor. 3.5 has \(\log(1/\lambda')=O(kH_0)\); carrier entropy does not enter its width. Prop. 3.4 adds \(O(H_0)\) on C-rectangle steps and \(O(kH_0^2)\) on G steps. Thus, for \(\alpha_0\ge c k^{-724}\),
\[
 W:=\log(2/\rho_t)
 =O(k^3L_0H_0+k^2L_0H_0^2)
 =O(k^3(\log(2k))^2).
 \tag{19}
\]

At termination, (10) implies independent draws \(x_i\in X_i\) have probability
\[
 p_{\rm cl}\ge4^{-(k-1)}(\alpha_t/2)^{\binom{k}{2}}
       \ge\exp(-Ck^2L_0)
 \tag{20}
\]
of satisfying \(x_i+x_j\in W_j=2\widetilde A_j\) for every i<j. Therefore every pair midpoint is in \(\widetilde A_j\subseteq A'\); diagonal midpoints \(x_i\) already lie in \(A'\). The domains can intersect, but in the same sampling space
\[
 \mathbb P(x_i=x_j)=\frac{|X_i\cap X_j|}{|X_i||X_j|}
 \le\frac1{\min_h|X_h|},\qquad
 \mathbb P(\text{some collision})\le\binom{k}{2}/\min_h|X_h|.
 \tag{21}
\]
For each terminal box \(B^{(i)}\), the orbit-volume estimate is
\[
 \frac{|B^{(i)}|}{|G|}
 \ge\bigl(2^{-2t-1}\rho_i\rho_t/8\bigr)^U,\qquad
 \log(1/\rho_i)=O(kH_0).
 \tag{22}
\]
For each source character constrain only its \(\psi^{-t-1}\) translate at width \(2^{-2t-1}\rho_i\rho_t\); \(|z^m-1|\le m|z-1|\) enforces all orbit constraints from exponent \(-t-1\) through \(t\). Beker's Bohr-volume Lemma B.7 on the U source characters gives (22). Since \(|X_i|\ge(\alpha_t/2)|B^{(i)}|\),
\[
 \log\min_i|X_i|\ge\log|G|-C U(W+t+kH_0)-O(L_0).
 \tag{23}
\]
The separate collision reserve is \(O(k^2L_0)\); require \(\min_i|X_i|>2\binom{k}{2}/p_{\rm cl}\) so collisions consume less than half of (20). It suffices that
\[
 \log|G|\ge C\{k^2L_0+U(W+t+kH_0)\}
 \le C'k^{15}(\log(2k))^9.
 \tag{24}
\]
The leading term is \(UW=O(k^{15}\log^9(2k))\); the orbit-compression overhead \(U(t+kH_0)=O(k^{14}\log^8(2k))\) is smaller.

## 5. SSV near-ambient transfer

Let \(X\subseteq Y\subseteq\mathbb Z\), \(|Y|\le(1+k^{-29})|X|\), and \(|X|\ge k^{32}\). Suppose no k-subset of X is sum-free with respect to Y. The conflict graph has independence number at most k−1. Every induced \(V\subseteq X\) with \(|V|\ge3k\) has at least \(|V|^2/(3k)\) edges by Turán; restricted edge sums lie in Y.

Use [Sudakov–Szemerédi–Vu, Corollary 4.6 and Lemma 5.2](https://people.math.ethz.ch/~sudakovb/erdos-moser.pdf). Corollary 4.6 gives, from n²/(2K) conflict edges and at most Cn restricted edge sums, a subset of size ≥n/(4K) with doubling at most \(2^{28}C^6K^{13}\). First apply on X with \(K=3k/2,C\le2\). This yields a subset of size \(\gg|Y|/k\) with doubling \(O(k^{13})\), making Y a \((c/k,C_1k^{13})\)-set. Lemma 5.2 yields \(Y_0\subseteq Y\) with
\[
 |Y_0|\gg|Y|/k^{28},\qquad 2Y_0\cap Y=\varnothing.
\]
Since \(|Y\setminus X|\le k^{-29}|Y|\), \(Y_2=Y_0\cap X\) still has size \(\gg|Y|/k^{28}\), and \(2Y_2\cap Y=\varnothing\). It has at least \(3k\) points. Apply Cor. 4.6 again to the conflict graph on \(Y_2\), now with \(K=3k/2,C=|Y|/|Y_2|=O(k^{28})\). The result \(X'\subseteq Y_2\) satisfies
\[
 |X'|\gg|X|/k^{29},\qquad |X'+X'|\ll k^{181}|X'|,
 \qquad 2X'\cap Y=\varnothing.
\]
By Plünnecke–Ruzsa, \(|2X'-2X'|\ll k^{724}|X'|\). Choose odd \(N\) with \(4|2X'-2X'|<N\ll k^{724}|X'|\). Beker v2, Lemma 4.3 gives \(X''\subseteq X'\), \(|X''|\ge|X'|/2\), Freiman-2-isomorphic to a subset of \(\mathbb Z/N\mathbb Z\). Its density is \(\gg k^{-724}\), and \(N\gg|X|/k^{29}\). Thus for
\[
 D(k)=\left\lceil\exp(Ck^{15}(\log(2k))^9)\right\rceil,
\]
large C and \(|X|\ge D(k)\) force a non-degenerate k-configuration in the odd cyclic image by (24). Its equations \(x_i+x_j=2z_{ij}\), with all four elements in \(X''\), pull back under the Freiman-2 map. Then \(x_i+x_j\in2X'\cap Y\), contradiction. This proves a k-set sum-free with respect to Y. Only midpoint equations are transported; avoidance is not assumed to be preserved by the Freiman map. The near-ambient gap is used precisely to retain the SSV set \(Y_0\) inside X.

## 6. Prefix rounding and the exponent

For a positive integer host A of size n, choose a sufficiently small fixed \(c_0>0\) and
\[
 k=\left\lfloor c_0\frac{(\log n)^{1/15}}{(\log\log n)^{3/5}}\right\rfloor.
 \tag{25}
\]
Then \(D(k)\le n^{1/2}\) for large n, since \(k^{15}(\log(2k))^9\le Cc_0^{15}\log n\). Set
\[
 Q=\left\lceil4k^{29}(k\lceil\log n\rceil+1)\right\rceil
\]
and take decreasing-order prefixes \(Z_i\) of size \(2D(k)Q^i\) while \(2D(k)Q^i\le n\). There are \(\gg\log n/\log\log n\) such prefixes, at most \(\lceil\log n\rceil\) total.

On \(Z_0\), apply the near-ambient result to \(X=Y=Z_0\) and choose k points. At a later prefix, with S the previously selected points, set
\[
 X_i=Z_i\setminus(Z_{i-1}\cup(Z_{i-1}-S)).
\]
At most \((1+|S|)|Z_{i-1}|\le|Z_i|/(4k^{29})\) points are removed, so \(|X_i|\ge D(k)\) and \(|Z_i|\le(1+k^{-29})|X_i|\). Choose k new points in \(X_i\) sum-free with respect to \(Z_i\). A sum of two new positive points, if in A, is larger than both and lies in \(Z_i\). A cross sum s+x with old s and new x, if in A, is larger than s and lies in \(Z_{i-1}\), and the definition of \(X_i\) removed \(x\in Z_{i-1}-S\). Thus the union of all chosen blocks is sum-free with respect to A, of size
\[
 \gg k\frac{\log n}{\log\log n}
 \gg\frac{(\log n)^{16/15}}{(\log\log n)^{8/5}}.
\]
For real hosts, remove zero, retain the larger sign class, and negate it if needed. Same-sign sums preserve sign, so the induced conflict graph is unchanged. A rational linear functional on the finite-dimensional rational span can be chosen positive on the positive class and outside the finitely many hyperplanes for distinctness and false equations \(a+b=c\); it preserves all true equations. Clearing denominators transfers the integer result without changing the conflict graph.

## 7. Dependency and status

The finite heterogeneous trichotomy is conventionally proved in [luna_conditioned_trichotomy_audit_2026-12-04.md](luna_conditioned_trichotomy_audit_2026-12-04.md); the ordinary/half scale selection is proved in §1 here. The local branches use only Beker v2 Proposition 3.4, Corollary 3.5 and Bohr lemmas B.7, B.10, B.11, A.2. The frequency-orbit volume is [bohr_orbit_compression.md](bohr_orbit_compression.md), §1; the near-ambient transfer is conventional SSV/Plünnecke/Freiman-2 argument in §5. This proves an internal 1/15 intermediate bound, not the unrestricted square-root-order target.
