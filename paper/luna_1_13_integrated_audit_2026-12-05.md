# Internal audit of the relative-sampling 1/13 route

**Date:** 2026-12-05. This note independently checks the extra relative
rare-defect sampler against Beker v2, Theorem A.5, and recalculates the local
rank and width budgets when that sampler is used in the conditioned graph
trichotomy. Together with the already audited heterogeneous graph-count,
ordinary/half scale, orbit-volume, and SSV prefix-transfer notes cited below,
the resulting conventional chain gives
\[
 g(n)\gg \frac{(\log n)^{14/13}}{(\log\log n)^{22/13}}.
\]
This is an internal proof synthesis, not a Lean theorem, not externally
refereed, and not a solution of the active square-root-order problem.

The sampler is a genuine additional lemma: [Beker's published Theorem A.5](https://arxiv.org/html/2501.10203v2)
has the old density exponent and this note's sampler proof is not a published
input. The argument below proves the replacement under A.5's exact
hypotheses. It is used only for the nonnegative failure indicator. No
arbitrary signed-defect sampling assertion is needed.

## 1. Relative failure-set sampler under A.5

Use Beker's notation: \(A'_1\subseteq B^{(1)}\),
\(A'_2\subseteq B^{(2)}\), where the regular Bohr sets have rank \(d\) and
\[
B^{(2)}\subseteq B^{(1)}_{c/d}.
\]
Let their relative densities be \(\alpha'_1,\alpha'_2>0\), and let
\(S\subseteq B^{(1)}-B^{(2)}\) satisfy
\[
\langle\mu_{A'_1}\circ\mu_{A'_2},1_S\rangle\ge1-\varepsilon/16.
\tag{1}
\]
Set \(Q=G\setminus S\), \(D=-A'_2\), and
\[
 f(x)=\mathbb E_{a\in D}1_Q(x+a).
\]
Then \(0\le f\le1\), and the difference-convolution sign is exactly
\[
 \mathbb E_{x\in A'_1} f(x)
 =\langle\mu_{A'_1}\circ\mu_{A'_2},1_Q\rangle
 \le\varepsilon/16,
\tag{2}
\]
because \(a=-y\) gives \(x+a=x-y\). The other A.5 hypothesis, the
pointwise lower bound on the original convolution throughout \(S\), is
unchanged.

Let \(r=\lceil\log_2(2/\nu)\rceil\) be the Fourier-bootstrap depth in the
A.5 proof, with \(\nu=\varepsilon\sqrt{\alpha_1\alpha_2}/64\). Choose by
Beker's regular-dilate lemma a regular
\(B_0=(B^{(2)})_\lambda\), where
\[
 c_1/(rd)\le\lambda\le c_2/(rd)
\]
and the absolute constants are small enough that \(2rB_0\subseteq
B^{(2)}_{c/d}\). Put \(B^\#=B^{(1)}_{1+c/d}\). Since
\(D\subseteq-B^{(2)}\), regularity gives
\[
 |D+B_0|\le 2|B^{(2)}|,\qquad
 A'_1+2rB_0\subseteq B^\#,\qquad |B^\#|\le2|B^{(1)}|.
\tag{3}
\]

For independent uniform samples \(a_1,\ldots,a_m\in D\), define
\[
 f_{\mathbf a}(x)=m^{-1}\sum_{j=1}^m1_Q(x+a_j),\qquad
 E_{\mathbf a}(x)=\bigl(|f_{\mathbf a}(x)-f(x)|-u f(x)\bigr)_+.
\]
For fixed \(x\), the summands are Bernoulli with mean \(f(x)\). Bernstein
gives, for \(t>0\),
\[
 \Pr(E_{\mathbf a}(x)>t)
 \le 2\exp(-c m u t).
\tag{4}
\]
Indeed the Bernstein exponent is at least
\(c m(uf(x)+t)^2/(f(x)+t)\): if \(f(x)\ge t\), this is at least
\(c m u t\); if \(f(x)<t\), it is at least \(cmt\ge cmut\), since
\(u\le1/2\). Integrating (4) yields, for every positive integer \(p\),
\[
 \mathbb E_{\mathbf a}\|E_{\mathbf a}\|_{L^p(\mu_{B^\#})}^p
 \le (C p/(mu))^p.
\tag{5}
\]
Take
\[
 u=\frac1{100r},\qquad \zeta=\frac{\varepsilon}{1000r},\qquad
 p_0=\lceil\ln(2/\alpha'_1)\rceil\ge1,
\tag{6}
\]
and choose $m$ to be the least integer with
$2Cp_0/(mu)\le\zeta$ (with the Lean-checked constant $C=120$,
$m\ge240p_0/(u\zeta)$). Minimality, giving also
$m\lesssim p_0/(u\zeta)$, is what makes (11) valid; the bare condition
$m\ge Cp_0/(u\zeta)$ in earlier drafts was insufficient.
Markov's inequality then says at least half the tuples in \(D^m\) satisfy
\(\|E_{\mathbf a}\|_{L^{p_0}(\mu_{B^\#})}\le\zeta\).

Count pairs consisting of such a good tuple \(\mathbf a\) and \(s\in B_0\),
mapping them to \(\mathbf b=\mathbf a+(s,\ldots,s)\in(D+B_0)^m\).
For each fixed \((\mathbf b,s)\), \(\mathbf a=\mathbf b-s\) is unique.
Using (3), some \(\mathbf b\) has
\[
 T=\{s\in B_0:\mathbf b-s\text{ is good}\},\qquad
 \frac{|T|}{|B_0|}
 \ge \frac12(\alpha'_2/2)^m.
\tag{7}
\]
This counts probability on \(D^m\) with replacement, so every tuple has
the same weight; no distinct-sample assumption is used.

Fix \(s_0\in T\), and put \(X=T-s_0\). For \(s\in T\), let
\(\mathbf a=\mathbf b-s\), \(\mathbf a_0=\mathbf b-s_0\), and
\(t=s-s_0\). Both tuples are good, and
\(f_{\mathbf a}(x+t)=f_{\mathbf a_0}(x)\). From the definition of \(E\),
\[
 f(x+t)\le\frac{1+u}{1-u}f(x)
   +\frac{E_{\mathbf a_0}(x)+E_{\mathbf a}(x+t)}{1-u}.
\tag{8}
\]
Although \(X\) need not be centred in \(B_0\), \(X\subseteq B_0-B_0\);
every sum of at most \(r\) shifts from \(X\), added to \(A'_1\), is in
\(B^\#\) by (3). Hölder and \(|B^\#|/|A'_1|\le2/\alpha'_1\) imply that
each error average over any such translate of \(A'_1\) is at most
\(e\zeta\). Iterating (8) \(r\) times multiplies the initial mean
\(\varepsilon/16\) by at most \(3/2\), and adds less than
\(\varepsilon/32\). Thus for all \(t_1,\ldots,t_r\in X\),
\[
 \mathbb E_{x\in A'_1} f(x+t_1+\cdots+t_r)\le\varepsilon/8.
\tag{9}
\]
Averaging the shifts proves the exact A.5 defect condition
\[
 \langle\mu_X^{(r)}*\mu_{A'_1}\circ\mu_{A'_2},1_S\rangle
 \ge1-\varepsilon/8.
\tag{10}
\]

The counting bound (7) gives
\[
 \log(2|B_0|/|T|)
 =O\!\left(\varepsilon^{-1}r^2
     \mathcal L(\alpha'_1)\mathcal L(\alpha'_2)\right).
\tag{11}
\]
Apply the relative Chang--Sanders lemma
([Schoen--Sisask, Proposition 5.3](https://arxiv.org/html/1408.2568))
to \(T\subseteq B_0\), not to
the translated support \(X\). Translation changes only Fourier phases, so
\(T\) and \(X\) have the same spectrum in modulus. At threshold \(1/2\),
the number of added characters is \(O(\log(2|B_0|/|T|))\). The Fourier
bootstrap is the one in Beker A.5: (1) and (10), paired with the
pointwise-high original convolution, give \(1+17\varepsilon/32\) before
smoothing; on the large spectrum, the new Bohr condition gives
\(|\chi(t)-1|\le\nu\), and off it
\(|\widehat{\mu_X}(\chi)|^r\le2^{-r}\). Beker's
\[
 \sum_\chi|\widehat F(\chi)|
 \le(\alpha_1\alpha_2)^{-1/2}\mu(B)^{-1}
\]
and \(\nu=\varepsilon\sqrt{\alpha_1\alpha_2}/64\) make the smoothing
loss at most \(\varepsilon\mu(B)^{-1}/32\). This leaves
\(1+\varepsilon/2\), as in A.5.

Consequently the sampler replaces A.5's rank by an upper budget
\[
 d'\ll\varepsilon^{-1}r^2
       \mathcal L(\alpha'_1)\mathcal L(\alpha'_2).
\tag{12}
\]
For the radius estimate, take the budget
\(D=\lceil C(1+L_T)\rceil\), \(L_T=\log(2|B_0|/|T|)\), with a sufficiently
large absolute \(C\), so \(|\Delta|\le D\). This is a budget, not the
number of characters actually added: Proposition 5.3 charges
\(L_T=\log(2/\mu_{B_0}(T))\) in its radius, not literal \(|\Delta|\)
(referee clarification 2026-12-05; swarm-confirmed 2026-12-10).
The regular local Chang step starts from \(B_0\), whose width is
\(\asymp\rho/(rd)\), rather than \(\asymp\rho/d\). Its output width is
\[
 \rho'\gg\frac{\rho\,\nu}{r d^3 D}.
\tag{13'}
\]
The only new width loss is the factor \(r\), hence \(O(\log r)\) in
logarithmic width. These are precisely the support, local spectrum, and
bootstrap interfaces of A.5; no ambient \(\log|G|\) enters (11). The
translation by \(-A'_2\) in D is the required difference sign.

## 2. Substitution into the local backends

Let \(L=\log(2/\alpha)\), \(H=L+\log(2k)\). The transfer in
[the checked 1/15 synthesis](luna_1_15_integrated_proof_2026-12-04.md),
§5, gives the starting density \(\alpha_0\ge c k^{-724}\); hence throughout
the iteration \(L,H=O(\log(2k))\). Use the checked heterogeneous
trichotomy in [the graph-count audit](luna_conditioned_trichotomy_audit_2026-12-04.md)
with
\[
 P=2\lceil50k\log(4/\alpha)\rceil,\quad P_0=kP,\quad
 R=2\lceil5k\log(2k)\rceil,\quad\theta=(100k)^{-1}.
\tag{14}
\]
Its C anomaly is exactly
\(\|J\|_{U(2,P)}^2\ge c_*k^{-2}\), not a lower bound of order
\(k^{-4}\) for this squared quantity.

Write \(c_v>0\) for the fixed coefficient in the positive Gram conclusion
\(v\ge c_vk^{-2}\), after \(c_*\) in the graph test is fixed. Choose edge
tolerance \(\delta=c_\delta k^{-2}\) with
\(c_\delta\ll\min(c_*,c_v)\), then choose
\(\gamma=c_\gamma\delta\) with \(c_\gamma\ll1\). Finally choose the scale
constant below sufficiently small. This order makes endpoint errors
\(O(\delta+\gamma)\) smaller than the least C-branch discrepancy
\(cv\), as well as the edge-mean discrepancy. Define
\[
 d^+=|\Gamma\cup(\Gamma\circ\psi^{-1})|\le2d,\qquad
 \lambda=c_\lambda\frac{\alpha\gamma}{kd^+}.
\tag{15}
\]
The ordinary/half-dilate selection gives \(k\) nested scales among \(2k\)
candidates; for retained indices \(i<j\), the ratio
\(\lambda_i/\lambda_j\le\lambda\) and the lower width bound is
\((\lambda/2)^{2k}\). Thus every Corollary 3.5 use
with anomaly \(\varepsilon\gg k^{-2}\) satisfies
\[
 \lambda_i/\lambda_j\le\lambda
 \le c\,\varepsilon\alpha/d.
\tag{16}
\]
The local endpoints are in the \(j\)th Bohr set; the carrier is in its
smaller \(i\)th dilate. No witness is assumed to lie in a source scale.

After the sampler is inserted, Beker's published local formulas become
\[
\begin{aligned}
 D_{34}
 &\ll \varepsilon^{-1}p^2
 \mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2
 \mathcal L(\alpha_1)\mathcal L(\alpha_2),\\
 \rho_{34}^{\rm rel}
 &\gg \frac{\rho\,\varepsilon\sqrt{\alpha_1\alpha_2}}
 {r_{34}d^3D_{34}},
 \qquad r_{34}=O(\mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})),\\
 D_{35}
 &\ll \varepsilon^{-3}
 \mathcal L(\min(\varepsilon,\gamma_C))^2
 \mathcal L(\varepsilon\alpha)^2\mathcal L(\alpha)^2,\\
 \rho_{35}^{\rm rel}
 &\gg \frac{\lambda'\rho\,\varepsilon\alpha}
 {r_{35}d^5D_{35}},
 \qquad r_{35}=O(\mathcal L(\varepsilon\alpha)).
\end{aligned}
\tag{17}
\]
Here \(\gamma_C\) is the Bohr-relative carrier density, not the
uniformization tolerance. The rank formulas follow directly from (12):
Proposition 3.4 uses lifting moment
\(p\ge C\varepsilon^{-1}\mathcal L(\varepsilon)\), with sifted endpoint
log-densities \(O(p\mathcal L(\alpha_i))\); Corollary 3.5 first obtains
\(p=O(\varepsilon^{-1}\mathcal L(\gamma_C))\) from Proposition 3.3 and
then uses Proposition 3.4. Thus (17) changes the published
\(\varepsilon^{-2}\) and \(\varepsilon^{-4}\) rank prefactors to
\(\varepsilon^{-1}\) and \(\varepsilon^{-3}\), respectively. The output
increment strengths are unchanged.

### The local branches

All gains below are certified relative gains, capped at \(1\). Each step
uses the common nested-scale width cost \(O(kH)\); terms called extra are
in addition to that cost.

* **Uniformization.** Among the \(2k\) scales, either one has a density
  increment \(\gg\gamma\), or one translate has at least \(k\) paired
  good scales. This gives gain \(\gg k^{-2}\), with no new characters.

* **Edge mean.** If some \(|\beta_{ij}-\alpha|\ge\delta\alpha\), the exact
  normalized correlation differs from \(\mu(B^{(j)})^{-1}\) by
  \(\gg\delta\mu(B^{(j)})^{-1}\), since the endpoint density of
  \(W_j=2\widetilde A_j\) differs from \(\alpha\) by \(O(\gamma\alpha)\).
  Apply relative Corollary 3.5 with \(\varepsilon\asymp k^{-2}\) and
  carrier \(X_i\), whose logarithmic density is \(O(L)\). Formula (17)
  gives raw rank \(O(k^6H^6)\), gain \(\gg k^{-2}\), and no extra width
  beyond \(O(kH+\log H)\).

* **Degree anomaly D.** Failure of the D alternative would give
  \(\|D_{ij}-1\|_P<1/(8k)\). When it occurs, use
  \(0\le D_{ij}\le1/\beta_{ij}\) and a sign split at \(1/(16k)\):
  one fixed-sign carrier has relative density at least
  \((c\beta_{ij}/k)^P/2\), hence logarithmic density
  \(h_D=O(P(L+\log(2k)))=O(kLH)\), and row discrepancy \(\gg1/k\).
  The endpoint normalization error \(O(\delta+\gamma)\) is \(o(1/k)\).
  Relative Corollary 3.5 with \(\varepsilon\asymp k^{-1}\) gives raw
  rank \(O(k^5L^4H^4)\), gain \(\gg k^{-1}\), and sampler-width
  addition \(O(\log H)\).

* **Centred Gram C.** For the actual edge write
  \[
   K(x,x')=\mathbb E_yJ(x,y)J(x',y),\quad
   M=\beta^{-2},\quad \sigma=\|K\|_P
       =\|J\|_{U(2,P)}^2\ge c_*k^{-2}.
  \]
  Then \(|K|\le M\), and every odd \(s\) has
  \[
   \mathbb E K^s
   =\mathbb E_{y_1,\ldots,y_s}
       \left(\mathbb E_x\prod_{a=1}^sJ(x,y_a)\right)^2\ge0.
  \]
  Since \(P\) is even, its odd \(P+1\) moment implies
  \(\|K_+\|_P\gg\sigma(\sigma/M)^{1/P}\gg k^{-2}\).
  Indeed \(\log(M/\sigma)=O(L+\log k)\) and \(P\asymp kL\), so the
  last root costs only an absolute factor. Layer cake gives a threshold
  \(\tau=aq\), \(a=c_ak^{-2}\), with a set of pairs of measure at least
  \(q^{-2P}\); \(1\le q\le M/a\ll\alpha^{-2}k^2\). Put
  \(v=\min(aq,1)\ge c k^{-2}\).

  Split by whether at least half the tail mass has first row degree
  \(d(x)>2\beta\). In that case the high-degree carrier has
  \(\mu_{B'}(C)\ge c\alpha q^{-2P}\). Otherwise some
  \(x_0\) has a slice \(S\) of relative measure \(\gg q^{-2P}\) on
  which \(K(x_0,x)\ge\tau\). For
  \(T=\{y:f(x_0,y)=1\}\), \(d_0=\mu_A(T)\le2\beta\), and the exact identity
  \[
   \mathbb E_y f(x_0,y)f(x,y)
      =d_0d(x)+\beta^2K(x_0,x)
  \]
  gives \(d_0\ge v\beta^2\) and
  \[
   \mathbb E_{S\times T}f
      =\mathbb E_Sd+\frac{\beta^2}{d_0}\mathbb E_SK(x_0,x).
  \]
  If \(|\mathbb E_Sd-\beta|\ge v\beta/4\), \(S\) is a signed degree
  carrier. Otherwise \(\mathbb E_Sd\ge(1-v/4)\beta\), while
  \(d_0\le2\beta\) makes the second term at least \(v\beta/2\);
  hence this is a positive rectangle with mean at least
  \((1+v/4)\beta\). In both cases the carrier has
  \(h_*=\log(2/\gamma_C)\le O(kL\log(2q)+H)\). The rectangle endpoint
  has relative density \(c v\alpha^3\le\alpha_T\le C\alpha^2\), so
  \(\mathcal L(\alpha_T)=O(H)\). All endpoint normalization errors are
  \(O(\delta+\gamma)\ll v\).

  For either degree-carrier alternative, relative Corollary 3.5 with
  \(\varepsilon\asymp v\) has raw rank
  \(O(v^{-3}(h_*+H)^2H^2L^2)\), and gain \(\gg v\). For the positive
  rectangle, Hölder on \(S\) with
  \(p\asymp v^{-1}(h_*+H)\) produces the Proposition 3.4 input;
  \(p\ge C v^{-1}\mathcal L(v)\), and the published B.11/A.2 smoothing
  loses \(2^{-1/p}\), which is absorbed by the \(cv\) excess. More
  explicitly, take regular \(B_1=(B')_{\lambda_1}\) and
  \(B_2=(B_1)_{\lambda_2}\), with
  \(\lambda_1,\lambda_2\in[c/(2d),c/d]\) and \(c\) small; then
  \(B_2\subseteq(B_1)_{c/d}\), the scale required by Proposition 3.4.
  Apply B.11/A.2 to its smoothing probability measure and translate the
  second endpoint if needed. Formula (17) gives raw rank
  \(O(v^{-3}(h_*+H)^2L H^3)\), again with gain \(\gg v\).
  Dividing by gain, both branches cost at most
  \[
   O\!\left(v^{-4}(h_*+H)^2H^2L^2\right)
   +O\!\left(v^{-4}(h_*+H)^2L H^3\right)
   =O(k^{10}H^6)
  \tag{18}
  \]
  characters per unit gain. For \(q\le a^{-1}\), use
  \(v\asymp k^{-2}q\), \(h_*=O(kL\log(2q)+H)\), and
  \(\sup_{q\ge1}q^{-4}\log^2(2q)<\infty\). For \(q>a^{-1}\),
  \(v=1\), \(q\le M/a\), and \(\log q=O(H)\); then
  \(h_*=O(kLH)\), which is smaller than the right side of (18).
  This capped-tail split is essential: the carrier need not have
  polynomial density independent of \(q\).

* **Uncentred grid G.** The common-neighbourhood prefix lemma gives a
  second endpoint \(T\) of Bohr-relative density
  \(\alpha_T\ge c\alpha\beta^R\), so
  \(\mathcal L(\alpha_T)=O(kH^2)\). Extending the \(L^{P_0}\) norm from
  \(X_i\) to the ambient Bohr box, dividing by the edge density, and
  applying Beker B.11/A.2 costs \(1-O(k^{-2})\) in relative size:
  \(L/P_0=O(k^{-2})\), the endpoint error is
  \(O(\delta+\gamma)=O(k^{-2})\), and \(2^{-1/P_0}=1-O(k^{-2})\).
  The original anomaly is \(\theta\asymp k^{-1}\), so the resulting
  Proposition 3.4 input has \(\varepsilon\asymp k^{-1}\) and
  \(p=P_0\asymp k^2L\), above its \(C\varepsilon^{-1}\mathcal L(\varepsilon)\)
  threshold. Relative Proposition 3.4 gives raw rank
  \[
   O\!\left(k\,(k^2H)^2(kH^2)^2H(kH^2)\right)
    =O(k^8H^9),
  \]
  gain \(\gg k^{-1}\), and extra width cost \(O(kH^2+\log k)\).

These estimates give the following rank-per-gain bounds:
\[
\begin{array}{c|c}
 \text{branch}&\text{auxiliary rank per unit gain}\\ \hline
 \text{edge mean}&O(k^8H^6)\\
 D&O(k^6L^4H^4)\\
 C&O(k^{10}H^6)\\
 G&O(k^9H^9)
\end{array}
\tag{19}
\]
For \(G\), the extra power of \(k\) in the table divides the raw
\(O(k^8H^9)\) rank by its \(k^{-1}\) gain. Each certified gain \(g_s\)
is capped at \(1\), with
\(\alpha_{s+1}\ge(1+g_s)\alpha_s\); hence
\(\sum_s g_s=O(\log(1/\alpha_0))=O(L_0)\).
Since \(H_0,L_0=O(\log(2k))\), (19) yields total auxiliary rank
\[
 U=1+\sum_s|\Delta_s|
 \ll k^{10}L_0H_0^6+k^9L_0H_0^9
       +k^8L_0H_0^6+k^6L_0^5H_0^4
 =O(k^{10}(\log(2k))^7).
\tag{20}
\]
The second term is absorbed because \((\log(2k))^3=O(k)\).

The number of all steps is \(t=O(k^2L_0)\); the number of grid steps is
\(t_G=O(kL_0)\). The ordinary nested-scale and Corollary 3.5 width loss
is \(O(kH_0+\log H_0)\) per step. Proposition 3.4 adds \(O(H_0)\) on C
rectangles and \(O(kH_0^2)\) on G steps, from the sparse endpoint's
log-density; the sampler contributes only the logarithm of its depth.
Therefore
\[
 W:=\log(2/\rho_t)
 =O(k^3L_0H_0+k^2L_0H_0^2+k^2L_0\log H_0)
 =O(k^3(\log(2k))^2).
\tag{21}
\]
The rank bound (20) is obtained before using local widths. Physical rank
is at most \((2t+1)U\), since every frequency is an inherited source
character shifted by at most \(t\) powers of \(x\mapsto2x\). More
precisely, an ordinary increment has
\[
 \Gamma_s\subseteq\Gamma_{s-1}\cup
    (\Gamma_{s-1}\circ\psi^{-1})\cup\Delta_s,
\]
whereas pulling an increment on \(2\widetilde A_j\) back through \(x=2z\)
has
\[
 \Gamma_s\subseteq\Gamma_{s-1}\cup
    (\Gamma_{s-1}\circ\psi)\cup(\Delta_s\circ\psi).
\]
The same two cases cover the uniformization choices \(D_j,D_j/2\), with
\(\Delta_s=\varnothing\). Thus every auxiliary character contributes
only its orbit exponents \([-t,t]\), and the terminal Bohr-volume
compression uses exactly the \(U\) source characters in (20). Consequently
\(\log(2d_s)=O(\log(2k))\) in every local scale condition; there is no
circular width estimate. The corresponding set transfer is exact:
\[
 (1_{2\widetilde A_j}*\mu_{B'})(2z)
   =(1_{\widetilde A_j}*\mu_{B'/2})(z),
\]
so an increment on \(W_j=2\widetilde A_j\) is an increment on
\(\widetilde A_j\subseteq A'\) after pullback; no witness is transferred
through a non-injective map, since \(2\) is an automorphism in the odd
order group.

## 3. Configuration threshold and the already audited transfer

At the graph-count alternative, independent draws \(x_i\in X_i\) satisfy
\[
 \Pr(x_i+x_j\in 2\widetilde A_j\text{ for all }i<j)
 \ge 4^{-(k-1)}\prod_{i<j}\beta_{ij}
 \ge \exp(-Ck^2L_0).
\tag{22}
\]
Every midpoint is in \(\widetilde A_j\subseteq A'\). The terminal
collision probability is at most \(\binom{k}{2}/\min_i|X_i|\).
The checked orbit-compression bound gives
\[
 \frac{|B^{(i)}|}{|G|}
 \ge (2^{-2t-1}\rho_i\rho_t/8)^U,\qquad
 \log\min_i|X_i|
 \ge \log|G|-O(U(W+t+kH_0))-O(L_0).
\tag{23}
\]
The separate collision reserve \(O(k^2L_0)\) is smaller than the leading
term. Thus it suffices that
\[
 \log|G|\ge C\{k^2L_0+U(W+t+kH_0)\}
 \le C' k^{13}(\log(2k))^9.
\tag{24}
\]
The leading product is \(UW=O(k^{13}\log^9(2k))\); the orbit overhead
\(U(t+kH_0)=O(k^{12}\log^8(2k))\) is lower order.

Use the unchanged SSV near-ambient transfer in
[the 1/15 synthesis, §5](luna_1_15_integrated_proof_2026-12-04.md).
Its argument only needs a sufficient configuration threshold and the
near-ambient gap \(k^{-29}\); replacing its \(D_{15}(k)\) by the smaller
\[
 D_{13}(k)=\left\lceil\exp(Ck^{13}(\log(2k))^9)\right\rceil
\]
does not alter the two SSV applications, the Plünnecke/Freiman-2
reduction, or the required polynomial density \(\gg k^{-724}\).
Choose
\[
 k=\left\lfloor c_0
 \frac{(\log n)^{1/13}}{(\log\log n)^{9/13}}\right\rfloor
\]
with \(c_0\) sufficiently small. Then \(D_{13}(k)\le n^{1/2}\), and
the same prefixes provide \(\gg\log n/\log\log n\) independent blocks
of size \(k\). Hence
\[
 M(A)\gg k\frac{\log n}{\log\log n}
 \gg\frac{(\log n)^{14/13}}{(\log\log n)^{22/13}}.
\tag{25}
\]
The standard rational projection of a finite real host preserves its
conflict graph, so the transfer covers real hosts as in the cited
1/15 proof.

## 4. Scope and exact correction to the older local-cost table

The present calculation consistently uses the audited C-test
\(\|J\|_{U(2,P)}^2\ge c_*k^{-2}\), so the positive Gram threshold is
\(a\asymp k^{-2}\). Applying the relative sampler once in Proposition
3.4 and once through Proposition 3.3 in Corollary 3.5 is what gives
the rank prefactors \(\varepsilon^{-1}\) and \(\varepsilon^{-3}\) in
(17), and consequently (20).

The existing §2 tables of
[conditioned_moment_configuration_bound.md](conditioned_moment_configuration_bound.md)
mix parameterizations: the displayed local-backend paragraph still cites
the published \(\varepsilon^{-2}/\varepsilon^{-4}\) ranks, while its
opening candidate uses the sharper \(k^{-2}\) squared C threshold. Its
later tail-budget paragraph also writes \(a\asymp k^{-4}\), which does
not follow from that C threshold. Those older displayed budgets are not
the proof of (20) and should not be used to justify the 1/13 exponent.
The corrected calculation here uses \(a\asymp k^{-2}\) and the
relative-sampling ranks (17) consistently. It relies on the independently
proved sampler above, the checked heterogeneous trichotomy, the local
Gram projection in [luna_c_local_bridge_2026-12-04.md](luna_c_local_bridge_2026-12-04.md),
and the checked orbit and SSV transfer notes. It does not claim the
unrestricted square-root-order objective.
