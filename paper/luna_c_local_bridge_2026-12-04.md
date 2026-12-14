# The conditioned C-branch: positive Gram tail to a regular Bohr increment

**Result and scope.** This note closes the local C-branch bridge in
[conditioned_moment_configuration_bound.md](conditioned_moment_configuration_bound.md), conditional on the explicit edge-mean/uniformization hypotheses below and on the relative-sampling versions of Beker’s Corollary 3.5 and Proposition 3.4 stated in [relative_periods_configuration_bound.md](relative_periods_configuration_bound.md), §3. The bridge is: a large even grid moment of the centered edge kernel gives a *positive* Gram tail; that tail yields either a signed degree carrier or a positive rectangle; each alternative satisfies the actual nested-Bohr hypotheses and produces a relative density increment of size \(\Omega(v)\). This does **not** prove the full conditioned \(1/13\) candidate or the unrestricted order of \(g(n)\).

The primary backend statements are Beker, [arXiv:2501.10203v2, Propositions 3.3–3.4 and Corollary 3.5](https://arxiv.org/html/2501.10203v2); the one-power rank saving used here is the relative failure-set sampling refinement in the linked local note, not Beker’s original \(\varepsilon^{-4}\)/\(\varepsilon^{-2}\) prefactors. Its translation, support, defect-sign, and Schoen–Sisask interfaces are checked in [luna_relative_sampling_audit.md](luna_relative_sampling_audit.md).

## 1. Local hypotheses

Let \(G\) be a finite abelian group of odd order, with normalized Haar probability \(\mu\). Let \(B=\mathrm{Bohr}(\Gamma;\rho_B)\) be a regular Bohr set of rank \(d\), and let \(B'=B_{\lambda'}\subseteq B\) be a regular dilate. Use uniform conditional measures on sets. Suppose
\[
 A,W\subseteq B,\qquad X\subseteq B',\qquad
 \mu_B(A)=\alpha(1+O(\eta)),\quad
 \mu_B(W)=\alpha(1+O(\eta)),\quad
 \xi:=\mu_{B'}(X)\ge \alpha/2,
\]
where \(0<\alpha\le1\). Put
\[
 f(x,y)=1_W(x+y),\quad
 \beta=\mathbb E_{x\in X,y\in A}f(x,y),\quad
 F=f/\beta,\quad D(x)=\mathbb E_{y\in A}F(x,y),\quad J=F-D.
\]
Assume the already-established edge-mean and scale-uniformization bounds
\[
 \beta=\alpha(1+O(\eta)),\qquad \eta\le c_0 a,\qquad
 a=c_a k^{-2},
 \tag{1}
\]
with sufficiently small absolute \(c_0,c_a>0\).

For the actual conditioned candidate, \(P=2\lceil C_0 kL_*\rceil\), where \(L_*=\log(2/\alpha_*)\), \(C_0\) is sufficiently large, and the minimum edge density \(\alpha_*\asymp\alpha\). Thus \(L_*\asymp L\), and the precise local assumption used below is
\[
 c_1 kL\le P\le c_2 kL,\qquad P\text{ even},\qquad
 \alpha\ge c k^{-724}.
 \tag{2}
\]
The C-test is
\[
 \|J\|_{U(2,P)}^2\ge c_3 k^{-2}.
 \tag{3}
\]
Here
\[
 \|J\|_{U(2,P)}^{2P}
 =\mathbb E_{x,x'\in X}
    \left(\mathbb E_{y\in A}J(x,y)J(x',y)\right)^P.
\]
The application has \(X=A_i\subseteq B^{(i)}=B'\), \(A=A_j\subseteq B^{(j)}=B\), and \(W=2\cdot\widetilde A_j\subseteq B^{(j)}\). The translated host is denoted \(A_0\); the local endpoint \(A_j=A_0\cap B^{(j)}\) and \(\widetilde A_j=A_0\cap(\tfrac12 B^{(j)})\) are both subsets of \(A_0\), but \(\widetilde A_j\) need not be a subset of \(A_j\).

For the degree backend, assume the nested scale also obeys
\[
 \lambda'\ll \frac{\alpha\eta}{kd}.
 \tag{4}
\]
Since \(v\ge a\) below and \(\eta\ll a\), (4) implies the normalized Corollary 3.5 condition
\(\lambda'\le c\,\varepsilon\alpha/d\) with \(\varepsilon=c'v\), after reducing absolute constants.

Write \(H=L+\log(2k)\). Under (2), \(L,H=O(\log(2k))\).

## 2. Positive Gram tail

Define
\[
 K(x,x')=\mathbb E_{y\in A}J(x,y)J(x',y),\qquad
 M=\beta^{-2},\qquad \sigma=\|K\|_{L^P(X^2)}.
\]
Since \(0\le F,D\le\beta^{-1}\), \(|J|\le\beta^{-1}\), so \(|K|\le M\). By the definition of the even grid norm,
\[
 \sigma=\|J\|_{U(2,P)}^2\ge c_3 k^{-2}.
 \tag{5}
\]
For every odd integer \(r\), Fubini and real-valuedness give
\[
 \mathbb E_{x,x'}K(x,x')^r
 =\mathbb E_{y_1,\ldots,y_r\in A}
   \left(\mathbb E_{x\in X}\prod_{t=1}^rJ(x,y_t)\right)^2\ge0.
 \tag{6}
\]
Let \(A_\pm=\mathbb E(K_\pm)^P\). If \(A_+\ge\sigma^P/2\), then
\(\|K_+\|_P\ge2^{-1/P}\sigma\). Otherwise \(A_->\sigma^P/2\). Using (6) with \(r=P+1\), the bound \(K_+^{P+1}\le M K_+^P\), and monotonicity of probability-space moments,
\[
 M A_+\ge \mathbb E K_+^{P+1}
 \ge \mathbb E K_-^{P+1}
 \ge A_-^{1+1/P}.
\]
Thus in either case
\[
 \|K_+\|_P\gg \sigma(\sigma/M)^{1/P}\gg k^{-2}.
 \tag{7}
\]
For the last comparison, (1)–(2) give \(M/\sigma\ll\alpha^{-2}k^2\), hence
\[
 P^{-1}\log(M/\sigma)
 =O\!\left(\frac{L+\log(2k)}{kL}\right)=O(1).
\]
This only needs an absolute lower bound on \((\sigma/M)^{1/P}\); the stronger assertion \(O(1/k)\) for this exponent is not needed and need not hold when \(\alpha\) is constant.

Choose \(a=c_a k^{-2}\) so that \(\|K_+\|_P\ge2a\). Layer cake then gives some real \(q\ge1\) with
\[
 \gamma_E:=\mathbb P_{x,x'}(K(x,x')\ge aq)\ge q^{-2P}.
 \tag{8}
\]
Indeed, if every such level failed, then
\[
 \mathbb E K_+^P
 =P\int_0^\infty t^{P-1}\mathbb P(K_+>t)\,dt
 \le a^P+Pa^{2P}\int_a^\infty t^{-P-1}\,dt
 =2a^P,
\]
contradicting (7). Since \(K_+\le M\), \(q\le M/a\ll\alpha^{-2}k^2\). Put
\[
 \tau=aq,\qquad v=\min(\tau,1)=a\min(q,a^{-1}).
 \tag{9}
\]
Then \(v\gg k^{-2}\). The cap at \(1\) only caps the eventual gain; on the selected set \(K\ge\tau\ge v\).

## 3. Carrier-or-rectangle dichotomy

Let
\[
 E=\{(x,x'):K(x,x')\ge\tau\},\qquad
 d(x)=\mathbb E_{y\in A}f(x,y)=\beta D(x).
\]
If at least half the \(E\)-mass has first coordinate in
\(X_{\rm hi}=\{x:d(x)>2\beta\}\), then
\[
 C:=X_{\rm hi}\subseteq X\subseteq B',
 \qquad \mu_{B'}(C)\ge \xi\gamma_E/2,
 \qquad \mathbb E_C d>2\beta.
 \tag{10}
\]
This is the positive degree-carrier branch.

Otherwise, averaging first coordinates of \(E\) gives \(x_0\in X\) for which
\[
 S=\{x'\in X:K(x_0,x')\ge\tau\},\qquad
 \mu_X(S)\ge\gamma_E/2.
 \tag{11}
\]
Set \(T=\{y\in A:f(x_0,y)=1\}\) and \(d_0=\mu_A(T)=d(x_0)\le2\beta\).
The exact Gram identity is
\[
 \mathbb E_{y\in A} f(x_0,y)f(x',y)
 =d_0d(x')+\beta^2K(x_0,x').
 \tag{12}
\]
The left side is at most \(d_0\); for \(x'\in S\), the right side is at least \(\beta^2\tau\). Therefore \(d_0\ge v\beta^2>0\), and averaging (12) over \(y\in T\) gives
\[
 \mathbb E_{x'\in S,y\in T}f(x',y)
 =\mathbb E_S d(x')+\frac{\beta^2}{d_0}\mathbb E_S K(x_0,x').
 \tag{13}
\]
If \(|\mathbb E_Sd-\beta|\ge v\beta/4\), \(S\) is a signed degree carrier. Otherwise \(\mathbb E_S d\ge(1-v/4)\beta\), while \(K\ge\tau\ge v\) and \(d_0\le2\beta\) make the second term in (13) at least \(v\beta/2\). Hence
\[
 \mathbb E_{S\times T} f\ge (1+v/4)\beta.
 \tag{14}
\]
This is a positive rectangle.

In either low-row outcome, (8) and (11) imply the actual Bohr-relative carrier density
\[
 \mu_{B'}(S)\ge \xi\gamma_E/2\ge(\alpha/4)q^{-2P}.
 \tag{15}
\]
The same lower bound applies to \(C\) in (10). In either branch, let \(C_*\) be the carrier actually used, \(\gamma_*=\mu_{B'}(C_*)\), and
\(h_*=\log(2/\gamma_*)\). Then
\[
 h_*\le 2P\log(2q)+L+O(1)
      =O(kL\log(2q)+H).
 \tag{16}
\]
The rectangle endpoint has a separate density bound; using \(T\subseteq A\) and \(d_0\ge v\beta^2\),
\[
 \alpha_T:=\mu_B(T)=\mu_B(A)\mu_A(T)
 \ge c v\alpha^3,\qquad \alpha_T\le C\alpha^2.
 \tag{17}
\]
In particular \(\mathcal L(\alpha_T)=O(H)\), since \(v\gg k^{-2}\) and \(\alpha\ge c k^{-724}\).

## 4. Normalization and the degree-carrier backend

Use Beker’s convolution convention
\[
 \mu_U\circ\mu_V(z)=\mathbb E_t\mu_U(t)\mu_V(t-z),
\]
where \(\mu_U=1_U/\mu(U)\) is the ambient probability density. For nonempty \(U\subseteq A\) and \(C\subseteq B'\), direct substitution \(t=x+y\) gives the exact identity
\[
 \langle\mu_W\circ\mu_U,\mu_C\rangle
 =\frac{1}{\alpha_W\mu(B)}
   \mathbb E_{x\in C,y\in U}1_W(x+y),
 \qquad \alpha_W=\mu_B(W).
 \tag{18}
\]
Thus the baseline \(\mu(B)^{-1}\) is exactly the rectangle mean \(\alpha_W\) divided by \(\alpha_W\mu(B)\); no factor of \(\mu(U)\) is missing.

For \(C=X_{\rm hi}\), (10), \(\beta=\alpha(1+O(\eta))\), and \(\alpha_W=\alpha(1+O(\eta))\) make the normalized correlation exceed baseline by an absolute constant. For the signed carrier \(S\), \(\eta\ll a\le v\) and (13)’s signed alternative give
\[
 \left|\langle\mu_W\circ\mu_A,\mu_S\rangle-\mu(B)^{-1}\right|
 \ge c v\,\mu(B)^{-1}.
 \tag{19}
\]
The absolute value is essential: it handles either sign of the degree deviation.

Apply the relative Corollary 3.5 with
\[
 A_1=W,\quad A_2=A,\quad C\in\{X_{\rm hi},S\},\quad
 \varepsilon=c'v.
\]
Both endpoint densities in \(B\) are \(\asymp\alpha\), and \(C\subseteq B'\). By (4), \(\eta\ll a\le v\), and \(\varepsilon=c'v\),
\(\lambda'\ll\alpha\eta/(kd)\le c\varepsilon\alpha/d\) after fixing the absolute constants, so Beker’s required inner-scale condition \(B'\subseteq B_{c\varepsilon\alpha/d}\) holds. If \(\gamma_C=\mu_{B'}(C)\), the relative-sampling rank bound and width guarantee are
\[
 d_{\rm deg}\ll
 \varepsilon^{-3}\mathcal L(\min(\varepsilon,\gamma_C))^2
 \mathcal L(\varepsilon\alpha)^2\mathcal L(\alpha)^2,
 \qquad
 \widetilde\rho\gg
 \frac{\lambda'\rho_B\,\varepsilon\alpha}
      {r_{\rm deg}d^5(1+d_{\rm deg})},
 \qquad r_{\rm deg}=O(H).
 \tag{20}
\]
Here \(r_{\rm deg}\) is the relative-sampling length in the Corollary 3.5 application; \(r_{\rm deg}=O(\mathcal L(\varepsilon\alpha))=O(H)\). Also \(\mathcal L(\min(\varepsilon,\gamma_C))=O(h_*+H)\),
\(\mathcal L(\varepsilon\alpha)=O(H)\), and
\(\mathcal L(\alpha)=L\). The output is a regular Bohr increment of relative size \(\Omega(v)\) on \(W\) or \(A\). The extra sampler width divisor \(r_{\rm deg}=O(H)\) costs \(O(\log H)\) in logarithmic width. Its rank per unit gain is
\[
 O\!\left(v^{-4}(h_*+H)^2H^2L^2\right).
 \tag{21}
\]

## 5. Positive-rectangle backend, including the sparse endpoint

For (14), (18) and \(\beta/\alpha_W=1+O(\eta)\) give
\[
 \langle\mu_W\circ\mu_T,\mu_S\rangle
 \ge(1+c_4v)\mu(B)^{-1}.
 \tag{22}
\]
Hölder on \(S\subseteq B'\) gives
\[
 \|\mu_W\circ\mu_T\|_{L^p(\mu_{B'})}
 \ge \mu_{B'}(S)^{1/p}
      \langle\mu_W\circ\mu_T,\mu_S\rangle.
\]
Choose an integer
\[
 p\ge C v^{-1}(h_*+H).
 \tag{23}
\]
Then \(\mu_{B'}(S)^{1/p}\ge1-c_4v/4\), and
\(p\ge C\varepsilon^{-1}\mathcal L(\varepsilon)\), the moment threshold in Proposition 3.4. Thus the norm is at least
\((1+c_5v)\mu(B)^{-1}\).

Choose regular nested dilates \(B_1=(B')_{\lambda_1}\) and
\(B_2=(B_1)_{\lambda_2}\) with
\(\lambda_1,\lambda_2\in[c/(2d),c/d]\) and \(c\) small. Then
\(B_2\subseteq(B_1)_{c/d}\), exactly the Proposition 3.4 scale condition. The measure \(\nu=\mu_{B_1}*\mu_{B_2}\) is supported on \(2B'_{c/d}\), and \(B_2\) has width \(\rho_2=\lambda'\lambda_1\lambda_2\rho_B\). Beker’s Lemma B.11 and Lemma A.2 transfer the \(L^p(\mu_{B'})\) estimate to some translate of \(\mu_{B_1}*\mu_{B_2+x}\) with only a \(2^{-1/p}\) loss, absorbed by the \(c_5v\) excess because \(p\gg v^{-1}\).

Apply the relative-sampling Proposition 3.4 with reference set \(B\), endpoints \(W,T\), and
\[
 \alpha_1=\alpha_W\asymp\alpha,\qquad
 \alpha_2=\alpha_T\ge c v\alpha^3,\qquad \varepsilon=c_6v.
\]
The theorem permits unequal endpoint densities. Its relative rank and width bounds are
\[
 d_{\rm rect}\ll \varepsilon^{-1}p^2
   \mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2
   \mathcal L(\alpha_1)\mathcal L(\alpha_2),
 \qquad
 \rho_{\rm out}\gg
   \frac{\rho_2\,\varepsilon\sqrt{\alpha_1\alpha_2}}
        {r_{\rm rect}d^3(1+d_{\rm rect})},
 \qquad r_{\rm rect}=O(H).
 \tag{24}
\]
The relative sampler contributes the displayed \(r_{\rm rect}=O(\mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2}))=O(H)\) width divisor, costing \(O(\log H)\) in logarithmic width. By (17), \(\mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})=O(H)\),
\(\mathcal L(\alpha_1)=O(L)\), and
\(\mathcal L(\alpha_2)=O(H)\). With (23),
\[
 d_{\rm rect}\ll v^{-3}(h_*+H)^2 L H^3.
 \tag{25}
\]
The output is a regular Bohr density increment of relative size \(\Omega(v)\) on \(W\); its rank per unit gain is
\(O(v^{-4}(h_*+H)^2LH^3)\).

## 6. Tail optimization, source/host transfer, and exact conclusion

From \(q\le M/a\ll\alpha^{-2}k^2\), \(\log(2q)=O(H)\). For
\(1\le q\le a^{-1}\), \(v=aq\asymp k^{-2}q\), so
\[
 v^{-4}(h_*+H)^2
 \ll k^8q^{-4}\bigl(k^2L^2\log^2(2q)+H^2\bigr)
 \ll k^{10}L^2.
 \tag{26}
\]
We used \(\sup_{q\ge1}q^{-4}\log^2(2q)<\infty\) and
\(H^2\ll k^2L^2\). For \(q>a^{-1}\), \(v=1\) and
\(h_*+H=O(kLH)\), giving the same \(O(k^{10}L^2)\) bound in the polynomial-density regime. Equations (21), (25)–(26), and \(L\le H\) give in either branch
\[
 \frac{d_{\rm loc}}{\text{relative gain}}
 \ll k^{10}L^3H^3.
 \tag{27}
\]

For the application, Beker’s output is on one of \(A_j\) or
\(W=2\cdot\widetilde A_j\), where \(A_j=A_0\cap B^{(j)}\) and
\(\widetilde A_j=A_0\cap(\tfrac12 B^{(j)})\). For any endpoint
\(D\subseteq B\) of relative density \(\alpha_D\),
\(\mu_D=1_D/(\alpha_D\mu(B))\); hence Beker’s output
\(\|\mu_D*\mu_{\widetilde B}\|_\infty\ge(1+c\varepsilon)\mu(B)^{-1}\)
is equivalent to
\(\|1_D*\mu_{\widetilde B}\|_\infty\ge(1+c\varepsilon)\alpha_D\).
If the endpoint is \(A_j\), inclusion \(A_j\subseteq A_0\) transfers the
increment to the translated host. Since every local endpoint density is
\(\alpha(1+O(\eta))\) and \(\eta\ll v\), the gain survives comparison with
the host density \(\alpha\). If the endpoint is \(W\), the automorphism
\(x\mapsto2x\) gives the pointwise identity
\((1_W*\mu_{\widetilde B})(2z)
 =(1_{\widetilde A_j}*\mu_{\frac12\widetilde B})(z)\); since
\(\widetilde A_j\subseteq A_0\), this gives the same relative increment
on \(A_0\) at the half-scale. This does not use
\(\widetilde A_j\subseteq A_j\). The scale-selection family already
retains the doubled/halved frequency set, so this transfer changes no
auxiliary rank. Translation from \(A_0=A-x\) back to the original host
does not change density.

The only use of the Schoen–Sisask input is inherited inside the relative-sampling replacement of Beker’s Theorem A.5. After sifting, Beker uses \(S'=(A'_1-A'_2)\cap S\subseteq B^{(1)}-B^{(2)}\) with \(\langle\mu_{A'_1}\circ\mu_{A'_2},1_{S'}\rangle\ge1-\varepsilon/16\); its defect is the nonnegative indicator \(1_{G\setminus S'}\), with small average on the sifted endpoint. The signed degree alternative is handled earlier by Corollary 3.5’s absolute-correlation hypothesis; no signed function is passed to this failure-set sampler. In the rectangle branch the correlation on the good set is positive as required by Theorem A.5. The local sampling audit checks the translation from \(S\) to the shift set \(X\): the spectral magnitudes are invariant under this translation, and each iterated translate stays in the regular enlarged box.

**Conclusion.** Under (1)–(4) and the cited relative-sampling backends, the C branch has a complete local derivation: the positive Gram tail yields the signed-carrier or positive-rectangle alternative, both meet Beker’s actual nested-Bohr hypotheses, and either produces an \(\Omega(v)\) regular-Bohr density increment with per-unit-gain rank \(O(k^{10}L^3H^3)\). This sublemma leaves untouched the nonlocal candidate gates: the actual deleted-count and row-bad-mass hypotheses, the graph-count induction interface, and the cumulative Bohr iteration/terminal transfer needed to infer an asymptotic bound for \(g(n)\).










