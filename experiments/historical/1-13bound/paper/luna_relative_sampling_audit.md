# Independent audit of relative shift sampling

## Verdict

The replacement in [relative_periods_configuration_bound.md](relative_periods_configuration_bound.md) §§2–3 is valid under the hypotheses of Beker v2, Theorem A.5, and also for the nested-box inputs used by [conditioned_moment_configuration_bound.md](conditioned_moment_configuration_bound.md). I found no missing density, support, sign, or shrinkage step. The argument is specifically about the nonnegative failure indicator \(1_{G\setminus S}\); it is not a claim for an arbitrary signed defect function. A wording clarification now distinguishes \(X\subseteq B_0-s_0\) from the centred box \(B_0\); this changes no estimate or parameter.

## 1. Empirical sampling and measure

Use Beker's notation: \(A'_1\subseteq B^{(1)}\), \(A'_2\subseteq B^{(2)}\), and \(S\subseteq B^{(1)}-B^{(2)}\), with
\[
 \langle\mu_{A'_1}\circ\mu_{A'_2},1_S\rangle\ge1-\varepsilon/16.
\]
Let \(Q=G\setminus S\), \(D=-A'_2\), and
\[
 f(x)=\mathbb E_{a\sim\mu_D}1_Q(x+a).
\]
Then \(f\in[0,1]\), and exactly
\[
 \mathbb E_{x\sim\mu_{A'_1}}f(x)
 =\langle\mu_{A'_1}\circ\mu_{A'_2},1_Q\rangle
 \le\varepsilon/16.
\]
The sign is correct: \(a=-y\), so \(x+a=x-y\).

Choose \(B_0=(B^{(2)})_\lambda\) regular with \(\lambda\asymp (rd)^{-1}\), where \(r\) is the later Fourier-bootstrapping power and the absolute constant in \(\lambda\) is small. Since \(B^{(2)}\) is regular and \(D\subseteq B^{(2)}\),
\[
 |D+B_0|\le |B^{(2)}+B^{(2)}_\lambda|\le2|B^{(2)}|.
\]
For independent uniform \(a_1,\ldots,a_m\in D\), put
\[
 f_{\mathbf a}(x)=m^{-1}\sum_{i=1}^m1_Q(x+a_i),\qquad
 E_{\mathbf a}(x)=(|f_{\mathbf a}(x)-f(x)|-u f(x))_+.
\]
For fixed \(x\), the summands are Bernoulli with mean \(f(x)\). Bernstein's inequality gives, for \(t>0\),
\[
 \mathbb P_{\mathbf a}(E_{\mathbf a}(x)>t)
 \le2\exp(-c m u t).
\]
Indeed the Bernstein exponent is \(\gg m(uf(x)+t)^2/(f(x)+t)\). If \(f(x)\ge t\), this is \(\gg mut\); if \(f(x)<t\), it is \(\gg mt\ge mut\). For \(t>1\) the event is empty. Integrating the tail,
\[
 \mathbb E_{\mathbf a}\|E_{\mathbf a}\|_{L^p(\mu_{B^\#})}^p
 \le (C p/(mu))^p,\qquad B^\#=B^{(1)}_{1+c/d}.
\]
Thus \(m\ge C' p/(u\zeta)\) makes at least half of \(D^m\) good, where “good” means \(\|E_{\mathbf a}\|_{L^p(\mu_{B^\#})}\le\zeta\).

This is a probability measure on \(D^m\) with replacement; the cardinality statement follows because all tuples are equally likely. Counting incidences \((\mathbf a,s)\) with \(\mathbf a\) good and \(s\in B_0\), mapped to \(\mathbf b=\mathbf a+(s,\ldots,s)\in(D+B_0)^m\), gives some \(\mathbf b\) for which
\[
 T=\{s\in B_0:\mathbf b-s\text{ is good}\},\qquad
 |T|\ge\tfrac12\left(\frac{|D|}{2|B^{(2)}|}\right)^m|B_0|
 =\tfrac12(\alpha'_2/2)^m|B_0|.
\]
For fixed \(\mathbf b,s\), the tuple \(\mathbf a=\mathbf b-s\) is unique, so this incidence count has no multiplicity loss. Hence \(T\) has relative density at least \(\frac12(\alpha'_2/2)^m\) in \(B_0\).

## 2. Relative defect propagation and support

Fix \(s_0\in T\), let \(X=T-s_0\), and for \(s\in T\) set \(\mathbf a=\mathbf b-s\), \(\mathbf a_0=\mathbf b-s_0\). These are both good and
\[
 f_{\mathbf a}(x+s-s_0)=f_{\mathbf a_0}(x).
\]
From \(|f_{\mathbf a}-f|\le u f+E_{\mathbf a}\), with \(f\ge0\), it follows pointwise that
\[
 f(x+t)\le\frac{1+u}{1-u}f(x)
  +\frac{E_{\mathbf a_0}(x)+E_{\mathbf a}(x+t)}{1-u},
 \qquad t=s-s_0.
\]
No sign assumption on the original Fourier coefficients is used here; only \(Q\) being an indicator matters.

Because \(T\subseteq B_0\) and \(B_0\) is symmetric, \(X\subseteq B_0-B_0\subseteq2B_0\). Taking the absolute constant in \(\lambda\asymp1/(rd)\) small enough gives \(2rB_0\subseteq B^{(2)}\subseteq B^{(1)}_{c/d}\). Thus every partial sum of at most \(r\) shifts from \(X\), when added to \(A'_1\subseteq B^{(1)}\), lies in \(B^\#=B^{(1)}_{1+c/d}\). This is the support needed for the \(L^p(\mu_{B^\#})\) error bound. Regularity of \(B^{(1)}\), with the same absolute \(c\) small, gives \(|B^\#|\le2|B^{(1)}|\).

Take \(p_0=\lceil\log(2/\alpha'_1)\rceil\). For any intermediate translate \(A'_1+z\subseteq B^\#\), Hölder gives
\[
 \mathbb E_{x\sim\mu_{A'_1}}E_{\mathbf a}(x+z)
 \le\left(\frac{|B^\#|}{|A'_1|}\right)^{1/p_0}
       \|E_{\mathbf a}\|_{L^{p_0}(\mu_{B^\#})}
 \le e\zeta.
\]
Set \(u=1/(100r)\), \(\zeta=\varepsilon/(1000r)\). Iterating the pointwise inequality \(r\) times multiplies the initial defect by at most \(((1+u)/(1-u))^r\le3/2\), while the accumulated additive error is \(<\varepsilon/32\). Therefore, for every \(t_1,\ldots,t_r\in X\),
\[
 \mathbb E_{x\sim\mu_{A'_1}}
 f(x+t_1+\cdots+t_r)\le\varepsilon/8.
\]
Averaging the independent shifts and using \(D=-A'_2\) proves exactly
\[
 \langle\mu_X^{(r)}*\mu_{A'_1}\circ\mu_{A'_2},1_S\rangle
 \ge1-\varepsilon/8.
\]
Here the translated tuple identity controls \(x-y+\sum t_i\), the support of the difference convolution. The set \(X\) lies in the translate \(B_0-s_0\), has density \(|T|/|B_0|\), and has the same large spectrum in modulus as \(T\subset B_0\).

The sample count is
\[
 m=O\!\left(\frac{p_0r^2}{\varepsilon}\right),
\]
so
\[
 \log\frac{|B_0|}{|T|}
 =O\!\left(\varepsilon^{-1}r^2
       \mathcal L(\alpha'_1)\mathcal L(\alpha'_2)\right).
\]
This is the asserted one-power gain over the previous \(\varepsilon^{-2}\) exponent.

## 3. Chang–Sanders step, radius loss, and local inputs

Apply Chang–Sanders to \(T\subseteq B_0\), not to an incorrectly supported translate: translation from \(T\) to \(X=T-s_0\) changes only Fourier phases, hence preserves the modulus of every Fourier coefficient. The usual large-spectrum and bootstrapping argument of Beker Theorem A.5 therefore gives
\[
 d'\ll\varepsilon^{-1}r^2\mathcal L(\alpha'_1)\mathcal L(\alpha'_2).
\]
Since \(B_0\) has width \(\asymp\rho/(rd)\), while the original Beker proof uses a width \(\asymp\rho/d\) dilate, the resulting regular Bohr set has
\[
 \rho'\gg\frac{\rho\,\nu}{r d^3(1+d')},
 \qquad \nu=\varepsilon\sqrt{\alpha_1\alpha_2}/64.
\]
This is exactly one extra factor \(1/r\), not \(1/\varepsilon\) or a density power. The added logarithmic width loss is \(O(\log r)\).

The proof's later Fourier estimate is sign-robust: on the large spectrum, the Bohr condition bounds \(|\chi(t)-1|\); off it, \(|\widehat{\mu_X}(\chi)|^r\le2^{-r}\). Triangle inequalities use absolute values, so no positivity of Fourier coefficients is assumed. Positivity is instead supplied by the probability measures and by Beker's positive-high set \(S\). The relative-sampling lemma is not being applied to an arbitrary signed anomaly. Beker's Corollary 3.5 routes an absolute degree/correlation discrepancy to a positive self-convolution anomaly before invoking Proposition 3.4/Theorem A.5.

For Proposition 3.4, the internal sifting step is unchanged: its input moment \(p_{\rm lift}\ge C\varepsilon^{-1}\mathcal L(\varepsilon)\) yields \(\mathcal L(\alpha'_i)=O(p_{\rm lift}\mathcal L(\alpha_i))\). Substituting the new \(d'\) gives
\[
 O\!\left(\varepsilon^{-1}p_{\rm lift}^2
 \mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2
 \mathcal L(\alpha_1)\mathcal L(\alpha_2)\right).
\]
For Corollary 3.5, Proposition 3.3 supplies \(p_{\rm lift}=O(\varepsilon^{-1}\mathcal L(\gamma))\), giving the stated \(\varepsilon^{-3}\) rank dependence.

In the conditioned C-rectangle application, translate the shifted second box away as in Beker's proof; then \(A'_1\subset B^{(1)}\), \(A'_2\subset B^{(2)}\), with regular nested boxes \(B^{(2)}\subseteq B^{(1)}_{c/d}\). The failure set is the complement of the positive high-correlation set. Its average over \(A'_1\circ A'_2\) is the hypothesis above. The extra regular dilate \(B_0\) is supported inside \(B^{(2)}\), and all translated \(A'_1\) copies lie in \(B^\#\). The sparse endpoint densities affect \(\mathcal L(\alpha'_i)\) exactly through the displayed product; they do not invalidate the sampler. Thus the relative rank and the \(1/r\) shrinkage used in the conditioned C budget have the claimed powers. No additional patch or density loss is required.


## 4. Cross-check against Beker's final version

I checked these interfaces against the arXiv PDF marked as Beker's final version (dated 6 October 2026), not an earlier preprint snapshot. Its Theorem A.5 has the two inputs used above: (i) most of the $A'_1\circ A'_2$ mass lies on $S$, and (ii) the *unprimed* convolution is pointwise large on $S$. The sampler changes only the proof of the shift-set construction needed for (i); the pointwise correlation hypothesis (ii), Fourier bootstrap, and output conclusion are retained. The final version's Proposition 3.4 requires $p\ge C\varepsilon^{-1}\mathcal L(\varepsilon)$ and has the published $\varepsilon^{-2}$ rank prefactor; Corollary 3.5 has the published $\varepsilon^{-4}$ prefactor. Thus the one-power reductions above are precisely the contribution of the separate sampler, not a misreading of Beker's statements. This verifies the dependency interface, but does not turn the sampler or the global conditioned-moment route into a published or independently closed theorem.

## 5. Primary-source check of the relative spectrum step

Schoen--Sisask's [Proposition 5.3](https://arxiv.org/html/1408.2568) directly covers the centering issue: for $T\subseteq B_0$ in a regular Bohr set, it annihilates $\operatorname{Spec}_{1/2}(\mu_T)$ using $O(\log(2/\mu_{B_0}(T)))$ added characters and a radius loss depending on this relative density. Their subsequent proof explicitly translates $T$ to $X=T-s_0$ before using the spectrum. Translation changes Fourier phases only, so $|\widehat{\mu_X}(\chi)|=|\widehat{\mu_T}(\chi)|$. Therefore the sampler's density estimate $|T|/|B_0|\ge\frac12(\alpha'_2/2)^m$ is exactly the parameter required by the relative Chang--Sanders step; no $\log(1/\mu_G(B_0))$ term is introduced. The primary source matches the support and density used here. This closes the spectral-localization check, but leaves the global $k^{13}$ configuration argument conditional on its remaining iteration and transfer interfaces.
