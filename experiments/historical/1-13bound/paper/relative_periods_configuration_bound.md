# Relative almost-periodicity for Erdős Problem 787

Two changes to the local density increment give

$$g(n)\gg \frac{(\log n)^{1+1/15}}{(\log\log n)^{8/5}}.$$

[The conditioned-moment refinement](conditioned_moment_configuration_bound.md)
keeps this almost-periodicity argument and improves the configuration
threshold from $k^{15}(\log(2k))^9$ to $k^{13}(\log(2k))^9$.

First, an uncentred grid anomaly can be passed to a difference-convolution anomaly at the same moment, without extracting a rare carrier and then raising the moment. Second, after sifting it suffices to preserve the small mean of the **failure** indicator. A multiplicative sampling estimate gains one inverse power of the increment size in the almost-periodicity cost. Both changes use the same local boxes and the same terminal transfer as in [the one-sided sink-splitting bound](sink_split_configuration_bound.md).

## 1. Extract the grid anomaly at its original moment

Let $f:X\times Y\to\{0,1\}$ have density $\beta>0$. For $j\ge 1$ let $T(x_1,\ldots,x_j)$ be the common neighbourhood in $Y$ of the indicated rows, let $Z_j=\mu_Y(T(x_1,\ldots,x_j))$, and set $Z_0=1$. Fix an integer $P\ge2$. Suppose that $\|f\|_{U(R,P)}\ge(1+\theta)\beta$, with $0<\theta\le1$, and write $M_j=\mathbb E Z_j^P$. Since $M_R^{1/(RP)}=\|f\|_{U(R,P)}$, some $1\le j\le R$ satisfies

$$M_j\ge((1+\theta)\beta)^P M_{j-1}.$$

For each prefix of length $j-1$, write $T$ for its common neighbourhood and $d_T(x)=\mathbb E_{y\in T} f(x,y)$ when $T$ is nonempty. Use $d_T=0$ on empty neighbourhoods. Then $M_j=\mathbb E(Z_{j-1}^P\|d_T\|_{L^P(X)}^P)$. Also $M_{j-1}\ge\beta^{(j-1)P}$ by Jensen applied first to the column degrees and then to $Z_{j-1}$. Consequently prefixes with $\mu_Y(T)<\beta^j/2$ contribute at most $2^{-P}\beta^P M_{j-1}$ to $M_j$, even using $\|d_T\|_{L^P(X)}\le 1$. If $P\theta\ge 2$, some remaining prefix satisfies

$$\mu_Y(T)\ge \tfrac12\beta^R,\qquad \|d_T\|_{L^P(X)}\ge (1+\theta/2)\beta.$$

Indeed $(1+\theta)^P-(1+\theta/2)^P\ge P\theta/2>2^{-P}$, so otherwise the contributions from all prefixes contradict the ratio bound. This includes $j=1$, where the prefix is empty and $T=Y$.

In the graph count take $f(x,y)=1_W(x+y)$ on $X=A_i,Y=A_j$ with $W=2\cdot\widetilde A_j$, as in [Beker's local proof](https://arxiv.org/html/2501.10203v2). Extend from $L^P(\mu_{A_i})$ to $L^P(\mu_{B^{(i)}})$ using the factor $\mu_{B^{(i)}}(A_i)^{1/P}=1-O(L/P)$ with $L=\log(2/\alpha)$. After normalising by $\mu_G(W)$ the baseline is $\mu_G(B^{(j)})^{-1}$ with relative error $O(k^{-2})$. Here $P\asymp k^2L$ and $\theta=1/(100k)$, so the anomaly retains size $\Omega(\theta)$. Apply Beker's Lemmas B.11 and A.2 as before to move the $L^P$ norm onto the convolution of regular nested dilates of $B^{(i)}$, with loss $2^{-1/P}$; this too is absorbed in the anomaly. Thus the moment in Proposition 3.4 is $P=O(k^2 L)$ instead of $O(k^4 H^3)$, and the sparse second endpoint $T$ still has logarithmic Bohr-relative density $O(RL+L)=O(kH^2)$, where $H=L+\log(2k)$.

## 2. Relative shift sampling for a rare defect

We replace the almost-periodicity step in [Beker, Theorem A.5](https://arxiv.org/html/2501.10203v2) under its existing hypotheses. Use its notation $A'_1\subseteq B^{(1)}$, $A'_2\subseteq B^{(2)}$, their Bohr-relative densities $\alpha'_1,\alpha'_2$, and the good set $S$ on which the original difference-convolution is large. Let the defect set be $Q=G\setminus S$ and put

$$D=-A'_2,\qquad f(x)=\mathbb E_{a\in D}1_Q(x+a).$$

Hypothesis (i) of Theorem A.5 is $\mathbb E_{x\in A'_1} f(x)\le\varepsilon/16$. Fix the integer $r\ge1$ that will later be used for spectral bootstrapping. Take a regular $B_0=(B^{(2)})_\lambda$ with $\lambda\asymp 1/(rd)$, using a sufficiently small absolute constant. Then $|D+B_0|\le2|B^{(2)}|$, and all shifts in $2r B_0$ belong to $B^{(2)}\subseteq B^{(1)}_{c/d}$. Write $B^\#=B^{(1)}_{1+c/d}$; it contains $A'_1+2r B_0$ and has size at most $2|B^{(1)}|$.

Let $a_1,\ldots,a_m$ be independent uniform samples from $D$, and write $f_{\boldsymbol a}(x)=m^{-1}\sum_i1_Q(x+a_i)$. For $0<u\le1/2$ let

$$E_{\boldsymbol a}(x)=\bigl(|f_{\boldsymbol a}(x)-f(x)|-u f(x)\bigr)_+.$$

For each fixed $x$ the samples are Bernoulli of mean $f(x)$. Bernstein's inequality gives $\Pr(E_{\boldsymbol a}(x)>t)\le 2\exp(-c_1 m u t)$ for $t>0$. To see the uniform dependence on the mean, the Bernstein exponent is at least a constant times $m(u f(x)+t)^2/(f(x)+t)$. If $f(x)\ge t$, use $(u f(x)+t)^2\ge4u f(x)t$; if $f(x)<t$, use $(u f(x)+t)^2\ge t^2$ and $u\le1/2$.

Integrating this tail bound and then averaging over $B^\#$ yields

$$\mathbb E_{\boldsymbol a}\|E_{\boldsymbol a}\|_{L^p(\mu_{B^\#})}^p\le (C p/(m u))^p$$

for positive integer $p$. Hence if $m\ge C' p/(u\zeta)$, at least half the tuples in $D^m$ satisfy $\|E_{\boldsymbol a}\|_{L^p(\mu_{B^\#})}\le\zeta$; call them good. Consider all translations of good tuples by the diagonal vectors $(s,\ldots,s)$ with $s\in B_0$. Counting them inside $(D+B_0)^m$ gives a tuple $\boldsymbol b$ for which

$$T=\{s\in B_0:\boldsymbol b-s\text{ is good}\},\qquad |T|\ge\tfrac12(\alpha'_2/2)^m |B_0|.$$

Fix $s_0\in T$ and put $X=T-s_0$. Then $|X|=|T|$ and $X\subseteq B_0-s_0$, a translate of $B_0$, as well as $X\subseteq B_0-B_0\subseteq (B^{(2)})_{2\lambda}$; it is not asserted that $X\subseteq B_0$ itself. This support distinction causes no Chang--Sanders loss: $T\subseteq B_0$ has the same normalized Fourier magnitudes as $X$, because translation multiplies each Fourier coefficient by a unit-modulus phase, and $|T|/|B_0|=|X|/|B_0|$. Thus the spectral lemma is applied to $T$ inside $B_0$, while the translated set $X$ is used for the shift steps below. For $t=s-s_0\in X$, use the two good tuples $\boldsymbol a=\boldsymbol b-s$ and $\boldsymbol a_0=\boldsymbol b-s_0$. Since $f_{\boldsymbol a}(x+t)=f_{\boldsymbol a_0}(x)$, we have pointwise

$$f(x+t)\le \frac{1+u}{1-u}f(x)+\frac{E_{\boldsymbol a_0}(x)+E_{\boldsymbol a}(x+t)}{1-u}.$$

Now $X\subseteq B_0-B_0$, so for $t_1,\ldots,t_r\in X$, every intermediate shifted copy of $A'_1$ lies in $B^\#$. Choose $p=\lceil\log(2/\alpha'_1)\rceil$. Each error term averaged over such a copy is at most $(|B^\#|/|A'_1|)^{1/p}\zeta\le e\zeta$. Applying the inequality successively with $u=1/(100r)$ and $\zeta=\varepsilon/(1000r)$ gives

$$\mathbb E_{x\in A'_1}f(x+t_1+\cdots+t_r)\le\varepsilon/8.$$

Indeed the initial defect is multiplied by at most $((1+u)/(1-u))^r\le 3/2$ and the total additive error is at most $\varepsilon/32$. Averaging over $t_1,\ldots,t_r$ proves exactly the estimate needed in the cited proof:

$$\langle\mu_X^{(r)}*\mu_{A'_1}\circ\mu_{A'_2},1_S\rangle\ge 1-\varepsilon/8,$$

but the cardinality ratio (equivalently, the density of $T$ in $B_0$) satisfies

$$\exp\bigl(-O(\varepsilon^{-1}r^2\mathcal L(\alpha'_1)\mathcal L(\alpha'_2))\bigr)$$

where $\mathcal L(x)=\log(2/x)$. Here $X$ is contained in the translate $B_0-s_0$ and has relative density $|X|/|B_0|=|T|/|B_0|$ there; the spectral step is written on $T\subseteq B_0$ to keep the reference Bohr set centred. The exponent is $\varepsilon^{-1}$ rather than $\varepsilon^{-2}$. Only the mean of the failure indicator is preserved; this is not an improved additive-error bound for an arbitrary function in the uniform norm.

The corresponding Chang--Sanders rank cost is exactly the logarithm of this relative density, not another sampling factor: at the fixed spectrum threshold $1/2$, the relative Chang bound inside $B_0$ gives
$$
|\Delta|\ll \log\frac{2|B_0|}{|T|}
 \ll m\,\mathcal L(\alpha'_2)
 \ll \varepsilon^{-1}r^2\mathcal L(\alpha'_1)\mathcal L(\alpha'_2).
$$
The first inequality is the relative-to-$B_0$ version of the large-spectrum lemma used in Beker's Theorem A.5; using a global Chang bound without localizing to $B_0$ would incorrectly charge $\log(|G|/|T|)$, including the ambient Bohr-volume loss. Translation from $T$ to $X$ preserves the spectrum magnitudes, so the same $\Delta$ controls the shifts in $X$.

## 3. Bootstrapping and consequences for the local backends

Continue with (18)–(19) of Theorem A.5: since the above convolution places mass at least $1-\varepsilon/8$ on $S$, pairing it with the original difference-convolution gives at least $(1+17\varepsilon/32)\mu(B)^{-1}$. Apply the Chang–Sanders lemma to $T\subseteq B_0$; its large spectrum in modulus is the same as that of $X$. Take $\nu=\varepsilon\sqrt{\alpha_1\alpha_2}/64$ and $r=\lceil\log_2(2/\nu)\rceil$ as in that proof. Fourier bootstrapping then produces the same relative density gain $1+\varepsilon/2$ on the designated first endpoint. The added rank is now

$$d'\ll\varepsilon^{-1}\mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2\mathcal L(\alpha'_1)\mathcal L(\alpha'_2).$$

The width bound has an extra factor $1/r$ from taking $B_0$ narrow enough for all intermediate shifts: it is at least a constant times $\rho\nu/(r d^3(1+d'))$, where $\rho$ is the width of $B^{(2)}$. The other steps and output frequency set are unchanged; this extra logarithmic width cost is $O(\log r)$.

The sifting step in Proposition 3.4 still gives $\mathcal L(\alpha'_i)=O(p\mathcal L(\alpha_i))$ for lifting moment $p\ge C\varepsilon^{-1}\mathcal L(\varepsilon)$. Thus the new rank bound for Proposition 3.4 is

$$O\bigl(\varepsilon^{-1}p^2\mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2\mathcal L(\alpha_1)\mathcal L(\alpha_2)\bigr).$$

In Corollary 3.5, Proposition 3.3 gives a moment $p=O(\varepsilon^{-1}\mathcal L(\gamma))$ from a carrier of density $\gamma$. Increasing it if necessary to satisfy the sifting hypothesis, the new rank bound is

$$O\bigl(\varepsilon^{-3}\mathcal L(\min(\varepsilon,\gamma))^2\mathcal L(\varepsilon\alpha)^2\mathcal L(\alpha)^2\bigr).$$

Both applications have the same strength of increment as in the original statements. The frequency update takes the same form, with the new characters added to the inherited frequency set. The widths gain only the extra cost $O(\log r)$ noted above.

## 4. Iteration for Erdős–Moser

Use $L=\log(2/\alpha)$ and $H=L+\log(2k)$ as in the one-sided sink-splitting proof. The near-ambient application only needs $L,H=O(\log(2k))$. The graph trichotomy, selection of nested scales, and terminal count are unchanged. The costs are now:

| Branch | Relative gain | Local rank or rank per unit gain |
|---|---:|---|
| Uniformisation | $\Omega(k^{-2})$ | No new frequencies |
| Edge mean discrepancy | $\Omega(k^{-2})$ | Local rank $O(k^6H^6)$ |
| Degree anomaly | $\Omega(k^{-1})$ | Local rank $O(k^7H^8)$ |
| Centred Gram anomaly | $\Omega(v)$, $v\gg k^{-2}$ | Rank per unit gain $O(k^{12}L^3H^3)$ |
| Uncentred grid anomaly | $\Omega(k^{-1})$ | Local rank $O(k^8H^9)$ |

For the centred branch, the two estimates per unit gain in §3 of the one-sided note now have $v^{-4}$ instead of $v^{-5}$. The weighted tail calculation bounds $v^{-4}(h_S+H)^2LH^3$ (rectangle) and $v^{-4}(h_S+H)^2H^2L^2$ (degree) by $O(k^{12}L^3H^3)$: the factor $k^8$ is from $v^{-4}$ and the factor $k^4$ from the squared carrier entropy. For G use §1 above with $p=O(k^2H)$ and $h_T=O(kH^2)$ in the new form of Proposition 3.4. This gives $O(k(k^2H)^2(kH^2)^2 H(kH^2))=O(k^8H^9)$.

The total relative gain is $O(\log k)$. Therefore the total auxiliary rank is $O(k^{12}(\log(2k))^7)$, dominated by C. The total logarithmic width cost is still $O(k^3(\log(2k))^2)$: there are $O(k^2\log k)$ steps of common cost $O(k\log k)$, and at most $O(k\log k)$ grid steps with extra cost $O(k(\log k)^2)$. The extra $O(\log r)$ from §3 is within the common cost. Effective rank and the collision estimate in [the Bohr orbit note](bohr_orbit_compression.md) then give the sufficient threshold

$$\log|G|\ge C k^{15}(\log(2k))^9$$

for a nondegenerate $k$-configuration in the polynomial-density regime. The near-ambient reduction and prefix selection there apply at $k$ a small constant times $(\log n)^{1/15}/(\log\log n)^{9/15}$. They supply $\gg\log n/\log\log n$ independent blocks of that size, yielding the stated lower bound. The argument still uses full $k$-configurations and does not establish the order of $g(n)$.
