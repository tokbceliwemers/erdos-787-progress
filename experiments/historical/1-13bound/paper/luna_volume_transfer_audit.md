# Audit of orbit volume, collisions, and transfer

## Verdict

The character-orbit volume argument in [bohr_orbit_compression.md](bohr_orbit_compression.md) §1 is valid for the local frequency updates used here. Its volume cost is \(O(U(\log(2/\rho_t)+t+kH))\), with \(U=1+\sum_s|\Delta_s|\). The near-ambient and unrestricted-host transfers in §3 also check quantitatively.

There is one precise undercount in the displayed collision condition in §2 of the orbit note: it uses a configuration probability \(\frac12(\alpha_t/2)^{\binom{k}{2}}\), whereas the conditioned graph-count input guarantees only \(4^{-(k-1)}(\alpha_t/2)^{\binom{k}{2}}\). The sufficient minimum-sample-set size in that line therefore needs an extra factor \(4^{k-1}\). This is absorbed by the already present \(O(k^2L)\) term in the volume threshold and does not change (5) or the final logarithmic powers. The conditioned note's own lower bound \(\exp(-O(k^2L))\) is correct.

## 1. Character orbit and volume

Let \(\psi(x)=2x\), an automorphism because \(|G|\) is odd. The local update has the form
\[
 \Gamma_s\subseteq \Gamma_{s-1}\cup
   (\Gamma_{s-1}\circ\psi^{\sigma_s})\cup\Delta_s,
 \qquad \sigma_s\in\{-1,1\}.
\]
This includes both local cases: an increment on the undoubled endpoint retains
\(\Gamma\cup(\Gamma\circ\psi^{-1})\); an increment on the doubled endpoint followed by pulling back under \(x\mapsto x/2\) composes that set with \(\psi\), giving \((\Gamma\circ\psi)\cup\Gamma\). New auxiliary frequencies are likewise composed by this automorphism when needed; their cardinality is unchanged.

Inductively every terminal character is \(\chi\circ\psi^a\) for a source \(\chi\in\{1\}\cup\bigcup_s\Delta_s\) and an exponent \(|a|\le t\). Thus \(|\Gamma_t|\le(2t+1)U\). The actual sampling family adds \(\Gamma_t\circ\psi^{-1}\), so the exponent range is \(-t-1\le a\le t\). For each source \(\chi\), impose the one condition
\[
 |(\chi\circ\psi^{-t-1})(x)-1|
 \le 2^{-2t-1}r.
\]
If \(z=(\chi\circ\psi^{-t-1})(x)\), then
\((\chi\circ\psi^a)(x)=z^{2^{a+t+1}}\). Since
\(|z^j-1|\le j|z-1|\), every terminal constraint of radius \(r\) follows. The tightened Bohr set uses at most \(U\) characters, and its radius \(2^{-2t-1}r\le2\) for \(0<r\le2\). Beker's Bohr-volume lemma gives
\[
 \mu_G(\mathrm{Bohr}(\Gamma_t\cup(\Gamma_t\circ\psi^{-1});r))
 \ge (2^{-2t-1}r/8)^U.
\]
This is a lower bound on volume only; no density or regularity is transferred to the tightened set.

For a terminal nested box \(B^{(j)}\) of radius \(r_j=\lambda_j\rho_t\), apply the same containment with \(r=r_j\). As \(\log(1/\lambda_j)=O(kH)\),
\[
 \log\frac{1}{\mu_G(B^{(j)})}
 =O\!\left(U(\log(2/\rho_t)+t+kH)\right).
\]
Consequently \(|A_j|\ge(\alpha_t/2)|B^{(j)}|\) has this same volume cost, plus the separate additive cost \(\log(2/\alpha_t)\). The actual character images are not being counted as independent frequencies; the proof charges one tightened condition per source and uses the orbit only to determine the radius loss.

## 2. Collision calculation and the missing factor

For independent uniform \(x_i\in A_i\), \(x_j\in A_j\),
\[
 \mathbb P(x_i=x_j)
 =\frac{|A_i\cap A_j|}{|A_i||A_j|}
 \le\frac1{\min_h|A_h|}.
\]
The union bound gives \(\mathbb P(\text{some collision})\le\binom{k}{2}/m_{\min}\), where \(m_{\min}=\min_h|A_h|\).

In the conditioned count branch, the graph-count lemma supplies normalized clique probability at least \(4^{-(k-1)}\). Since every edge mean is at least \(\alpha_t/2\), the actual probability \(p_{\rm conf}\) under the nested sampling is at least
\[
 p_{\rm conf}\ge 4^{-(k-1)}(\alpha_t/2)^{\binom{k}{2}}
 \ge \exp(-Ck^2L_t),\qquad L_t=\log(2/\alpha_t).
\]
Thus a direct sufficient collision condition is
\[
 m_{\min}>
 2\binom{k}{2}\,4^{k-1}(2/\alpha_t)^{\binom{k}{2}},
\]
not the same expression without \(4^{k-1}\) displayed in the baseline orbit note. Under this corrected condition, the collision probability is at most \(p_{\rm conf}/2\), so a nondegenerate configuration occurs with positive probability.

The corrected logarithmic requirement is
\[
 \log m_{\min}=O(k^2L_t+k+\log k)=O(k^2L_t).
\]
Therefore the stated sufficient group-size condition
\[
 \log|G|\ge C\left[k^2L+
 U\bigl(\log(2/\rho_t)+t+kH\bigr)\right]
\]
still suffices after increasing \(C\): the \(\log(2/\alpha_t)\) factor in \(|A_j|\), the graph-count loss \(4^{k-1}\), and the collision union bound are all covered by \(k^2L\). No product of the \(k\) Bohr-volume bounds is needed. In particular, with the conditioned budgets \(U=O(k^{10}(\log(2k))^7)\) and \(\log(2/\rho_t)=O(k^3(\log(2k))^2)\), this yields \(O(k^{13}(\log(2k))^9)\); \(Ut\) and \(UkH\) are lower order.

## 3. Near-ambient structural reduction

Assume \(X\subseteq Y\subset\mathbb Z\), \(|Y|\le(1+k^{-29})|X|\), \(|X|\ge k^{32}\), and no \(k\)-element subset of \(X\) avoids \(Y\). For any \(V\subseteq X\) of size \(N\ge3k\), form the graph whose edges are distinct pairs with sum in \(Y\). Its independence number is \(<k\), so Turán gives at least \(N^2/(3k)\) edges. The graph-restricted sumset \(V+_H V\) is contained in \(Y\), hence has size at most \(|Y|\). Sudakov–Szemerédi–Vu Corollary 4.6, with \(K=3k/2\) and \(C=|Y|/N\), gives a subset of size at least \(N/(6k)\) and doubling at most \(O(C^6k^{13})\) times its size.

First take \(V=X\). The output \(B\subseteq X\subseteq Y\) has size \(\gg |X|/k\), hence density \(\gg1/k\) in \(Y\), and doubling \(O(k^{13})|B|\). Thus \(Y\) satisfies the \((c/k,Ck^{13})\)-set hypothesis of Sudakov–Szemerédi–Vu Lemma 5.2. That lemma yields \(Y_0\subseteq Y\) with
\[
 |Y_0|\gg |Y|/k^{28},\qquad 2Y_0\cap Y=\varnothing.
\]
Since \(|Y\setminus X|\le k^{-29}|Y|\), for sufficiently large \(k\), \(V=Y_0\cap X\) still has size \(\gg |Y|/k^{28}\) and \(2V\cap Y=\varnothing\). Apply the graph argument again to this \(V\): now \(C=|Y|/|V|=O(k^{28})\). Corollary 4.6 gives \(X'\subseteq V\) with
\[
 |X'|\gg |X|/k^{29},\qquad
 |X'+X'|\ll k^{181}|X'|,\qquad
 2X'\cap Y=\varnothing.
\]
The last property is inherited pointwise from \(V\).

By Plünnecke–Ruzsa, \(|2X'-2X'|\ll k^{724}|X'|\). Choose an odd \(N\gg |2X'-2X'|\) of size \(N\ll k^{724}|X'|\). The Freiman 2-isomorphism embedding lemma gives \(X''\subseteq X'\), \(|X''|\ge|X'|/2\), mapped injectively into \(\mathbb Z/N\mathbb Z\). Its density is \(\gg k^{-724}\), and \(N\ge|X''|\). Also
\[
 \log N\ge \log|X| -O(\log k).
\]
Taking \(|X|\ge D(k)=\exp(Ck^{13}(\log(2k))^9)\) with a sufficiently large constant therefore meets the conditioned configuration threshold at density \(\gg k^{-724}\). Pull back the nondegenerate configuration. Each distinct-generator equation \(x_i+x_j=2m_{ij}\), with \(m_{ij}\in X''\), is preserved by the Freiman 2-isomorphism; hence \(x_i+x_j\in2X'\), disjoint from \(Y\), contradicting the assumed absence of an independent \(k\)-set.

## 4. Prefix selection and real hosts

For a positive integer host, order its elements decreasingly and let \(Z_i\) be prefixes of sizes \(2D(k)Q^i\), where
\[
 Q=\left\lceil4k^{29}(k\lceil\log n\rceil+1)\right\rceil.
\]
There are at most \(\lceil\log_2 n\rceil\) such prefixes. If \(\log D(k)\le\frac12\log n\), there are \(\gg\log n/\log\log n\), since \(\log Q=O(\log\log n)\).

At stage \(i>0\), with prior selected set \(S\), remove \(Z_{i-1}\) and \(Z_{i-1}-S\) from \(Z_i\). At most \((1+|S|)|Z_{i-1}|\le |Z_i|/(4k^{29})\) points are removed, because \(|S|\le k\lceil\log n\rceil\). Thus \(|X_i|\ge D(k)\) and
\[
 |Z_i|/|X_i|\le(1-1/(4k^{29}))^{-1}\le1+k^{-29}
\]
for large \(k\). The near-ambient theorem supplies \(k\) new vertices in \(X_i\) with no pair sum in \(Z_i\). If a sum of two positive new vertices lies in the host, it is larger than either summand; in decreasing order it therefore belongs to \(Z_i\). If a cross sum \(s+x\) with \(s\in S\subset Z_{i-1}\) and new \(x\notin Z_{i-1}\) lies in the host, it is larger than \(s\), hence belongs to \(Z_{i-1}\); then \(x=(s+x)-s\in Z_{i-1}-S\), which was removed. These exclusions make the union independent with respect to the whole host. The initial stage uses \(X=Y=Z_0\) and the same positive-sum prefix argument.

For the conditioned threshold, choose
\[
 k=\left\lfloor c\,
 \frac{(\log n)^{1/13}}{(\log\log n)^{9/13}}\right\rfloor
\]
with \(c>0\) sufficiently small. Then \(\log D(k)\le\frac12\log n\), so the number of blocks is \(\gg\log n/\log\log n\), and their total size is
\[
 \gg k\frac{\log n}{\log\log n}
 =\frac{(\log n)^{1+1/13}}{(\log\log n)^{22/13}}.
\]

Finally, for a finite real host, let \(V\) be its finite-dimensional \(\mathbb Q\)-span. Choose a \(\mathbb Q\)-linear functional \(V\to\mathbb Q\) outside the finitely many hyperplanes for nonzero differences \(a-b\) and nonzero false-equation vectors \(a+b-c\). This preserves injectivity on the host and exactly preserves every truth/falsity of \(a+b=c\) among its elements. Clear denominators to obtain an integer model. At most one image is zero; among the remaining images one sign has at least half the elements. Restrict to that sign (reflecting if negative). Sums of two selected same-sign elements have that sign, so avoiding the same-sign part of the host also avoids the full host. This loses only a constant factor and preserves the lower-bound order.

## 5. Source cross-check of the near-ambient transfer

I checked the quantitative reduction against the original Sudakov–Szemerédi–Vu paper and Beker's final version. Corollary 4.6 of Sudakov–Szemerédi–Vu states that a graph on $N$ vertices with at least $N^2/(2K)$ edges and restricted sumset of size at most $CN$ has a subset of size at least $N/(4K)$ whose doubling is at most $2^{28}C^6K^{13}$ times its size. Lemma 5.2 says an $(a,b)$-set contains a subset of density at least $a^2/(400b^2)$ whose doubles avoid the whole set. Thus the two applications in §3 have exactly these parameter consequences: first $a\asymp k^{-1}$, $b\asymp k^{13}$, producing $\gg |Y|k^{-28}$ double-avoiding points; then $C\asymp k^{28}$, producing $X'\gg |X|k^{-29}$ with $|X'+X'|\ll k^{181}|X'|$.

Beker's final Lemma 4.3 requires $N>4|2X'-2X'|$ and gives a Freiman 2-isomorphic subset of size at least $|X'|/2$ in $\mathbb Z/N\mathbb Z$. Together with Plünnecke–Ruzsa, this confirms $N\ll k^{724}|X'|$, density $\gg k^{-724}$, and $N\ge |X''|\gg k^{-29}|X|$, exactly the inputs used by the candidate transfer. This checks the cited reduction parameters; it does not certify the candidate configuration theorem.

## 6. Explicit size floor for both Corollary 4.6 applications

The phrase “for every $V\subseteq X$ of size at least $3k$” in §3 is available throughout the two applications, not just at the initial set. Under $|X|\ge k^{32}$ and $|Y|\ge|X|$, the first application has $|V|=|X|\ge k^{32}\ge3k$ for sufficiently large $k$. It gives an $(a,b)$-set witness in $Y$ with $a\ge c_1/k$ and $b\le C_1k^{13}$, so Lemma 5.2 yields $Y_0\subseteq Y$ with
$$|Y_0|\ge c_2|Y|k^{-28},\qquad 2Y_0\cap Y=\varnothing,$$
for absolute $c_2>0$. Since $|Y\setminus X|\le k^{-29}|Y|$, for $k\ge2/c_2$ the set $V=Y_0\cap X$ satisfies
$$|V|\ge(c_2/2)|Y|k^{-28}\ge(c_2/2)k^4\ge3k$$
once $k$ is sufficiently large. Thus the second graph is indeed large enough for the same Turán estimate. More explicitly, if it has independence number at most $k-1$, Turán gives
$$e(H[V])\ge\frac{|V|^2}{2k}-\frac{|V|}{2}\ge\frac{|V|^2}{3k},$$
where the last inequality uses $|V|\ge3k$. Its restricted sumset is contained in $Y$, so Corollary 4.6 applies with $K=3k/2$ and $C=|Y|/|V|=O(k^{28})$. This makes the only finite-size threshold used in the near-ambient structural reduction explicit; it does not change the conditional status of the $k^{13}$ configuration bound.
