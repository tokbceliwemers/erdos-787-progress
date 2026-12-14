# Bohr orbit compression for the Erdős–Moser lower bound

The local estimates in [Beker, arXiv:2501.10203v2](https://arxiv.org/html/2501.10203v2) give a stronger size threshold than the one obtained by the published iteration. Keep the local argument unchanged, but estimate the final volume by grouping frequencies by their original source and then remove coincident generators inside the local sampling boxes. This gives a bound for unrestricted hosts:

$$g(n)\ge (\log n)^{1+c}\quad\text{for every fixed }c<1/60\text{ and sufficiently large }n.$$

The same two changes give $c<1/30$ with the local branch estimates of [Yao Zhi, arXiv:2610.03750v1](https://arxiv.org/html/2610.03750v1#S2.SS3). Section 5 rederives the estimates used for this stronger conclusion from Beker’s local backends and the elementary centred Gram argument of Zhi. Quantitatively, the stronger conclusion is

$$g(n)\gg \frac{(\log n)^{1+1/30}}{(\log\log n)^{41/30}}.$$

Sections 6–7 improve this to

$$g(n)\gg \frac{(\log n)^{1+1/29}}{(\log\log n)^{38/29}}$$

by selecting the required nested scales from a larger family and charging the entropy of a centred Gram tail against the size of the increment it yields. [The one-sided sink-splitting argument](sink_split_configuration_bound.md) subsequently gives the configuration threshold $\log|G|\ge C k^{17}(\log(2k))^{16}$ at polynomial density. These bounds do not determine the order of $g(n)$.

## 1. Effective rank for the volume bound

Let $G$ be a finite abelian group of odd order. Write $\psi(x)=2x$, and let $\mathrm{Bohr}(\Gamma;r)$ mean the simultaneous constraints $|\chi(x)-1|\le r$ for $\chi\in\Gamma$. Assume the sequence of frequency sets has

$$\Gamma_0=\{1\},\qquad \Gamma_s\subseteq\Gamma_{s-1}\cup (\Gamma_{s-1}\circ\psi^{\sigma_s})\cup\Delta_s,\qquad\sigma_s\in\{-1,1\}.$$

Put $U=1+\sum_{s=1}^t|\Delta_s|$. Induction gives that every character in $\Gamma_t$ is of the form $\chi\circ\psi^a$ with $|a|\le t$, where $\chi$ belongs to the initial or auxiliary lists. In particular the physical rank is at most $(2t+1)U$. Use that rank, unchanged, in all local applications.

The terminal sampling sets use $\Gamma_t\cup(\Gamma_t\circ\psi^{-1})$. For each source character $\chi$, impose the single condition

$$|(\chi\circ\psi^{-t-1})(x)-1|\le 2^{-2t-1}r.$$

For $-t-1\le a\le t$, we have $(\chi\circ\psi^a)(x)=((\chi\circ\psi^{-t-1})(x))^{2^{a+t+1}}$. The elementary inequality $|z^j-1|\le j|z-1|$ for $|z|=1$ shows that the single tightened condition implies every required constraint from this source. Thus the terminal sampling Bohr sets have, for $0<r\le 2$, the volume bound

$$\mu_G\bigl(\mathrm{Bohr}(\Gamma_t\cup(\Gamma_t\circ\psi^{-1});r)\bigr)\ \ge\ \bigl(2^{-2t-1}r/8\bigr)^U,$$

by Beker’s Lemma B.7 applied to the contained Bohr set with at most $U$ characters. The statement is only a lower bound on volume. It neither replaces the iterative Bohr sets nor assumes that passing to the contained set preserves densities or regularity.

## 2. The local branches and the terminal collision bound

Write $k$ for the configuration size, $\alpha$ for the starting density, $L=\log(2/\alpha)$, and $H=L+\log(2k)$. Run the detailed proof of Beker’s Proposition 3.2 at each step, starting with $B_0=G$. When it returns an increment, translate the current set and restrict to the output Bohr set. The configurations on termination then transfer to the original set because the midpoint equations are translation invariant.

The local proof has the following costs, with $\alpha_s,d_s$ the density and physical rank before the step.

| Step | Relative increment | New auxiliary frequencies | Logarithmic width cost |
|---|---:|---:|---:|
| Failure of local uniformisation | $\Omega(k^{-5})$ | $0$ | $O(k\log(2kd_s/\alpha_s))$ |
| Edge discrepancy or graph anomaly | $\Omega(k^{-4})$ | $O(k^{46}L^{11})$ | $O(k\log(2kd_s/\alpha_s)+k^6 L^2)$ |

For the first row, Beker chooses $\lambda\asymp \alpha_s k^{-5}/d_s$ and nested regular dilates with $\lambda_j\ge(\lambda/2)^k$. The uniformisation increment in the paragraph preceding (5) is $\gamma/(4k)$, with $\gamma\asymp k^{-4}$. It uses one of these dilates or its inverse dilation by $2$, so there is no auxiliary frequency. For the second row, the gains are constant multiples of $\delta\asymp k^{-4}$ in the edge-discrepancy argument following (8), the degree arguments following (14), and the rectangle argument at the end of the proof. The first two rank bounds $O(k^{16}(\log k)^4 L^6)$ and $O(k^{28}(\log k)^4 L^8)$ are bounded by the stated common maximum. All output frequency sets obey the recurrence in §1, including after inverse dilation (which composes the auxiliary characters with $\psi$).

Taking logs of the product of density gains gives $t=O(k^5L)$ steps overall and $O(k^4L)$ steps of the second kind. Therefore $U=O(k^{50}L^{12})$, and the physical rank bound $d_s\le(2t+1)U$ gives $\log(2d_s)=O(H)$. Summing the width costs now gives

$$\log(2/\rho_t)=O(k^6 L H+k^{10} L^3).$$

The chain must stop in the graph-counting case (9), since every other case increases the density by at least $1+\Omega(k^{-5})$. This case, *before* applying the global volume estimate, supplies sets $A_j=A'\cap B^{(j)}$, $1\le j\le k$, where $A'$ is a translate of the terminal set and $B^{(j)}$ has width $r_j=\lambda_j\rho_t$ and frequency set $\Gamma_t\cup(\Gamma_t\circ\psi^{-1})$. Here $\log(1/\lambda_j)=O(kH)$ and $|A_j|\ge (\alpha_t/2)|B^{(j)}|$. In independent uniform draws from the $A_j$, the probability that every pair has its midpoint in $A'$ is at least $4^{-(k-1)}(\alpha_t/2)^{\binom{k}{2}}\ge \exp(-C k^2 L)$. The edge means are at least $\alpha_t/2$ by the preceding edge-discrepancy check.

The collision bound must be taken in the **same sampling space**. For independent uniform $x_i\in A_i,x_j\in A_j$,

$$\mathbb P(x_i=x_j)=\frac{|A_i\cap A_j|}{|A_i||A_j|}\le\frac1{\min_h |A_h|}.$$

Consequently it suffices that $\min_h |A_h|$ exceed $2\binom{k}{2}4^{k-1}(2/\alpha_t)^{\binom{k}{2}}$. By §1 the log-cost of the smallest sampling set is $O(U(\log(2/\rho_t)+t+kH))$. So a nondegenerate configuration is forced by

$$\begin{aligned}
\log|G| &\ge C\left[k^2L+U\bigl(\log(2/\rho_t)+t+kH\bigr)\right]\\
&\text{in particular by }\quad \log|G|\ge C' k^{60} L^{15},
\end{aligned}$$

where the first line denotes a sufficient condition with the actual terminal parameters; the second is a sufficient condition in the initial parameters alone. This does not use a product of $k$ volume factors to rule out collisions. The product is only needed for a quantitative lower bound on the count relative to $G^k$.

## 3. Transfer from configurations to the unrestricted problem

The following argument makes the exponent transfer explicit. Suppose $X\subseteq Y\subseteq\mathbb Z$, $|Y|\le (1+k^{-29})|X|$, $|X|\ge k^{32}$, and no $k$-element subset of $X$ avoids $Y$. The structural conclusion used in Beker’s Proposition 4.2 requires no exponential threshold on $|X|$. To see this, apply [Sudakov–Szemerédi–Vu, Corollary 4.6 and Lemma 5.2](https://people.math.ethz.ch/~sudakovb/erdos-moser.pdf) as follows. On each subset $V\subseteq X$ of size at least $3k$, Turán gives at least $|V|^2/(3k)$ conflict edges, whose restricted sumset is contained in $Y$. Corollary 4.6 first gives a subset of $X$ of size $\gg |X|/k$ with doubling $O(k^{13})$. This subset also occupies a fraction $\gg 1/k$ of $Y$. Lemma 5.2 then gives $\gg |Y|/k^{28}$ points of $Y$ whose doubles are absent from $Y$. At most $|Y|/k^{29}$ of these lie outside $X$. Apply Corollary 4.6 again on the remaining points, now with the restricted sumset bound $|Y|\ll k^{28}|V|$. The output is $X'\subseteq X$ of size $\gg k^{-29}|X|$ with $|X'+X'|\ll k^{181}|X'|$ and $\{2x:x\in X'\}\cap Y=\varnothing$.

As in Beker’s Proposition 4.1, Plünnecke–Ruzsa and the embedding lemma give a Freiman $2$-isomorphic image of some $X''\subseteq X'$ with $|X''|\ge |X'|/2$ in a cyclic group of odd order $N\ll k^{724}|X'|$. Its density is $\gg k^{-724}$. Also $N\ge|X''|$. Taking $|X|\ge D(k)$ for $D(k)=\lceil\exp(C k^{60}(\log(2k))^{15})\rceil$ with large enough $C$, §2 supplies a nondegenerate $k$-configuration in that image. Its means pull back to $X''$, so the sum of any two of its distinct generators lies in $\{2x:x\in X'\}$, a contradiction. Only midpoint equations with four entries in $X''$ are transported by the embedding; it is not used to transport avoidance with respect to $Y$.

For completeness, pass from the preceding near-ambient assertion to arbitrary hosts using the increasing-prefix argument from [Sanders, §3](https://ora.ox.ac.uk/objects/uuid%3A830c14a9-b5d9-4ba4-9c1a-d48754cf7216/files/m8f0c8ccb13c30eae4bc203ac09877c47). Work with $n$ positive integers (the usual integer model and restriction to one sign lose at most a factor of two and the zero element in host size). Fix $c<c'<1/60$, and let $k=\lfloor(\log n)^{c'}\rfloor$, so $\log D(k)=o(\log n)$. Take $Q=\lceil 4 k^{29}(k\lceil\log n\rceil+1)\rceil$. Use prefixes $Z_i$ of the decreasing ordering of $A$ of sizes $2D(k)Q^i$, for all $0\le i$ with $2D(k)Q^i\le n$. There are $\gg \log n/\log\log n$ prefixes and at most $\lceil\log n\rceil$.

At the first prefix use the near-ambient assertion with $X=Y=Z_0$ to pick $k$ vertices. At step $i>0$ let $S$ be the union of the already selected vertices; remove $Z_{i-1}$ and $Z_{i-1}-S$ from $Z_i$ to form $X_i$. At most $(1+|S|)|Z_{i-1}|\le |Z_i|/(4k^{29})$ points are removed, so $|X_i|\ge D(k)$ and $|Z_i|\le(1+k^{-29})|X_i|$. Pick $k$ vertices of $X_i$ avoiding $Z_i$. Any sum of two new vertices in $A$ would lie in $Z_i$ by positivity and order. A cross sum with a previously selected $s$ would lie in $Z_{i-1}$, since it is strictly larger than $s$, and was excluded by removing $Z_{i-1}-S$. The union is therefore independent in the ambient host. Its size is $\gg (\log n)^{1+c'}/\log\log n$, which gives $(\log n)^{1+c}$ for sufficiently large $n$ (also after the sign restriction). For real hosts, choose rational coordinates on the finite-dimensional rational span avoiding the finitely many hyperplanes corresponding to distinct elements and false equations $a+b=c$, then clear denominators. This preserves the conflict graph exactly.

## 4. Using the branch-sensitive local estimates

Using Zhi’s branch table (rederived in §5) and the same local graph count, the density-gain budget gives

$$t=O(k^5L),\qquad U=O(k^{24}L^4H^5+k^{20}L^{12}),\qquad \log(2/\rho_t)=O(k^6LH+k^4L^3).$$

For example, the centred branch contributes at most $O(k^4L)$ occurrences with $O(k^{20}L^3H^5)$ new characters each, and the grid branch at most $O(kL)$ occurrences with $O(k^{19}L^{11})$ each. The degree branch is smaller; the uniformisation branch adds no auxiliary characters. The width bound comes from the common cost $O(kH)$ per step plus $O(k^3L^2)$ per grid step. The physical rank still has $\log(2d_t)=O(H)$.

In the near-ambient application $L,H=O(\log(2k))$. Inserting these budgets in §§1–2 gives $\log|G|\ge Ck^{30}(\log(2k))^{11}$ as a sufficient threshold. Replace $D(k)$ in §3 by the exponential of this threshold with a larger constant. Choose $k$ to be a sufficiently small absolute multiple of $(\log n)^{1/30}/(\log\log n)^{11/30}$, rounded down. Then $D(k)\le n^{1/2}$ and the same argument still supplies $\gg\log n/\log\log n$ prefixes, yielding the stated lower bound.

## 5. Derivation of the branch-sensitive local inputs

Use the setup of Beker’s Proposition 3.2 up to (9), with the current density in place of $\alpha$; for brevity, write $\alpha$ for that current density for the rest of this section. Put $m=\binom{k}{2}$, $\delta=1/(64000m^2)$, and take $\gamma$ a sufficiently small constant multiple of $\delta$. Changing this absolute constant only changes the constants in the scale factor $\lambda\asymp k^{-5}\alpha/d$. It permits all the gains below to dominate the error $\gamma$. The uniformisation and initial edge-mean discrepancy branches are exactly as in §2. The latter has gain $\Omega(k^{-4})$, rank cost $O(k^{16}(\log(2k))^4L^6)$, and width cost $O(k\log(2kd/\alpha))$; its rank is bounded by the centred-branch rank below. In the rest of the argument all edge means are within $\delta\alpha/4$ of $\alpha$.

### Graph outputs before unbalancing

If (9) fails, follow the sink recursion in the proof of Beker’s Lemma 2.3 only as far as its pre-unbalancing estimate. At a descendant $F$, the discrepancy parameter $\varepsilon_F$ divided by $\kappa(F)$ is at least the starting ratio $1/(4m)$: $\varepsilon'$ is multiplied by $(\kappa(F)-1)/\kappa(F)$ and $\kappa$ drops by at least one in either recursive call. The maximum indegree remains at most $k-1$. Use the even moment $P=O(k^2L)$ already given by Beker at the relevant node. The one-in-neighbour estimate yields row-degree deviation at least $1/(12m)$ in the normalised $L^P$ norm. For multiple in-neighbours the product of the centred $U(2,P)$ norm with the other grid norms is at least $1/(12m)$. With $\theta=1/(100k)$ and $\eta=1/(16m)$, either one of those uncentred grid norms is at least $1+\theta$ (after dividing the edge function by its mean), or the centred norm is at least $\eta$, since $(1+\theta)^{k-1}<e^{1/100}$. Thus the outputs concern one edge $f=1_{A_{ij}}$ of mean $\beta\asymp\alpha$:

- **D:** its row degree $d_f(x)$ has $\|d_f/\beta-1\|_P\ge\eta$.
- **G:** $\|f\|_{U(r,P)}\ge(1+\theta)\beta$ for $2\le r\le2(k-1)$.
- **C:** $J=(f-d_f)/\beta$ has $\|J\|_{U(2,P)}\ge\eta$.

The node-dependent moment suffices. In the centred branch it can be increased to satisfy $2^P\ge4\beta^{-2}/\eta^2$ without violating $P=O(k^2L)$: for even $P$ the grid norm squared is the $L^P$ norm of the row Gram kernel, which is monotone in $P$.

### Convert the anomalies to rectangles or degree defects

In **D**, split the moment of $d_f/\beta-1$ at magnitude $\eta/4$. Since $|d_f/\beta-1|\le 1/\beta$, the tail has measure $\gg(\eta\beta)^P$ on at least one of the two signs. Thus on a carrier $S\subset A_i$ of Bohr-relative logarithmic density $O(k^2LH)$ the row degree has a fixed-sign relative discrepancy $\Omega(\eta)$ from $\beta$. The second endpoint is all of $A_j$.

In **G**, use [Filmus–Hatami–Hosseini–Kelman, Corollary 2.3](https://arxiv.org/html/2311.12248v4) for $K_{r,P}$. It gives $S\subseteq A_i,T\subseteq A_j$ supporting a relative positive discrepancy at least $\theta/2$ and with density product $\gg\theta\beta^{rP+1}$ inside $A_i\times A_j$. Each Bohr-relative logarithmic density is therefore $O(k^3L^2)$.

In **C**, put $K(x,x')=\mathbb E_y J(x,y)J(x',y)$, and write $M=\beta^{-2}$. We have $|K|\le M$ and $\mathbb E|K|^P\ge\eta^{2P}$. For every odd $q$, expansion gives $\mathbb E K^q=\mathbb E_{y_1,\ldots,y_q}(\mathbb E_x\prod_a J(x,y_a))^2\ge0$. Either $\mathbb E(K_+)^P\ge\eta^{2P}/2$, or by the odd moment $P+1$,

$$M\mathbb E(K_+)^P\ge \mathbb E(K_+)^{P+1}\ge \mathbb E(K_-)^{P+1}\ge (\eta^{2P}/2)^{1+1/P}.$$

In both cases $\|K_+\|_P\ge\eta^2/2$. Setting $\tau=\eta^2/4$, the region $K\ge\tau$ has measure at least $e=(\tau/M)^P$. If at least $e/2$ of its measure comes from first coordinates of degree above $2\beta$, those coordinates give a degree carrier of measure at least $e/2$. Otherwise a first coordinate $x_0$ of degree $d_0\le2\beta$ has a slice $S$ of measure at least $e/2$ on which $K(x_0,x)\ge\tau$. Set $T=N(x_0)$. The common-neighbour count on this slice is at least $d_0 d_f(x)+\tau\beta^2$; hence $d_0\ge\tau\beta^2$, and the edge density on $S\times T$ exceeds the row-degree average on $S$ by at least $\tau\beta/2$. If that average is at least $(1-\tau/4)\beta$, this is a positive rectangle with gain $\tau/4$. Otherwise at least a $\tau/8$ fraction of $S$ has row degree at most $(1-\tau/8)\beta$ (the complementary inequality would force an average above $(1-\tau/8)^2\beta$). All carriers from **C** have logarithmic density $O(k^2LH)$ after passage to the corresponding Bohr box. In the rectangle case $T$ has relative density at least $\tau\beta^2$ in $A_j$, giving Bohr-relative logarithmic density $O(H)$ for $T$.

### Apply the local density increment backends

Write $W=2\cdot\widetilde A_j$ and $B_*=B^{(j)}$. A rectangle of edge density $\bar f$ corresponds to the normalised correlation
$$\langle\mu_W\circ\mu_T,\mu_S\rangle=\frac{\bar f}{\mu_{B_*}(W)\mu_G(B_*)}.$$
Here $\mu_{B_*}(W)$ differs from $\alpha$ by at most $\gamma\alpha$ and $\beta$ by at most $(\delta/4+\gamma)\alpha$. For a signed relative discrepancy $u\in[\delta+4\gamma,1]$ from $\beta$, the resulting signed correlation discrepancy from $\mu_G(B_*)^{-1}$ is at least $(u/4)\mu_G(B_*)^{-1}$, by bounding the ratio between $(1\pm u)\beta$ and $\mu_{B_*}(W)$. This applies even to the smallest centred defect since $\tau/8=1/(8192m^2)>7\delta$.

For a degree carrier use Corollary 3.5 with $T=A_j$ and $S\subseteq B^{(i)}$, a regular dilate of $B_*$. Its relative scale is at most $\lambda$, sufficiently small for that corollary even at $\varepsilon\asymp k^{-4}$. For the rectangle cases, let $h_S,h_T$ be the Bohr-relative logarithmic densities of $S,T$. Hölder with $p\asymp\varepsilon^{-1}(h_S+\log(2/\varepsilon))$ turns the positive mean into a positive $L^p(\mu_{B^{(i)}})$ anomaly of order $\varepsilon$. Take the implicit constant large enough for the moment condition in Proposition 3.4. Beker’s Lemmas B.11 and A.2 transfer this to the convolution of two regular dilates of $B^{(i)}$ at an appropriate shift, losing a factor at most $2^{-1/p}$, which is absorbed by that same choice. This is the local Hölder argument preceding Beker’s application of Proposition 3.4 in the proof of Proposition 3.2.

Substitution in the two rank formulas gives the following upper bounds. The loss from the nested scales and the extra regular dilates is $O(k\log(2kd/\alpha))$ in logarithmic width. Proposition 3.4 adds $O(h_T)$ to this cost, from the endpoint density term in its width formula. Each backend returns an increment on $A_j$ or $W$; in the latter case apply $x\mapsto x/2$. These preserve the frequency recurrence of §1. Since the original endpoint density was at least $(1-\gamma)\alpha$, the absolute constants can be chosen so that the increment remains of the stated order relative to $\alpha$.

| Branch | Anomaly $\varepsilon$ | Backend | Rank cost | Extra logarithmic width cost |
|---|---:|---|---:|---:|
| D | $\asymp k^{-2}$ | Cor. 3.5 | $O(k^8(k^2LH)^2 H^2L^2)=O(k^{12}L^4H^4)$ | $0$ |
| C, degree | $\asymp k^{-4}$ or larger | Cor. 3.5 | $O(k^{16}(k^2LH)^2 H^2L^2)=O(k^{20}L^4H^4)$ | $0$ |
| C, rectangle | $\asymp k^{-4}$ | Prop. 3.4, $p=O(k^6LH)$ | $O(k^8(k^6LH)^2H^2LH)=O(k^{20}L^3H^5)$ | $O(H)$ |
| G | $\asymp k^{-1}$ | Prop. 3.4, $p=O(k^4L^2)$ | $O(k^2(k^4L^2)^2(k^3L^2)^2L(k^3L^2))=O(k^{19}L^{11})$ | $O(k^3L^2)$ |

The bound for the degree case in C is absorbed by $O(k^{20}L^3H^5)$ because $H\ge L$. This yields precisely the costs used in §4. In particular, no quantitative assertion from the rest of the preprint’s density-increment iteration is needed.

## 6. Selection of nested scales improves the exponent from 30 to 29

The uniformisation branch can be strengthened without making the graph discrepancy tolerance larger. The argument only needs **some** $k$ good nested scales, not a specified list of $k$. Use $2k$ candidates and keep the ordered subsequence of good scales after choosing a translation. This replaces the use of [Filmus–Hatami–Hosseini–Kelman, Lemma 3.4](https://arxiv.org/html/2311.12248v4) in Beker’s local proof. It does not assert a stronger simultaneous-uniformisation statement for a fixed family.

Let $B=\mathrm{Bohr}(\Gamma;\rho)$ be regular of rank $d$, and let the current set $A\subseteq B$ have relative density $\alpha$. The scale-selection argument is parameterised by any sufficiently small uniformisation tolerance $\gamma$: take $\lambda\asymp\alpha\gamma/(kd)$ with a sufficiently small absolute constant, and take $2k$ successive regular dilates $D_j$ of $\mathrm{Bohr}(\Gamma\cup(\Gamma\circ\psi^{-1});\rho)$. Order them from smallest width to largest, with adjacent width ratios between $\lambda/2$ and $\lambda$ and with largest width between $\lambda\rho/2$ and $\lambda\rho$. Each candidate $D_j$ and $D_j/2$ is contained in $B_\lambda$. The family $\{D_j/2\}$ is regular because $x\mapsto x/2$ is an automorphism. For the bound in this section take $\gamma\asymp k^{-4}$, as in §5; in the one-sided graph-count variant of [sink_split_configuration_bound.md](sink_split_configuration_bound.md), the same lemma is used with $\gamma\asymp k^{-2}$ and edge tolerance $\delta\asymp k^{-2}$.

For $D$ equal to $D_j$ or $D_j/2$, write $f_D(x)=|A\cap(x+D)|/|D|$. Since $D\subseteq B_\lambda$, for each $y\in D$ the Bohr triangle inequality gives $B_{1-\lambda}\subseteq B\cap(B+y)$. Therefore

$$\mathbb E_{x\in B} f_D(x)=\mathbb E_{y\in D}\frac{|A\cap(B+y)|}{|B|}\ge \alpha-100d\lambda\ge (1-\gamma/8)\alpha,$$

where the first loss is one-sided: $A\subseteq B$ and $|B\setminus(B+y)|\le |B|-|B_{1-\lambda}|\le100d\lambda|B|$. The chosen $\lambda\asymp\alpha\gamma/(kd)$ makes $100d\lambda\le\gamma\alpha/8$ after fixing its absolute constant small enough. If any candidate and translate has density at least $(1+\gamma/8)\alpha$, take it as the increment. It has the same frequency update as the old uniformisation step, with no auxiliary frequencies. Its logarithmic width loss is $O(k\log(2kd/\alpha))$ since the smallest of the $2k$ candidate widths is at least $(\lambda/2)^{2k}\rho$.

Otherwise put $M=(1+\gamma/8)\alpha$. For each candidate $D$, $M-f_D$ is nonnegative with average at most $\gamma\alpha/4$ on $B$. Markov gives
$$\mathbb P_{x\in B}\bigl(f_D(x)<(1-\gamma)\alpha\bigr)\le\frac{\gamma\alpha/4}{9\gamma\alpha/8}=\frac29.$$
For each index $j$, both $D_j$ and $D_j/2$ are good with probability at least $5/9$ by the union bound over those **two** tests. The expected number of good indices among $2k$ candidates is therefore at least $10k/9>k$. Some $x$ has at least $k$ good indices; keep any $k$, in their original order. Both translated densities for each retained scale are in $[(1-\gamma)\alpha,(1+\gamma)\alpha]$.

Denote the retained sets by $B^{(1)},\ldots,B^{(k)}$, and their indices in the original family by $r_1<\cdots<r_k$. The original adjacent-scale recurrence is **not** preserved after reindexing: a retained pair can have an original gap larger than one. The inequalities actually available are
\[
 (\lambda/2)^{2k}\leq \lambda_{r_i}/\lambda_{r_j}\leq\lambda\quad(i<j),
 \qquad (\lambda/2)^{2k}\rho\leq\lambda_{r_i}\rho\leq\lambda\rho.
\]
They follow by multiplying at most $2k$ adjacent ratios, each in $[\lambda/2,\lambda]$. The local backends use the upper bound on a nested ratio in their small-scale hypotheses and the crude lower bound only to control the logarithmic width loss. The terminal collision argument uses the smallest sampling box, rather than a product estimate for all $k$ box volumes. Thus the stronger reindexed inequality $\lambda_{r_i}/\lambda_{r_j}\geq(\lambda/2)^{j-i}$, which need not hold, is not assumed. In contrast to the old branch, the uniformisation increment now has size $\Omega(\gamma)$; it is $\Omega(k^{-4})$ for the parameter choice in this section and $\Omega(k^{-2})$ in the one-sided variant.

Write $L=\log(2/\alpha_0)$ for the starting density parameter and $H=L+\log(2k)$ as before. The density-gain budget now bounds the total step count by $O(k^4L)$. The rank contributed by auxiliary characters is still

$$U=O(k^{24}L^4H^5+k^{20}L^{12}),$$

since the uniformisation step adds none and the counts for the other branches are unchanged. The common width cost is $O(kH)$ per step, and there are at most $O(kL)$ grid steps with extra cost $O(k^3L^2)$. Hence

$$\log(2/\rho_t)=O(k^5LH+k^4L^3).$$

The physical rank bound $d_t\le (2t+1)U$ still justifies $\log(2d_s)=O(H)$ in this budget. At termination apply orbit compression and the local collision estimate from §§1–2. In the near-ambient application $L,H=O(\log(2k))$, so the necessary log-volume cost is bounded by $O(k^{29}(\log(2k))^{11})$. The argument in §3 then applies with $D(k)=\lceil\exp(Ck^{29}(\log(2k))^{11})\rceil$. Choosing $k$ a small constant times $(\log n)^{1/29}/(\log\log n)^{11/29}$ and using $\gg\log n/\log\log n$ prefixes gives the claimed $1/29$ bound.

## 7. Charge the Gram-tail entropy against the actual density gain

For the transfer in §3 it suffices to consider initial densities $\alpha_0\gg k^{-724}$. Then $H=O(\log(2k))$ throughout. In this regime there is a sharper branch count than choosing the smallest centred anomaly and paying for the rarest possible carrier.

**Tail tradeoff.** If $Z\ge0$ on a probability space, $P\ge 2$ and $\|Z\|_P\ge 2a>0$, there is some $\tau\ge a$ with
$$\mathbb P(Z\ge\tau)\ge (a/\tau)^{2P}.$$
Otherwise the tail integral for $\mathbb E Z^P$ is at most
$$a^P+\int_a^\infty P x^{P-1}(a/x)^{2P}\,dx=2a^P<(2a)^P.$$

In the centred branch, apply this to $Z=K_+$ and $a=\eta^2/4\asymp k^{-4}$, using the norm bound in §5. Write $q=\tau/a\ge1$, $v=\min(\tau,1)$, and $q_*=v/a$. The tail has measure at least $q^{-2P}$. In the projection argument of §5 use that lower bound for $e$, but replace the pointwise threshold there by $v$; the chosen tail satisfies $K\ge v$. Each resulting carrier has a signed degree defect or a positive rectangular anomaly at least a constant times $v$. In the rectangle case $T$ has density at least $v\beta^2$ inside $A_j$. Consequently, the Bohr-relative logarithmic densities of the carriers and of $T$ are bounded by

$$h_S=O(k^2L\log(2q)+H),\qquad h_T=O(H),$$

where the $O(H)$ in $h_S$ pays for passing to the Bohr box and for a possible loss of a fraction $v/8$ in the low-degree case. The graph normalisation and backend hypotheses of §5 are still valid with $\varepsilon\asymp v$ since $v\ge a$. This gives a density gain $\Omega(v)$, not just $\Omega(k^{-4})$.

For degree defects, divide the rank cost of Corollary 3.5 by $v$; for a rectangle, use Proposition 3.4 with $p=O(v^{-1}(h_S+H))$ and again divide its rank cost by $v$. The resulting upper bounds are respectively

$$O(v^{-5}(h_S+H)^2H^2L^2),\qquad O(v^{-5}(h_S+H)^2 L H^3).$$

Here $L,H$ can be the initial parameters throughout. Each is at most $O(k^{24}L^3 H^3)$: use $H\ge L$, $H=O(k^2L)$, $v\asymp k^{-4}q_*$, and $(\log(2q))^2/q_*^5=O(1)$. For that last bound, when $\tau\le1$ we have $q_*=q$; otherwise $q_*\asymp k^4$ while $q\le \beta^{-2}/a$ and hence $\log(2q)=O(\log(2k))$ in the stated density regime. This last case is the only place the polynomial initial density is used in the improved branch estimate.

The sum of all relative density gains is $O(L)$, so the centred branch contributes only $O(k^{24}L^4H^3)$ auxiliary frequencies in total. The pre-graph discrepancy, degree, and grid branches together contribute at most $O(k^{20}H^{12})$ in the polynomial density regime. Thus $U\ll k^{24}(\log(2k))^7$. The width estimate in §6 is unchanged, and the terminal volume and collision estimates now require only $\log|G|\ge Ck^{29}(\log(2k))^9$. The transfer of §3 with this threshold gives the denominator power $1+9/29=38/29$.
